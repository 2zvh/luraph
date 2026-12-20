use anyhow::{Context, Result};
use memchr::memmem;
use std::io::{self, Read, Write};
use std::process::{Child, ChildStdin, Command, ExitStatus, Stdio};
use std::sync::{
    Arc, Mutex,
    atomic::{AtomicBool, Ordering},
    mpsc::{self, Receiver, RecvTimeoutError},
};
use std::thread;
use std::time::{Duration, Instant};

pub struct Limits<'a> {
    pub hard: Duration,
    pub idle: Option<Duration>,
    pub idle_on_stderr: bool,
    pub forward_stderr: bool,
    pub cancel: Option<&'a AtomicBool>,
    pub output_bytes: Option<usize>,
}

pub struct Output {
    pub status: ExitStatus,
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
    pub interrupted: Option<String>,
}

pub fn hidden(command: &mut Command) -> &mut Command {
    #[cfg(windows)]
    {
        use std::os::windows::process::CommandExt;
        command.creation_flags(0x08000000);
    }
    command
}

pub fn memory_limit(command: &mut Command, kib: u64) {
    #[cfg(target_os = "linux")]
    if kib > 0 {
        use std::os::unix::process::CommandExt;
        let bytes = kib.saturating_mul(1024) as libc::rlim_t;
        // Runs in the child before exec. Avoid allocations and locks here.
        unsafe {
            command.pre_exec(move || {
                let limit = libc::rlimit {
                    rlim_cur: bytes,
                    rlim_max: bytes,
                };
                libc::setrlimit(libc::RLIMIT_AS, &limit);
                Ok(())
            });
        }
    }
    #[cfg(not(target_os = "linux"))]
    let _ = (command, kib);
}

fn kill_group(child: &mut Child) {
    #[cfg(windows)]
    let killed = hidden(&mut Command::new("taskkill"))
        .args(["/pid", &child.id().to_string(), "/t", "/f"])
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .is_ok_and(|status| status.success());
    // Each child gets its own process group before exec.
    #[cfg(unix)]
    let killed = unsafe { libc::kill(-(child.id() as i32), libc::SIGKILL) == 0 };

    if !killed {
        let _ = child.kill();
    }
}

pub struct Deadline<'a> {
    pub start: Instant,
    pub hard: Duration,
    pub cancel: &'a AtomicBool,
}

impl Deadline<'_> {
    pub fn remaining(&self) -> Result<Duration> {
        if self.cancel.load(Ordering::Relaxed) {
            anyhow::bail!("another candidate completed");
        }
        self.hard
            .checked_sub(self.start.elapsed())
            .with_context(|| {
                format!(
                    "wall-clock limit of {:.1}s reached",
                    self.hard.as_secs_f64()
                )
            })
    }
}

pub struct Session {
    child: Child,
    input: ChildStdin,
    chunks: Receiver<io::Result<Vec<u8>>>,
    buffered: Vec<u8>,
    activity: Arc<Mutex<Instant>>,
}

impl Session {
    pub fn start(command: &mut Command, forward_stderr: bool) -> Result<Self> {
        hidden(command);
        #[cfg(unix)]
        {
            use std::os::unix::process::CommandExt;
            command.process_group(0);
        }
        let mut child = command
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .with_context(|| {
                format!(
                    "could not start {}",
                    command.get_program().to_string_lossy()
                )
            })?;
        let input = child.stdin.take().unwrap();
        let mut stdout = child.stdout.take().unwrap();
        let (sender, chunks) = mpsc::sync_channel(16);
        let activity = Arc::new(Mutex::new(Instant::now()));
        let stderr_activity = Arc::clone(&activity);
        thread::spawn(move || {
            let mut buffer = vec![0; 64 * 1024];
            loop {
                match stdout.read(&mut buffer) {
                    Ok(0) => break,
                    Ok(count) => {
                        if sender.send(Ok(buffer[..count].to_vec())).is_err() {
                            break;
                        }
                    }
                    Err(error) if error.kind() == io::ErrorKind::Interrupted => continue,
                    Err(error) => {
                        let _ = sender.send(Err(error));
                        break;
                    }
                }
            }
        });
        let mut stderr = child.stderr.take().unwrap();
        thread::spawn(move || {
            let mut buffer = [0; 8192];
            loop {
                match stderr.read(&mut buffer) {
                    Ok(0) => break,
                    Ok(count) => {
                        *stderr_activity.lock().unwrap() = Instant::now();
                        if forward_stderr {
                            let _ = io::stderr().lock().write_all(&buffer[..count]);
                        }
                    }
                    Err(error) if error.kind() == io::ErrorKind::Interrupted => continue,
                    Err(_) => break,
                }
            }
        });
        Ok(Self {
            child,
            input,
            chunks,
            buffered: Vec::new(),
            activity,
        })
    }

    pub fn send(&mut self, bytes: &[u8]) -> Result<()> {
        self.input.write_all(bytes)?;
        Ok(self.input.flush()?)
    }

    pub fn receive(
        &mut self,
        end: &[u8],
        deadline: &Deadline<'_>,
        hard: Option<Duration>,
        idle: Option<Duration>,
    ) -> Result<Vec<u8>> {
        let start = Instant::now();
        let finder = memmem::Finder::new(end);
        let mut cursor = 0;
        loop {
            if let Some(index) = finder.find(&self.buffered[cursor..]) {
                let at = cursor + index;
                let rest = self.buffered.split_off(at + end.len());
                let mut message = std::mem::replace(&mut self.buffered, rest);
                message.truncate(at);
                return Ok(message);
            }
            cursor = self.buffered.len().saturating_sub(end.len() - 1);
            let mut wait = deadline.remaining()?.min(Duration::from_millis(100));
            if let Some(hard) = hard {
                wait = wait.min(
                    hard.checked_sub(start.elapsed())
                        .context("reply timed out")?,
                );
            }
            if let Some(idle) = idle {
                let activity = (*self.activity.lock().unwrap()).max(start);
                wait = wait.min(
                    idle.checked_sub(activity.elapsed())
                        .context("no diagnostics")?,
                );
            }
            match self.chunks.recv_timeout(wait) {
                Ok(Ok(chunk)) => {
                    *self.activity.lock().unwrap() = Instant::now();
                    self.buffered.extend_from_slice(&chunk);
                }
                Ok(Err(error)) => return Err(error.into()),
                Err(RecvTimeoutError::Timeout) => {}
                Err(RecvTimeoutError::Disconnected) => {
                    let tail = self.buffered.len().saturating_sub(1200);
                    anyhow::bail!(
                        "process exited: {}",
                        String::from_utf8_lossy(&self.buffered[tail..])
                    );
                }
            }
        }
    }
}

impl Drop for Session {
    fn drop(&mut self) {
        if self.child.try_wait().ok().flatten().is_none() {
            kill_group(&mut self.child);
            let _ = self.child.wait();
        }
    }
}

fn start_reader(
    mut pipe: impl Read + Send + 'static,
    activity: Option<Arc<Mutex<Instant>>>,
    forward: bool,
    output_limit: Option<(usize, Arc<AtomicBool>)>,
) -> thread::JoinHandle<Vec<u8>> {
    thread::spawn(move || {
        let mut buffer = [0u8; 65536];
        let mut output = Vec::new();
        loop {
            match pipe.read(&mut buffer) {
                Ok(0) => break,
                Ok(n) => {
                    if let Some(activity) = &activity {
                        *activity.lock().unwrap() = Instant::now();
                    }
                    if forward {
                        let _ = io::stderr().lock().write_all(&buffer[..n]);
                    } else if let Some((max, exceeded)) = &output_limit
                        && output.len() + n > *max
                    {
                        exceeded.store(true, Ordering::Relaxed);
                        break;
                    } else {
                        output.extend_from_slice(&buffer[..n]);
                    }
                }
                Err(error) if error.kind() == io::ErrorKind::Interrupted => continue,
                Err(_) => break,
            }
        }
        output
    })
}

pub fn collect(command: &mut Command, limits: Limits<'_>) -> Result<Output> {
    hidden(command);
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        command.process_group(0);
    }
    command
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let mut child = command.spawn().with_context(|| {
        format!(
            "could not start {}",
            command.get_program().to_string_lossy()
        )
    })?;
    let start = Instant::now();
    let activity = Arc::new(Mutex::new(start));
    let exceeded = Arc::new(AtomicBool::new(false));
    let output_limit = limits.output_bytes.map(|max| (max, Arc::clone(&exceeded)));
    let stdout = start_reader(
        child.stdout.take().unwrap(),
        (!limits.idle_on_stderr).then(|| Arc::clone(&activity)),
        false,
        output_limit.clone(),
    );
    let stderr = start_reader(
        child.stderr.take().unwrap(),
        Some(Arc::clone(&activity)),
        limits.forward_stderr,
        output_limit,
    );
    let mut interrupted = None;
    let status = loop {
        if let Some(status) = child.try_wait()? {
            break status;
        }
        if exceeded.load(Ordering::Relaxed) {
            interrupted = Some("process output limit reached".to_owned());
        } else if limits
            .cancel
            .is_some_and(|cancel| cancel.load(Ordering::Relaxed))
        {
            interrupted = Some("another candidate completed".to_owned());
        } else if start.elapsed() >= limits.hard {
            interrupted = Some(format!(
                "wall-clock limit of {:.1}s reached",
                limits.hard.as_secs_f64(),
            ));
        } else if let Some(idle) = limits.idle
            && activity.lock().unwrap().elapsed() >= idle
        {
            interrupted = Some(format!("no diagnostics for {:.1}s", idle.as_secs_f64()));
        }
        if interrupted.is_some() {
            kill_group(&mut child);
            break child.wait()?;
        }
        thread::sleep(Duration::from_millis(8));
    };
    let stdout = stdout.join().unwrap_or_default();
    let stderr = stderr.join().unwrap_or_default();
    if exceeded.load(Ordering::Relaxed) {
        interrupted = Some("process output limit reached".to_owned());
    }
    Ok(Output {
        status,
        stdout,
        stderr,
        interrupted,
    })
}
