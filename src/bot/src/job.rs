//! One `.deobf` request: check it, run the deobfuscator, show its progress
//! and send the result.

use std::collections::HashSet;
use std::path::{Path, PathBuf};
use std::process::Stdio;
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use anyhow::{Context, Result, bail};
use serde_json::{Value, json};
use tokio::io::{AsyncBufReadExt, AsyncReadExt, BufReader};
use tokio::sync::{Semaphore, watch};
use twilight_model::channel::Attachment;
use twilight_model::channel::Message;

use crate::config::{Config, Setup};
use crate::discord::{Limit, Rest, Upload};
use crate::scrub::Scrubber;
use crate::view::{self, Finished, Phase, Progress};

const EXTENSIONS: [&str; 3] = ["lua", "luau", "txt"];
/// The fewest seconds between two progress edits of one message.
const PACE: Duration = Duration::from_millis(1500);
/// How often the elapsed time is brought up to date.
const TICK: Duration = Duration::from_secs(3);

pub struct Bot {
    pub config: Config,
    deob: PathBuf,
    pub rest: Rest,
    workers: Semaphore,
    /// Users with a sample running: one each.
    busy: Mutex<HashSet<u64>>,
    scrub: Scrubber,
}

impl Bot {
    pub fn new(setup: Setup, rest: Rest) -> Self {
        let mut hidden: Vec<PathBuf> = vec![std::env::temp_dir()];
        hidden.extend(setup.root.clone());
        hidden.extend(setup.deob.parent().map(Path::to_path_buf));
        hidden.extend(std::env::current_dir());
        hidden.extend(
            std::env::current_exe()
                .ok()
                .and_then(|exe| exe.parent().map(Path::to_path_buf)),
        );
        for name in [
            "USERPROFILE",
            "HOME",
            "TEMP",
            "TMP",
            "LOCALAPPDATA",
            "APPDATA",
        ] {
            hidden.extend(std::env::var_os(name).map(PathBuf::from));
        }
        Self {
            workers: Semaphore::new(setup.config.workers),
            config: setup.config,
            deob: setup.deob,
            rest,
            busy: Mutex::new(HashSet::new()),
            scrub: Scrubber::new(hidden),
        }
    }
}

/// Frees the user's slot when the request ends, however it ends.
struct Slot<'a>(&'a Bot, u64);

impl Drop for Slot<'_> {
    fn drop(&mut self) {
        self.0.busy.lock().unwrap().remove(&self.1);
    }
}

fn is_command(config: &Config, content: &str) -> bool {
    let Some(rest) = content.trim_start().strip_prefix(config.prefix.as_str()) else {
        return false;
    };
    let word = rest.split_whitespace().next().unwrap_or_default();
    config
        .commands
        .iter()
        .any(|command| command.eq_ignore_ascii_case(word))
}

pub async fn handle(bot: Arc<Bot>, message: Message) {
    if message.author.bot || !is_command(&bot.config, &message.content) {
        return;
    }
    let channel = message.channel_id.get();
    if !bot.config.channels.is_empty() && !bot.config.channels.contains(&channel) {
        return;
    }
    let reply = message.id.get();
    let attachment = message.attachments.first().or_else(|| {
        message
            .referenced_message
            .as_ref()
            .and_then(|replied| replied.attachments.first())
    });
    if let Err(reason) = check(&bot.config, attachment) {
        refuse(&bot, channel, reply, &reason).await;
        return;
    }
    let attachment = attachment.unwrap();
    let user = message.author.id.get();
    if !bot.busy.lock().unwrap().insert(user) {
        refuse(
            &bot,
            channel,
            reply,
            "You already have a sample running. Wait for it to finish.",
        )
        .await;
        return;
    }
    let _slot = Slot(&bot, user);
    eprintln!(
        "[*] {} sent {} ({})",
        message.author.name,
        attachment.filename,
        view::size(attachment.size)
    );
    serve(&bot, channel, reply, attachment).await;
}

fn check(config: &Config, attachment: Option<&Attachment>) -> Result<(), String> {
    let prefix = format!("{}{}", config.prefix, config.commands[0]);
    let Some(attachment) = attachment else {
        return Err(format!(
            "Attach a `.lua` or `.luau` file to `{prefix}`, or reply with `{prefix}` to a message that has one."
        ));
    };
    let extension = Path::new(&attachment.filename)
        .extension()
        .and_then(|extension| extension.to_str())
        .unwrap_or_default()
        .to_ascii_lowercase();
    if !EXTENSIONS.contains(&extension.as_str()) {
        return Err("Only `.lua`, `.luau` and `.txt` files can be deobfuscated.".to_owned());
    }
    let limit = (config.max_size_mb * 1024.0 * 1024.0) as u64;
    if attachment.size > limit {
        return Err(format!(
            "That file is {}; the limit is {}.",
            view::size(attachment.size),
            view::size(limit)
        ));
    }
    Ok(())
}

fn replying(mut body: Value, reply: u64) -> Value {
    body["message_reference"] =
        json!({"message_id": reply.to_string(), "fail_if_not_exists": false});
    body
}

async fn refuse(bot: &Bot, channel: u64, reply: u64, reason: &str) {
    let body = replying(view::refused(&bot.config, reason), reply);
    if let Err(error) = bot.rest.send(channel, &body).await {
        eprintln!("[!] could not answer: {error:#}");
    }
}

async fn serve(bot: &Bot, channel: u64, reply: u64, attachment: &Attachment) {
    let started = Instant::now();
    let progress = Progress {
        phase: if bot.workers.available_permits() == 0 {
            Phase::Queued
        } else {
            Phase::Capture
        },
        round: None,
        label: None,
        size: attachment.size,
        started,
    };
    let body = replying(view::running(&bot.config, &progress), reply);
    let message = match bot.rest.send(channel, &body).await {
        Ok(message) => message,
        Err(error) => {
            eprintln!("[!] could not answer: {error:#}");
            return;
        }
    };
    let (sender, receiver) = watch::channel(progress);
    let updates = show_progress(bot, channel, message, receiver);
    let work = async {
        let _worker = bot
            .workers
            .acquire()
            .await
            .context("the bot is shutting down")?;
        sender.send_modify(|progress| progress.phase = Phase::Capture);
        let result = match download(bot, &attachment.url).await {
            Ok(source) => deobfuscate(bot, source, &sender).await,
            Err(error) => Err(error),
        };
        drop(sender);
        result
    };
    let (outcome, ()) = tokio::join!(work, updates);
    let (body, upload) = result_message(bot, outcome, started);
    if let Err(error) = bot
        .rest
        .edit(channel, message, &body, upload.as_ref(), Limit::Wait)
        .await
    {
        eprintln!("[!] could not send the result: {error:#}");
        let reason = "The result could not be sent to Discord.";
        let body = view::failed(&bot.config, reason, None);
        let _ = bot
            .rest
            .edit(channel, message, &body, None, Limit::Wait)
            .await;
    }
}

/// The last message of a request, with the file it carries.
fn result_message(bot: &Bot, outcome: Result<Done>, started: Instant) -> (Value, Option<Upload>) {
    match outcome {
        Ok(done) => {
            let file = if done.trace {
                "trace.lua"
            } else {
                bot.config.file_name.as_str()
            };
            let limit = (bot.config.max_upload_mb * 1024.0 * 1024.0) as u64;
            if done.text.len() as u64 > limit {
                let reason = format!(
                    "The result is {}, over the upload limit of {}.",
                    view::size(done.text.len() as u64),
                    view::size(limit)
                );
                (view::failed(&bot.config, &reason, Some(done.seconds)), None)
            } else {
                let body = view::finished(
                    &bot.config,
                    &Finished {
                        label: done.label.as_deref(),
                        text: &done.text,
                        functions: done.functions,
                        unlifted: done.unlifted,
                        trace: done.trace,
                        seconds: done.seconds,
                        file,
                    },
                );
                eprintln!(
                    "[+] done in {:.1}s ({} functions)",
                    done.seconds,
                    done.functions.unwrap_or(0)
                );
                let upload = Upload {
                    name: file.to_owned(),
                    bytes: done.text.into_bytes(),
                };
                (body, Some(upload))
            }
        }
        Err(error) => {
            let reason = bot.scrub.clean(&format!("{error:#}"));
            eprintln!("[-] failed: {reason}");
            (
                view::failed(&bot.config, &reason, Some(started.elapsed().as_secs_f64())),
                None,
            )
        }
    }
}

/// `--try`: what the bot would send for a file, without Discord. The
/// messages go to standard output and the file next to the input.
pub async fn try_file(bot: Arc<Bot>, path: &Path) -> Result<()> {
    let source = tokio::fs::read(path)
        .await
        .with_context(|| format!("could not read {}", path.display()))?;
    let started = Instant::now();
    let progress = Progress {
        phase: Phase::Capture,
        round: None,
        label: None,
        size: source.len() as u64,
        started,
    };
    println!("{}", view::running(&bot.config, &progress));
    let (sender, mut receiver) = watch::channel(progress);
    let watcher = bot.clone();
    let printer = tokio::spawn(async move {
        while receiver.changed().await.is_ok() {
            let progress = receiver.borrow_and_update().clone();
            println!("{}", view::running(&watcher.config, &progress));
        }
    });
    let outcome = deobfuscate(&bot, source, &sender).await;
    drop(sender);
    let _ = printer.await;
    let (body, upload) = result_message(&bot, outcome, started);
    println!("{body}");
    if let Some(upload) = upload {
        let target = path.with_file_name(format!("bot_{}", upload.name));
        tokio::fs::write(&target, &upload.bytes).await?;
        eprintln!("[+] file: {}", target.display());
    }
    Ok(())
}

/// Edits the message as the work goes, until the sender is dropped.
async fn show_progress(
    bot: &Bot,
    channel: u64,
    message: u64,
    mut receiver: watch::Receiver<Progress>,
) {
    let mut shown = String::new();
    let mut last_edit = Instant::now();
    let mut tick = tokio::time::interval(TICK);
    tick.set_missed_tick_behavior(tokio::time::MissedTickBehavior::Delay);
    tick.tick().await;
    loop {
        tokio::select! {
            changed = receiver.changed() => if changed.is_err() { return },
            _ = tick.tick() => {}
        }
        let wait = PACE.saturating_sub(last_edit.elapsed());
        if !wait.is_zero() {
            tokio::time::sleep(wait).await;
        }
        if receiver.has_changed().is_err() {
            return;
        }
        let body = view::running(&bot.config, &receiver.borrow_and_update());
        let text = body.to_string();
        if text == shown {
            continue;
        }
        last_edit = Instant::now();
        // A progress edit is skipped when rate limited: the next one catches up.
        if bot
            .rest
            .edit(channel, message, &body, None, Limit::Skip)
            .await
            .is_ok()
        {
            shown = text;
        }
    }
}

struct Done {
    text: String,
    label: Option<String>,
    functions: Option<u64>,
    unlifted: u64,
    trace: bool,
    seconds: f64,
}

async fn download(bot: &Bot, url: &str) -> Result<Vec<u8>> {
    let limit = (bot.config.max_size_mb * 1024.0 * 1024.0) as usize;
    let mut response = bot
        .rest
        .http
        .get(url)
        .send()
        .await
        .and_then(reqwest::Response::error_for_status)
        .context("could not download the file from Discord")?;
    let mut data =
        Vec::with_capacity(response.content_length().unwrap_or(0).min(limit as u64) as usize);
    while let Some(chunk) = response.chunk().await.context("the download broke off")? {
        data.extend_from_slice(&chunk);
        if data.len() > limit {
            bail!("the file is over the size limit");
        }
    }
    Ok(data)
}

async fn deobfuscate(
    bot: &Bot,
    source: Vec<u8>,
    progress: &watch::Sender<Progress>,
) -> Result<Done> {
    let folder = tempfile::Builder::new().prefix("deob_bot_").tempdir()?;
    let input = folder.path().join("input.lua");
    let output = folder.path().join("output.lua");
    tokio::fs::write(&input, source).await?;

    let started = Instant::now();
    let mut command = tokio::process::Command::new(&bot.deob);
    command
        .arg(&input)
        .arg("-o")
        .arg(&output)
        .arg("--json")
        .current_dir(folder.path())
        .env("NO_COLOR", "1")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .kill_on_drop(true);
    if let Some(root) = &bot.config.root {
        command.env("DEOB_ROOT", root);
    }
    #[cfg(windows)]
    command.creation_flags(0x0800_0000); // CREATE_NO_WINDOW
    let mut child = command
        .spawn()
        .context("could not start the deobfuscator")?;
    let stdout = child
        .stdout
        .take()
        .context("no output from the deobfuscator")?;
    let mut stderr = child
        .stderr
        .take()
        .context("no output from the deobfuscator")?;
    let log = tokio::spawn(async move {
        let mut text = String::new();
        let _ = stderr.read_to_string(&mut text).await;
        text
    });

    let mut label = None;
    let mut done: Option<Value> = None;
    let mut error = None;
    let read = async {
        let mut lines = BufReader::new(stdout).lines();
        while let Some(line) = lines.next_line().await? {
            let Ok(event) = serde_json::from_str::<Value>(&line) else {
                continue;
            };
            match event["event"].as_str() {
                Some("start") => {
                    label = event["version"].as_str().and_then(view::label);
                    progress.send_modify(|progress| progress.label = label.clone());
                }
                Some("stage") => {
                    let phase = match event["stage"].as_str() {
                        Some("lift") => Phase::Lift,
                        Some("write") => Phase::Write,
                        _ => Phase::Capture,
                    };
                    progress.send_if_modified(|progress| {
                        let forward = phase >= progress.phase;
                        if forward {
                            progress.phase = phase;
                            progress.round = event["round"].as_i64();
                        }
                        forward
                    });
                }
                Some("done") => done = Some(event),
                Some("error") => error = event["message"].as_str().map(str::to_owned),
                _ => {}
            }
        }
        child.wait().await
    };
    let limit = Duration::from_secs(bot.config.timeout);
    let status = match tokio::time::timeout(limit, read).await {
        Ok(status) => status?,
        Err(_) => {
            let _ = child.start_kill();
            bail!("it took longer than {}s", bot.config.timeout);
        }
    };
    if let Some(error) = error {
        bail!("{error}");
    }
    let Some(done) = done else {
        let log = log.await.unwrap_or_default();
        let last = log
            .lines()
            .rev()
            .find(|line| !line.trim().is_empty())
            .unwrap_or_default();
        bail!("the deobfuscator stopped ({status}) {last}");
    };
    progress.send_modify(|progress| progress.phase = Phase::Write);
    let bytes = tokio::fs::read(&output)
        .await
        .context("the deobfuscator wrote no output")?;
    Ok(Done {
        text: bot.scrub.clean(&String::from_utf8_lossy(&bytes)),
        label,
        functions: done["functions"].as_u64(),
        unlifted: done["unlifted"].as_u64().unwrap_or(0),
        trace: done["trace"].as_bool().unwrap_or(false),
        seconds: started.elapsed().as_secs_f64(),
    })
}
