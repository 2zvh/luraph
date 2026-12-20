use crate::capture::{Harness, Live, Trace, TraceInput, appended};
use crate::constant_dump::Merge;
use crate::lift::{Input, LARGE_DUMP, Stats};
use crate::process::Deadline;
use crate::{devirt, textpass, trace};
use anyhow::{Context, Result, bail};
use serde_json::{Map, Value};
use std::cmp::Reverse;
use std::collections::BTreeSet;
use std::env;
use std::fmt::Display;
use std::fs;
use std::io::{BufReader, BufWriter, Write};
use std::path::{Path, PathBuf};
use std::str::FromStr;
use std::time::{Duration, Instant};

pub fn flag(name: &str) -> bool {
    env::var_os(name).is_some_and(|value| !value.is_empty())
}

pub fn setting<T: FromStr>(name: &str, default: T) -> Result<T>
where
    T::Err: Display,
{
    match env::var(name) {
        Ok(value) => value
            .parse()
            .map_err(|error| anyhow::anyhow!("{name}: {error}")),
        Err(env::VarError::NotPresent) => Ok(default),
        Err(error) => Err(error.into()),
    }
}

struct Runtime<'a> {
    harness: &'a Harness,
    input: &'a Input<'a>,
    once_file: PathBuf,
    live: Option<Live>,
    tried: bool,
}

fn trace_settings<'a>(
    input: &Input<'a>,
    path: &'a Path,
    config: &'a Map<String, Value>,
    timeout: Duration,
) -> TraceInput<'a> {
    TraceInput {
        source: input.patched,
        chunks: input.chunks,
        path,
        config,
        path2d: input.path2d,
        timeout,
        keep: false,
    }
}

impl<'a> Runtime<'a> {
    fn new(harness: &'a Harness, input: &'a Input<'a>) -> Self {
        Self {
            harness,
            input,
            once_file: appended(&input.trace_path, ".constant_round.harness.luau"),
            live: None,
            tried: false,
        }
    }

    fn live_fetch(&self) -> bool {
        !flag("DEOB_NO_FETCH") && !flag("DEOB_NO_SERVE")
    }

    fn timeout(&self) -> Duration {
        Duration::from_secs(self.input.args.timeout)
    }

    /// Starts the live session, whose capture replaces the one of the first
    /// run: numbers of tables only hold for the run that gave them. True if it
    /// did so now.
    fn open(&mut self, deadline: &Deadline<'_>) -> bool {
        if self.tried || flag("DEOB_NO_SERVE") {
            return false;
        }
        self.tried = true;
        let settings = trace_settings(self.input, &self.once_file, self.input.cfg, self.timeout());
        let result = Live::start(self.harness, settings, deadline).and_then(|(live, first)| {
            let served = trace::contract(&first.body);
            if flag("DEOB_SERVE_DIFF") {
                fs::write(
                    appended(&self.input.trace_path, ".serve_run.txt"),
                    self.input.run_text,
                )?;
                fs::write(
                    appended(&self.input.trace_path, ".serve_served.txt"),
                    &served,
                )?;
            }
            if !trace::same_contract(&served, self.input.run_text) {
                bail!("trace differs from the initial run");
            }
            self.synchronize(first)?;
            Ok(live)
        });
        match result {
            Ok(live) => {
                self.live = Some(live);
                true
            }
            Err(error) => {
                progress!(
                    "[!] live harness unavailable ({error:#}); using offline constant rounds"
                );
                false
            }
        }
    }

    fn synchronize(&self, mut first: Trace) -> Result<()> {
        let snapshot = first
            .take_line("PROTOS")
            .filter(|data| !data.starts_with("error:"))
            .context("live session did not capture matching prototypes")?;
        let original = fs::read_to_string(&self.input.ppath)?;
        if !is_complete(&original, &snapshot)? {
            bail!("it captured less than the first run");
        }
        let path = &self.input.ppath;
        let mut file = tempfile::NamedTempFile::new_in(
            path.parent().context("capture has no parent directory")?,
        )?;
        file.write_all(snapshot.as_bytes())?;
        file.persist(path)?;
        Ok(())
    }

    fn fetch(
        &mut self,
        paths: &[String],
        patches: &str,
        deadline: &Deadline<'_>,
    ) -> Result<String> {
        if self.open(deadline) {
            return Err(devirt::Replaced.into());
        }
        let timeout = self.timeout();
        let live = self.live.as_mut().context("live harness unavailable")?;
        let mut answer = live.request(&paths.join(";"), patches, "fetch", deadline, timeout)?;
        let value = answer
            .take_line("FETCH")
            .context("missing live constant result")?;
        if value.starts_with("error:") {
            bail!("{}", trim(&value, 300));
        }
        Ok(value)
    }

    fn force(
        &mut self,
        paths: &[String],
        patches: &str,
        deadline: &Deadline<'_>,
    ) -> Result<String> {
        self.open(deadline);
        let requests = paths.join(";");
        let timeout = self.timeout();
        let traced = if let Some(live) = &mut self.live {
            match live.request(&requests, patches, "dump", deadline, timeout) {
                Ok(trace) => Some(trace),
                Err(error) => {
                    progress!("[!] live harness failed ({error:#}); starting a fresh run");
                    self.live = None;
                    None
                }
            }
        } else {
            None
        };
        let mut trace = match traced {
            Some(trace) => trace,
            None => {
                let mut config = self.input.cfg.clone();
                config.insert("force_req".into(), requests.into());
                config.insert("force_buf".into(), patches.into());
                let settings = trace_settings(
                    self.input,
                    &self.once_file,
                    &config,
                    timeout.min(deadline.remaining()?),
                );
                self.harness
                    .run_with_cancel(settings, Some(deadline.cancel))
                    .context("run failed")?
            }
        };
        match trace.take_line("PROTOS") {
            Some(value) if value.starts_with("error:") => bail!("{}", trim(&value, 300)),
            Some(value) => Ok(value),
            None => bail!(
                "no protos ({})",
                trace
                    .body
                    .lines()
                    .find(|line| line.starts_with("-- run status: "))
                    .unwrap_or("?")
            ),
        }
    }
}

/// Whether a capture has the script's first function of another, and as many
/// functions: how often some are made depends on the time.
fn is_complete(first: &str, live: &str) -> Result<bool> {
    let first: Value = serde_json::from_str(first)?;
    let live: Value = serde_json::from_str(live)?;
    let functions = |capture: &Value| capture["protos"].as_object().map(Map::len);
    let root = |capture: &Value| {
        let id = match &capture["root_callee"] {
            Value::String(id) => id.clone(),
            id => id.to_string(),
        };
        let proto = &capture["protos"][&id];
        (
            proto["__seq"].as_u64(),
            proto["__maker"]["s"].as_str().map(str::to_owned),
        )
    };
    Ok(
        functions(&live).context("no prototypes")? >= functions(&first).unwrap_or_default()
            && root(&live) == root(&first),
    )
}

fn trim(text: &str, limit: usize) -> &str {
    &text[..text
        .char_indices()
        .nth(limit)
        .map_or(text.len(), |(index, _)| index)]
}

/// What one walk over the script gave.
pub struct Round {
    pub text: String,
    pub stats: Stats,
    /// Constants that the script has not decoded yet.
    pub requests: BTreeSet<String>,
    /// Changes of the script's data, which decide what it decodes.
    pub patches: String,
    /// The walked run of the script had these changes already.
    pub same_patches: bool,
    /// Nothing that the walk took for granted turned out to be wrong.
    pub settled: bool,
    /// It found out something that the next one can use.
    pub learned: bool,
    /// The live session answered all requests: only the next walk can tell
    /// whether later changes of the data make up for missing answers.
    pub live: bool,
    /// The time it took to answer them. The next walk knows the answers.
    pub waited: Duration,
}

/// One walk over the script, asking the live session for what it needs.
fn lift_round(
    engine: &mut devirt::Engine,
    runtime: &mut Runtime<'_>,
    patches: &str,
    deadline: &Deadline<'_>,
) -> Result<Round> {
    let live = runtime.live_fetch();
    loop {
        let capture = fs::read_to_string(&runtime.input.ppath)?;
        let mut waited = Duration::ZERO;
        let mut fetch = |request: &str, patches: &str| {
            let start = Instant::now();
            let answer = runtime.fetch(&[request.to_owned()], patches, deadline);
            waited += start.elapsed();
            answer
        };
        let fetch: devirt::Fetch<'_> = &mut fetch;
        match engine.lift(&capture, patches, live.then_some(fetch), deadline) {
            Ok(round) => return Ok(Round { waited, ..round }),
            Err(error) if error.is::<devirt::Replaced>() => {}
            Err(error) => return Err(error),
        }
    }
}

/// How good a lift is: less is better.
type Score = (bool, u32, u32, Reverse<u32>);

struct Best {
    stats: Stats,
    score: Score,
    file: PathBuf,
    round: i64,
}

pub fn run(
    harness: &Harness,
    ast: &Path,
    config: &Input<'_>,
    mut engine: devirt::Engine,
    deadline: &Deadline<'_>,
    checkpoint: &mut Option<Stats>,
) -> Result<Stats> {
    let mut runtime = Runtime::new(harness, config);
    // Otherwise the first request starts the session, and the walk over: that
    // saves scripts without requests a run.
    if runtime.live_fetch() && fs::metadata(&config.ppath)?.len() >= LARGE_DUMP {
        runtime.open(deadline);
    }
    let max = i64::from(config.args.devirt_rounds).min(setting("DEVIRT_MAX_FULL_LIFTS", 6)?);
    let stall_limit = setting("DEVIRT_BLOCK_STALL", 3)?;
    let round_budget = setting::<f64>("DEVIRT_ROUND_BUDGET", 240.0)?;
    let start = Instant::now();
    let mut requested = BTreeSet::new();
    let mut last_patches = String::new();
    let mut stalled = 0;
    let mut best: Option<Best> = None;
    let mut last_round = 0;
    let best_path = appended(&config.dpath, ".best");
    for round in 1..=max {
        last_round = round;
        deadline.remaining()?;
        if best.is_some() && round_budget != 0.0 && start.elapsed().as_secs_f64() >= round_budget {
            progress!("[*] constant-round time budget reached");
            break;
        }
        let time = Instant::now();
        progress!("[*] devirtualizing (round {round})...");
        crate::ui::stage("lift", Some(round));
        let Round {
            text,
            stats,
            requests,
            patches,
            same_patches,
            settled,
            learned,
            live,
            waited,
        } = lift_round(&mut engine, &mut runtime, &last_patches, deadline)?;
        let new: Vec<_> = requests.difference(&requested).collect();
        progress!(
            "[*]   {} functions, {} unlifted blocks, {} unstructured jumps, {} new constant requests ({:.1}s)",
            stats.functions,
            stats.errors,
            stats.fallbacks,
            new.len(),
            time.elapsed().as_secs_f64()
        );
        if flag("DEVIRT_REQS") {
            for request in &new {
                progress!("[*]     request {request}");
            }
        }
        let score = (
            !settled,
            stats.errors,
            stats.fallbacks,
            Reverse(stats.functions),
        );
        let improved = best.as_ref().is_none_or(|current| score < current.score);
        if improved {
            stalled = if best
                .as_ref()
                .is_none_or(|current| stats.errors < current.stats.errors)
            {
                0
            } else {
                stalled + 1
            };
            fs::write(&best_path, textpass::polish(ast, &text)?)?;
            best = Some(Best {
                stats,
                score,
                file: best_path.clone(),
                round,
            });
        } else {
            stalled += 1;
        }
        // The live session has the changes that all walks so far found.
        let same_patches = if live {
            patches == last_patches
        } else {
            same_patches
        };
        let complete = stats.errors == 0 && stats.fallbacks == 0;
        // What another run of the script would decode.
        let more =
            !new.is_empty() || !same_patches && !(requested.is_empty() && requests.is_empty());
        if round == max
            || settled && complete
            || stall_limit > 0 && stalled >= stall_limit
            || settled && !learned && !more
        {
            break;
        }
        let next = start.elapsed() + time.elapsed().saturating_sub(waited);
        if round_budget != 0.0 && next.as_secs_f64() >= round_budget {
            progress!("[*] keeping the best lift within the constant-round time budget");
            break;
        }
        if improved {
            let path = appended(&config.dpath, ".partial");
            let mut file = BufWriter::new(fs::File::create(path)?);
            writeln!(
                file,
                "-- Intermediate lift; constant rounds remained when it was saved."
            )?;
            std::io::copy(&mut fs::File::open(&best_path)?, &mut file)?;
            writeln!(file)?;
            file.flush()?;
            *checkpoint = Some(stats);
        }
        requested.extend(requests);
        last_patches = patches;
        if !more || live {
            continue;
        }
        let paths: Vec<_> = requested.iter().cloned().collect();
        let now = Instant::now();
        let mut force = |requests: &[String]| runtime.force(requests, &last_patches, deadline);
        let result = force(&paths).or_else(|error| {
            if !allocation_error(&error) {
                return Err(error);
            }
            if flag("DEVIRT_MERGE") {
                let base = serde_json::from_reader(BufReader::new(fs::File::open(&config.ppath)?))?;
                let mut merge = Merge::new(base)?;
                let todo: Vec<_> = paths
                    .iter()
                    .filter(|path| !merge.has(path))
                    .cloned()
                    .collect();
                let mut budget = setting("DEVIRT_MERGE_BUDGET", 64)?;
                let count = merge_fitting(&mut force, &todo, &mut budget, &mut merge);
                if count != 0 {
                    progress!("[*]   merge: decoded {count} new constants across fitting subsets");
                    return Ok(serde_json::to_string(&merge.finish())?);
                }
            } else if flag("DEVIRT_BISECT") {
                let mut budget = setting("DEVIRT_BISECT_BUDGET", 24)?;
                if let Some((picked, line)) = bisect(&mut force, &paths, &mut budget) {
                    progress!(
                        "[*]   decoded {} of {} requested constants",
                        picked.len(),
                        paths.len()
                    );
                    return Ok(line);
                }
            }
            Err(error)
        });
        if flag("DEVIRT_TIMING") {
            progress!("[*]   constant run {:.1}s", now.elapsed().as_secs_f64());
        }
        match result {
            Ok(line) => fs::write(&config.ppath, line)?,
            Err(error) => {
                progress!(
                    "[!] constant request run gave no protos: {}",
                    trim(&format!("{error:#}"), 400)
                );
                break;
            }
        }
    }
    let best = best.context("at least one full lift is required")?;
    if best.round != last_round {
        progress!("[*] selected lift from round {}", best.round);
    }
    let mut text = textpass::finish(ast, &fs::read_to_string(&best.file)?)?;
    text.push('\n');
    fs::write(&config.dpath, text)?;
    Ok(best.stats)
}

fn allocation_error(error: &anyhow::Error) -> bool {
    format!("{error:#}").contains("block too big")
}

fn bisect(
    force: &mut impl FnMut(&[String]) -> Result<String>,
    requests: &[String],
    budget: &mut i64,
) -> Option<(Vec<String>, String)> {
    if *budget <= 0 || requests.is_empty() {
        return None;
    }
    *budget -= 1;
    match force(requests) {
        Ok(line) => return Some((requests.to_vec(), line)),
        Err(error) if requests.len() == 1 || !allocation_error(&error) => return None,
        Err(_) => {}
    }
    let (left, right) = requests.split_at(requests.len() / 2);
    let left = bisect(force, left, budget);
    let right = bisect(force, right, budget);
    match (left, right) {
        (Some(left), Some(right)) => {
            if *budget > 0 {
                *budget -= 1;
                let joined: Vec<_> = left.0.iter().chain(&right.0).cloned().collect();
                if let Ok(line) = force(&joined) {
                    return Some((joined, line));
                }
            }
            Some(if left.0.len() >= right.0.len() {
                left
            } else {
                right
            })
        }
        (left, right) => left.or(right),
    }
}

fn merge_fitting(
    force: &mut impl FnMut(&[String]) -> Result<String>,
    requests: &[String],
    budget: &mut i64,
    merge: &mut Merge,
) -> usize {
    if *budget <= 0 || requests.is_empty() {
        return 0;
    }
    *budget -= 1;
    match force(requests) {
        Ok(line) => match serde_json::from_str(&line)
            .context("invalid subset dump")
            .and_then(|dump| merge.subset(&dump))
        {
            Ok(count) => {
                progress!(
                    "[*]   merge: subset of {} fit -> +{count} constants",
                    requests.len()
                );
                count
            }
            Err(error) => {
                progress!("[!]   merge: subset merge failed ({error:#})");
                0
            }
        },
        Err(error) if requests.len() > 1 && allocation_error(&error) => {
            let (left, right) = requests.split_at(requests.len() / 2);
            merge_fitting(force, left, budget, merge) + merge_fitting(force, right, budget, merge)
        }
        Err(_) => 0,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_live_capture_must_hold_the_first_one() {
        // Table ids belong to the process that wrote them: the root is found
        // by when and where it was made.
        let a = r#"{"root_callee":1,"protos":{"1":{"__seq":6,"__maker":{"s":"a"}},"4":{"__seq":9,"__maker":{"s":"b"}}}}"#;
        let b = r#"{"root_callee":3,"protos":{"2":{"__seq":9,"__maker":{"s":"b"}},"3":{"__seq":6,"__maker":{"s":"a"}}}}"#;
        assert!(is_complete(a, b).unwrap());
        let other_root = b.replace(r#""root_callee":3"#, r#""root_callee":2"#);
        assert!(!is_complete(a, &other_root).unwrap());
        let fewer = r#"{"root_callee":3,"protos":{"3":{"__seq":6,"__maker":{"s":"a"}}}}"#;
        assert!(!is_complete(a, fewer).unwrap());
        assert!(is_complete(fewer, b).unwrap());
    }
}
