use crate::capture::{Chunks, Harness, appended, executable};
use crate::devirt;
use crate::process::Deadline;
use crate::rounds;
use crate::textpass;
use anyhow::{Result, bail};
use serde_json::{Map, Value};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::AtomicBool;
use std::time::{Duration, Instant};

pub const LARGE_DUMP: u64 = 2 * 1024 * 1024;

#[derive(Clone)]
pub struct Input<'a> {
    pub source_path: &'a Path,
    pub trace_path: PathBuf,
    pub debug: bool,
    pub obfuscator: &'static str,
    pub patched: &'a [u8],
    pub cfg: &'a Map<String, Value>,
    pub chunks: &'a Chunks,
    pub path2d: &'a Value,
    pub run_text: &'a str,
    pub ppath: PathBuf,
    pub dpath: PathBuf,
    pub chunk_paths: &'a [PathBuf],
    pub args: Arguments,
}

#[derive(Clone)]
pub struct Arguments {
    pub timeout: u64,
    pub devirt_rounds: u32,
}

#[derive(Clone, Copy, Default)]
pub struct Stats {
    pub errors: u32,
    pub fallbacks: u32,
    pub functions: u32,
}

fn limit(key: &str, default: u64) -> Duration {
    let millis = env::var(key)
        .ok()
        .and_then(|value| value.parse::<f64>().ok())
        .filter(|value| value.is_finite() && *value > 0.0)
        .map_or(default, |value| (value as u64).clamp(10_000, 600_000));
    Duration::from_millis(millis)
}

/// Lifts the script into `config.dpath`. When a later round fails, the last
/// complete lift is kept.
pub fn run(root: &Path, harness: &Harness, config: &Input<'_>) -> Result<Stats> {
    let ast = executable(root, "luau-ast")?;
    let cancel = AtomicBool::new(false);
    let deadline = Deadline {
        start: Instant::now(),
        hard: limit("DEOB_CANDIDATE_TIMEOUT_MS", 300_000),
        cancel: &cancel,
    };
    let mut checkpoint = None;
    let result = textpass::deep(|| {
        let v14 = config.obfuscator.contains("v14");
        let engine = devirt::Engine::new(&ast, config.source_path, config.chunk_paths, v14)?;
        rounds::run(harness, &ast, config, engine, &deadline, &mut checkpoint)
    })
    .flatten();
    let partial = appended(&config.dpath, ".partial");
    let report = match (result, checkpoint) {
        (Ok(stats), _) => Ok(stats),
        (Err(error), Some(stats)) => {
            progress!("[!] lift interrupted: {error:#}");
            progress!("[!] using the last completed lift");
            fs::copy(&partial, &config.dpath)
                .map(|_| stats)
                .map_err(Into::into)
        }
        (Err(error), None) => Err(error),
    }
    .and_then(|stats| {
        if stats.functions == 0 {
            bail!("no functions recovered");
        }
        Ok(stats)
    });
    for suffix in [".round", ".best"] {
        let _ = fs::remove_file(appended(&config.dpath, suffix));
    }
    if !config.debug {
        let _ = fs::remove_file(&partial);
    }
    report
}
