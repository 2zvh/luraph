/// A step of the work, shown with `--verbose`.
macro_rules! progress {
    ($($arg:tt)*) => {
        if $crate::ui::verbose() {
            eprintln!($($arg)*);
        }
    };
}

mod capture;
mod constant_dump;
mod dataflow;
mod detect;
mod devirt;
mod dominators;
mod driver;
mod dump;
mod graph;
mod instrument;
mod keyargs;
mod lift;
mod lower;
mod names;
mod process;
mod rounds;
mod textpass;
mod trace;
mod ui;
mod walk;

use anyhow::{Context, Result, bail};
use capture::{Harness, appended};
use detect::Plugin;
use serde_json::{Map, Value};
use std::borrow::Cow;
use std::collections::HashSet;
use std::env;
use std::ffi::{OsStr, OsString};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

const USAGE: &str = "Usage: luraph-deob <file.lua | folder> [...] [-o <output.lua>] [--detect | --no-devirt] [--debug] [--verbose] [--json]";

pub struct Args {
    inputs: Vec<PathBuf>,
    output: Option<PathBuf>,
    plugin: Option<Plugin>,
    detect: bool,
    help: bool,
    no_devirt: bool,
    no_hooks: bool,
    no_fold: bool,
    debug: bool,
    verbose: bool,
    json: bool,
    strings: bool,
    keep_harness: bool,
    keep_preamble: bool,
    timeout: u64,
    budget: u64,
    max_runs: u32,
    devirt_rounds: u32,
    executor: String,
    input_text: Option<String>,
    prelude: Option<PathBuf>,
    config: Option<Map<String, Value>>,
}

impl Default for Args {
    fn default() -> Self {
        Self {
            inputs: Vec::new(),
            output: None,
            plugin: None,
            detect: false,
            help: false,
            no_devirt: false,
            no_hooks: false,
            no_fold: false,
            debug: false,
            verbose: false,
            json: false,
            strings: false,
            keep_harness: false,
            keep_preamble: false,
            timeout: 90,
            budget: 30,
            max_runs: 12,
            devirt_rounds: 200,
            executor: "Wave".to_owned(),
            input_text: None,
            prelude: None,
            config: None,
        }
    }
}

fn number<T: std::str::FromStr>(value: OsString, flag: &str) -> Result<T> {
    value
        .to_str()
        .and_then(|text| text.parse().ok())
        .with_context(|| format!("{flag} expects a nonnegative integer"))
}

fn utf8(value: OsString, flag: &str) -> Result<String> {
    value
        .into_string()
        .map_err(|_| anyhow::anyhow!("{flag} expects UTF-8 text"))
}

impl Args {
    fn parse(argv: impl IntoIterator<Item = OsString>) -> Result<Self> {
        let mut args = Self::default();
        let mut argv = argv.into_iter();
        while let Some(item) = argv.next() {
            let flag = item.to_string_lossy();
            let mut value = || {
                argv.next()
                    .with_context(|| format!("missing value for {flag}"))
            };
            match flag.as_ref() {
                "-h" | "--help" => args.help = true,
                "--detect" => args.detect = true,
                "--plugin" => {
                    let plugin = utf8(value()?, &flag)?;
                    args.plugin = Some(Plugin::from_argument(&plugin).with_context(|| {
                        format!("unknown plugin {plugin} (luraph_v14, luraph_v15, luarmor_client)")
                    })?);
                }
                "--no-devirt" => args.no_devirt = true,
                "--no-hooks" => args.no_hooks = true,
                "--no-fold" => args.no_fold = true,
                "--debug" => args.debug = true,
                "-v" | "--verbose" => args.verbose = true,
                "--json" => args.json = true,
                "--strings" => args.strings = true,
                "--keep-harness" => args.keep_harness = true,
                "--keep-preamble" => args.keep_preamble = true,
                "-o" | "--output" => args.output = Some(PathBuf::from(value()?)),
                "--timeout" => args.timeout = number(value()?, &flag)?,
                "--budget" => args.budget = number(value()?, &flag)?,
                "--max-runs" => args.max_runs = number(value()?, &flag)?,
                "--devirt-rounds" => args.devirt_rounds = number(value()?, &flag)?,
                "--executor" => args.executor = utf8(value()?, &flag)?,
                "--input-text" => args.input_text = Some(utf8(value()?, &flag)?),
                "--prelude-file" => args.prelude = Some(PathBuf::from(value()?)),
                "--cfg-json" => {
                    let text = utf8(value()?, &flag)?;
                    let text = if let Some(path) = text.strip_prefix('@') {
                        fs::read_to_string(path)
                            .with_context(|| format!("could not read {path}"))?
                    } else {
                        text
                    };
                    args.config =
                        Some(serde_json::from_str(&text).context("invalid --cfg-json object")?);
                }
                "--" => {
                    args.inputs.extend(argv.map(PathBuf::from));
                    break;
                }
                _ if flag.starts_with('-') => bail!("unknown option {flag}"),
                _ => args.inputs.push(PathBuf::from(item)),
            }
        }
        Ok(args)
    }

    fn plugin_for(&self, bytes: &[u8]) -> (Plugin, f64) {
        self.plugin
            .map_or_else(|| detect::detect(bytes), |plugin| (plugin, 1.0))
    }
}

struct Job<'a> {
    input: &'a Path,
    args: &'a Args,
    plugin: Plugin,
    trace: PathBuf,
    base: PathBuf,
}

impl Job<'_> {
    fn path(&self, suffix: &str) -> PathBuf {
        appended(&self.base, suffix)
    }
}

fn supported(path: &Path) -> bool {
    path.extension()
        .and_then(OsStr::to_str)
        .is_some_and(|ext| ext.eq_ignore_ascii_case("lua") || ext.eq_ignore_ascii_case("luau"))
}

fn inputs(paths: &[PathBuf]) -> Result<Vec<PathBuf>> {
    let mut seen = HashSet::new();
    let mut result = Vec::new();
    for path in paths {
        let absolute = std::path::absolute(path)?;
        if absolute.is_dir() {
            let mut entries: Vec<_> = fs::read_dir(&absolute)?.collect::<std::io::Result<_>>()?;
            entries.sort_by_key(fs::DirEntry::file_name);
            for entry in entries {
                let path = entry.path();
                if entry.file_type()?.is_file() && supported(&path) && seen.insert(path.clone()) {
                    result.push(path);
                }
            }
        } else if absolute.is_file() {
            if !supported(&absolute) {
                ui::warn(&format!(
                    "unsupported extension for {} (expected .lua, .luau)",
                    path.display()
                ));
            } else if seen.insert(absolute.clone()) {
                result.push(absolute);
            }
        } else {
            ui::warn(&format!("path not found, skipping: {}", path.display()));
        }
    }
    Ok(result)
}

fn same_file(a: &Path, b: &Path) -> bool {
    if let (Ok(a), Ok(b)) = (std::path::absolute(a), std::path::absolute(b)) {
        if a == b
            || (cfg!(windows)
                && a.to_string_lossy()
                    .eq_ignore_ascii_case(&b.to_string_lossy()))
        {
            return true;
        }
        same_file::is_same_file(a, b).unwrap_or(false)
    } else {
        false
    }
}

fn copy(from: &Path, to: &Path) -> Result<()> {
    if let Some(parent) = to.parent().filter(|parent| !parent.as_os_str().is_empty()) {
        fs::create_dir_all(parent)?;
    }
    fs::copy(from, to).with_context(|| format!("could not write {}", to.display()))?;
    Ok(())
}

fn artifact_base(output: &Path) -> PathBuf {
    let output = output.to_string_lossy();
    if let Some(base) = output
        .strip_suffix(".deobf.luau")
        .or_else(|| output.strip_suffix(".luau"))
    {
        return PathBuf::from(base);
    }
    PathBuf::from(output.as_ref())
}

fn publish_artifacts(job: &Job<'_>, dir: &Path, output: &Path, base: &Path) -> Result<()> {
    let name = job.base.file_name().unwrap_or_default().to_string_lossy();
    for item in fs::read_dir(dir)? {
        let item = item?;
        let filename = item.file_name();
        let filename = filename.to_string_lossy();
        let Some(suffix) = filename
            .strip_prefix(name.as_ref())
            .filter(|suffix| suffix.starts_with('.'))
        else {
            continue;
        };
        let keep = job.args.debug
            || (suffix == ".strings.txt"
                && (job.args.strings || env::var("DEOB_FULL_CAPTURE").as_deref() == Ok("1")))
            || (suffix == ".deobf.luau.harness.luau" && job.args.keep_harness)
            || (suffix.starts_with(".cfg")
                && env::var_os("DEOB_KEEP_CFG").is_some_and(|flag| !flag.is_empty()));
        if keep {
            let dest = appended(base, suffix);
            if !same_file(&dest, output) && !same_file(&dest, job.input) {
                copy(&item.path(), &dest)?;
                progress!("[+] artifact: {}", dest.display());
            }
        }
    }
    Ok(())
}

fn process_file(
    input: &Path,
    args: &Args,
    root: &Path,
    harness: &mut Option<Harness>,
) -> Result<()> {
    let raw = fs::read(input)?;
    let (plugin, confidence) = args.plugin_for(&raw);
    progress!(
        "[*] obfuscator: {} (detected, {confidence:.2})",
        plugin.label()
    );
    let (version, matches) = match plugin {
        Plugin::V15 => ("v15.1", true),
        Plugin::V14 => ("v14", false),
        Plugin::Luarmor => ("Luarmor", false),
        Plugin::Generic => ("unknown", false),
    };
    ui::event(serde_json::json!({
        "event": "start", "format": plugin.label(), "version": version, "matches": matches
    }));
    ui::done(&format!(
        "{} {} {} {}",
        ui::paint("Deobfuscating", ui::WHITE),
        ui::paint(version, ui::CYAN),
        ui::paint("(matches v15.1)", ui::GRAY),
        if matches {
            ui::paint("true", ui::GREEN)
        } else {
            ui::paint("false", ui::RED)
        }
    ));
    if plugin == Plugin::Luarmor {
        bail!("Luarmor whitelist loader detected. This CLI supports detection of this format.");
    }

    let workdir = tempfile::Builder::new().prefix("deobf_rust_").tempdir()?;
    let name = input.file_name().context("input filename missing")?;
    let name_lossy = name.to_string_lossy();
    let stem = name_lossy
        .strip_suffix(".luau")
        .or_else(|| name_lossy.strip_suffix(".lua"))
        .unwrap_or(&name_lossy);
    let outdir = input
        .parent()
        .context("input directory missing")?
        .join("output");
    let output = args.output.clone().unwrap_or_else(|| outdir.join(name));
    if same_file(&output, input) {
        bail!("output path points to the input file");
    }
    let base = args
        .output
        .as_ref()
        .map_or_else(|| outdir.join(stem), |path| artifact_base(path));
    let job = Job {
        input,
        args,
        plugin,
        trace: workdir.path().join(format!("{stem}.deobf.luau")),
        base: workdir.path().join(stem),
    };
    let result = (|| {
        let source = detect::restore_header(&raw);
        let fixed_path = job.path(".src.lua");
        let mut source_path = input;
        if let Cow::Owned(bytes) = &source {
            progress!("[*] header comment ran into the code: split it");
            fs::write(&fixed_path, bytes)?;
            source_path = &fixed_path;
        }
        if harness.is_none() {
            *harness = Some(Harness::load(root)?);
        }
        let (result, stats) =
            driver::run(&job, root, harness.as_ref().unwrap(), source_path, &source)?;
        ui::stage("write", None);
        write_output(&result, &output)?;
        progress!("[+] result: {}", output.display());
        Ok(stats)
    })();
    let artifacts = publish_artifacts(&job, workdir.path(), &output, &base);
    let stats = result.and_then(|stats| artifacts.map(|()| stats))?;
    ui::event(serde_json::json!({
        "event": "done",
        "trace": stats.is_none(),
        "functions": stats.map(|stats| stats.functions),
        "unlifted": stats.map(|stats| stats.errors),
    }));
    match stats {
        Some(stats) => {
            ui::done(&format!(
                "{} {}",
                ui::paint("Functions Recovered:", ui::WHITE),
                ui::paint(&stats.functions.to_string(), ui::CYAN)
            ));
            ui::done(&ui::paint("Deobfuscated Successfully! :3", ui::PINK));
        }
        None if args.no_devirt => ui::done(&ui::paint("Trace written", ui::PINK)),
        None => ui::warn("Could not devirtualize: wrote a behaviour trace instead"),
    }
    Ok(())
}

/// The output with the watermark on top.
fn write_output(from: &Path, to: &Path) -> Result<()> {
    let text = fs::read(from)?;
    let start = text
        .iter()
        .position(|&byte| byte != b'\n' && byte != b'\r')
        .unwrap_or(text.len());
    let mut output = Vec::with_capacity(ui::WATERMARK.len() + 2 + text.len());
    output.extend_from_slice(ui::WATERMARK.as_bytes());
    output.extend_from_slice(b"\n\n");
    output.extend_from_slice(&text[start..]);
    if let Some(parent) = to.parent().filter(|parent| !parent.as_os_str().is_empty()) {
        fs::create_dir_all(parent)?;
    }
    fs::write(to, output).with_context(|| format!("could not write {}", to.display()))
}

fn project_root() -> Result<PathBuf> {
    if let Some(root) = env::var_os("DEOB_ROOT") {
        return Ok(PathBuf::from(root));
    }
    let exe = env::current_exe()?;
    let current = env::current_dir()?;
    exe.ancestors()
        .chain(current.ancestors())
        .find(|path| path.join("src/runtime/envlog.luau").is_file())
        .map(Path::to_path_buf)
        .context("could not locate the Luraph project; set DEOB_ROOT to its directory")
}

fn main_impl() -> Result<u8> {
    let mut args = Args::parse(env::args_os().skip(1))?;
    ui::set_json(args.json);
    ui::set_verbose(
        args.verbose || env::var_os("DEOB_VERBOSE").is_some_and(|value| !value.is_empty()),
    );
    if args.help || args.inputs.is_empty() {
        if args.help {
            println!("{USAGE}");
            return Ok(0);
        }
        eprintln!("{USAGE}");
        return Ok(2);
    }
    let inputs = inputs(&args.inputs)?;
    if inputs.is_empty() {
        bail!("no valid .lua / .luau input files found");
    }
    if args.detect {
        for input in inputs {
            let source = fs::read(&input)?;
            let (plugin, confidence) = args.plugin_for(&source);
            println!(
                "{}\t{}\t{confidence:.2}\t{}",
                input.file_name().unwrap_or_default().to_string_lossy(),
                plugin.name(),
                plugin.label()
            );
        }
        return Ok(0);
    }
    if inputs.len() > 1 && args.output.take().is_some() {
        ui::warn(
            "--output is ignored for multiple inputs (each file goes into its own output/ folder)",
        );
    }
    let root = project_root()?;
    let mut harness = None;
    let mut succeeded = 0;
    let several = inputs.len() > 1;
    for input in &inputs {
        progress!("\n[*] processing {}", input.display());
        let name = input.file_name().unwrap_or_default().to_string_lossy();
        if several && !ui::verbose() {
            eprintln!("{}", ui::paint(&name, ui::GRAY));
        }
        match process_file(input, &args, &root, &mut harness) {
            Ok(()) => succeeded += 1,
            Err(error) => {
                ui::event(serde_json::json!({"event": "error", "message": format!("{error:#}")}));
                ui::error(&format!("Failed on {name}: {error:#}"));
            }
        }
    }
    progress!(
        "\n[*] done: {succeeded} succeeded, {} failed out of {}",
        inputs.len() - succeeded,
        inputs.len()
    );
    Ok(u8::from(succeeded == 0))
}

fn main() -> ExitCode {
    // The Luau parser can return deeply nested ASTs on heavily flattened inputs.
    let worker = std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(main_impl);
    match worker.and_then(|worker| {
        worker
            .join()
            .map_err(|_| std::io::Error::other("CLI thread panicked"))
    }) {
        Ok(Ok(code)) => ExitCode::from(code),
        Ok(Err(error)) => {
            ui::event(serde_json::json!({"event": "error", "message": format!("{error:#}")}));
            ui::error(&format!("Fatal error: {error:#}"));
            ExitCode::FAILURE
        }
        Err(error) => {
            ui::error(&format!("Fatal error: {error}"));
            ExitCode::FAILURE
        }
    }
}
