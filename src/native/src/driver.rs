use crate::Job;
use crate::capture::{self, Chunks, Harness, Trace, TraceInput, appended};
use crate::detect::Plugin;
use crate::{instrument, lift, trace, walk};
use anyhow::{Context, Result};
use serde_json::{Map, Value, json};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Duration;

fn short_config(job: &Job<'_>) -> Map<String, Value> {
    let args = job.args;
    let mut cfg = Map::from_iter([
        ("time_budget".to_owned(), args.budget.into()),
        ("executor".to_owned(), args.executor.clone().into()),
        ("dump_strings".to_owned(), args.strings.into()),
    ]);
    if let Some(input) = args.input_text.as_ref().filter(|text| !text.is_empty()) {
        cfg.insert("input_text".to_owned(), input.clone().into());
    }
    if args.no_fold {
        cfg.insert("fold".to_owned(), false.into());
    }
    cfg
}

fn user_config(cfg: &mut Map<String, Value>, job: &Job<'_>) {
    if let Some(overrides) = &job.args.config {
        cfg.extend(overrides.iter().map(|(k, v)| (k.clone(), v.clone())));
    }
}

fn trace_input<'a>(
    job: &Job<'_>,
    source: &'a [u8],
    config: &'a Map<String, Value>,
    path2d: &'a Value,
    chunks: &'a Chunks,
    path: &'a Path,
) -> TraceInput<'a> {
    TraceInput {
        source,
        config,
        path2d,
        chunks,
        path,
        timeout: Duration::from_secs(job.args.timeout),
        keep: job.args.keep_harness,
    }
}

fn strings(job: &Job<'_>, capture: &mut Trace) -> Result<()> {
    if let Some(strings) = capture.take_strings().filter(|text| !text.is_empty()) {
        fs::write(job.path(".strings.txt"), strings)?;
    }
    Ok(())
}

fn save_trace(job: &Job<'_>, capture: &Trace, skip: &[u64]) -> Result<PathBuf> {
    let targeted = job.plugin != Plugin::Generic;
    let mut output = String::new();
    if targeted && !job.args.no_devirt {
        output.push_str("-- Devirtualization unavailable. Runtime trace follows.\n");
    }
    if !skip.is_empty() {
        let disabled = skip
            .iter()
            .map(|pid| format!("#{pid}"))
            .collect::<Vec<_>>()
            .join(", ");
        output.push_str(&format!(
            "-- anti-tamper trap functions disabled: {disabled}\n"
        ));
    }
    output.push_str(&trace::tidy(
        &capture.body,
        targeted && !job.args.keep_preamble,
        targeted,
    ));
    fs::write(&job.trace, output)?;
    Ok(job.trace.clone())
}

pub fn run(
    job: &Job<'_>,
    root: &Path,
    harness: &Harness,
    source_path: &Path,
    source: &[u8],
) -> Result<(PathBuf, Option<lift::Stats>)> {
    let args = job.args;
    let (path2d_cache, path2d) = capture::cache(job.input)?;
    let hpath = appended(&job.trace, ".harness.luau");
    if job.plugin == Plugin::Generic {
        let mut cfg = short_config(job);
        user_config(&mut cfg, job);
        progress!("[*] tracing {}...", job.input.display());
        crate::ui::stage("capture", None);
        let mut capture =
            harness.run(trace_input(job, source, &cfg, &path2d, &Vec::new(), &hpath))?;
        capture.remove_p2d();
        capture.remove_p2d_miss(&path2d_cache);
        capture.take_chunks();
        strings(job, &mut capture)?;
        trace::status(&capture.body);
        return Ok((save_trace(job, &capture, &[])?, None));
    }

    let full_capture = env::var("DEOB_FULL_CAPTURE").as_deref() == Ok("1")
        || (args.debug && env::var("DEOB_FULL_CAPTURE").as_deref() != Ok("0"));
    let devirt = !args.no_devirt;
    let ast = if args.no_hooks {
        None
    } else {
        Some(capture::executable(root, "luau-ast")?)
    };
    let (patched, mut programs) = if let Some(ast) = &ast {
        let hooked = instrument::hooks(ast, source_path, source, job.plugin, None)
            .context("AST parse failed")?;
        (hooked.source, hooked.programs)
    } else {
        (source.to_vec(), Vec::new())
    };
    let patched = instrument::spin(patched, job.plugin);
    let prelude = args
        .prelude
        .as_ref()
        .map(fs::read)
        .transpose()?
        .map(|bytes| capture::latin1(&bytes));
    let mut base_cfg = short_config(job);
    base_cfg.insert(
        "dump_strings".to_owned(),
        (args.strings || full_capture).into(),
    );
    base_cfg.extend(Map::from_iter([
        ("devirt".to_owned(), devirt.into()),
        ("full_capture".to_owned(), full_capture.into()),
        ("call_log".to_owned(), full_capture.into()),
        ("call_log_full".to_owned(), full_capture.into()),
        ("spin".to_owned(), 24.into()),
    ]));
    if let Some(prelude) = prelude {
        base_cfg.insert("prelude".to_owned(), prelude.into());
    }

    let mut skip = Vec::new();
    let mut chunks: Chunks = Vec::new();
    let mut chunk_paths = Vec::new();
    let mut trapped = None::<Trace>;
    let mut final_capture = None;
    let mut cfg = Map::new();
    for attempt in 1..=args.max_runs {
        cfg = base_cfg.clone();
        cfg.insert("skip_protos".to_owned(), json!(&skip));
        cfg.insert(
            "defer_protos_for_chunks".to_owned(),
            (attempt < args.max_runs).into(),
        );
        user_config(&mut cfg, job);
        progress!("[*] tracing {} (run {attempt})...", job.input.display());
        crate::ui::stage("capture", Some(i64::from(attempt)));
        let mut capture =
            harness.run(trace_input(job, &patched, &cfg, &path2d, &chunks, &hpath))?;
        capture.remove_p2d();
        let mut added = 0;
        for (key, source) in capture.take_chunks() {
            if chunks.iter().any(|(seen, _)| seen == &key) {
                continue;
            }
            let file = job.path(&format!(".chunk_{key}.luau"));
            fs::write(&file, &source)?;
            let hooked = if let Some(ast) = &ast {
                match instrument::hooks(ast, &file, &source, job.plugin, Some(&key)) {
                    Ok(hooked) => {
                        programs.extend(hooked.programs);
                        hooked.source
                    }
                    Err(error) => {
                        progress!("[!] could not instrument chunk ({error:#})");
                        source
                    }
                }
            } else {
                source
            };
            chunk_paths.push(file);
            chunks.push((key, instrument::spin(hooked, job.plugin)));
            added += 1;
        }
        if added > 0 {
            progress!(
                "[*] script loadstring'd {added} new VM chunk(s); instrumenting and re-running"
            );
            final_capture = Some(capture);
            continue;
        }

        if let Some(before) = &trapped
            && trace::count(&capture.body) < trace::count(&before.body)
        {
            if let Some(pid) = skip.pop() {
                progress!(
                    "[*] disabling function #{pid} made script stop earlier: keeping run {}",
                    attempt - 1
                );
                if !args
                    .config
                    .as_ref()
                    .is_some_and(|overrides| overrides.contains_key("skip_protos"))
                {
                    cfg.insert("skip_protos".to_owned(), json!(&skip));
                }
            }
            final_capture = trapped.take();
            break;
        }

        let Some(pid) = capture.trigger() else {
            final_capture = Some(capture);
            break;
        };
        if skip.contains(&pid) {
            progress!("[!] anti-tamper trigger {pid} fired again; giving up on reruns");
            final_capture = Some(capture);
            break;
        }
        progress!(
            "[*] anti-tamper trap reached through function #{pid}; disabling it and re-running"
        );
        if attempt < args.max_runs {
            skip.push(pid);
            trapped = Some(capture);
        } else {
            final_capture = Some(capture);
        }
    }

    let mut result = final_capture
        .or(trapped)
        .context("no capture run completed")?;
    result.remove_p2d_miss(&path2d_cache);
    result.take_line("TRIGGER");
    let protos = result.take_line("PROTOS");
    let force = result.take_line("FORCE");
    let unscrambled = result.take_line("UNSCRAMBLED");
    if devirt {
        if let Some(force) = force.filter(|text| !text.is_empty()) {
            progress!("[*] constants decoded on request: {force}");
        }
        if let Some(unscrambled) = unscrambled.filter(|text| !text.is_empty()) {
            progress!("[*] {unscrambled} function(s) scrambled by LPH_CRASH(): dumped as created");
        }
    }
    strings(job, &mut result)?;
    trace::status(&result.body);

    let dpath = job.path(".devirt.luau");
    let mut functions = None;
    if let Some(protos) = protos.filter(|text| !text.is_empty() && (devirt || args.debug)) {
        if protos.starts_with("error:") {
            progress!("[!] proto capture failed: {protos}");
        } else {
            let ppath = job.path(".protos.json");
            fs::write(&ppath, &protos)?;
            if devirt {
                let selection_override = [
                    "DEVIRT_ROOT_SEQ",
                    "DEVIRT_AUTO",
                    "DEVIRT_ALL_VMS",
                    "DEVIRT_ALL_FROM",
                    "DEVIRT_EXTRA_SEQS",
                ]
                .iter()
                .any(|name| env::var_os(name).is_some_and(|value| !value.is_empty()));
                if skip.is_empty()
                    && !selection_override
                    && let Some(output) = walk::lift(&programs, &protos)
                {
                    fs::write(&dpath, output)?;
                    progress!(
                        "[*] native Walk: 1 functions, 0 unlifted blocks, 0 unstructured jumps"
                    );
                    let stats = lift::Stats {
                        functions: 1,
                        ..lift::Stats::default()
                    };
                    return Ok((dpath, Some(stats)));
                }
                let run_text = trace::contract(&result.body);
                let config = lift::Input {
                    source_path,
                    trace_path: job.trace.clone(),
                    debug: args.debug,
                    obfuscator: job.plugin.label(),
                    patched: &patched,
                    cfg: &cfg,
                    chunks: &chunks,
                    path2d: &path2d,
                    run_text: &run_text,
                    ppath,
                    dpath: dpath.clone(),
                    chunk_paths: &chunk_paths,
                    args: lift::Arguments {
                        timeout: args.timeout,
                        devirt_rounds: args.devirt_rounds,
                    },
                };
                match lift::run(root, harness, &config) {
                    Ok(stats) => functions = Some(stats),
                    Err(error) => {
                        progress!("[!] devirtualization failed: {error:#}");
                        return Ok((save_trace(job, &result, &skip)?, None));
                    }
                }
            }
        }
    }
    if devirt && dpath.is_file() {
        let code = fs::read_to_string(&dpath)?;
        let nil_calls = code.matches("(nil)(").count();
        if nil_calls < 50 || nil_calls.saturating_mul(100) < code.split('\n').count() {
            let lift_markers = code.matches("error(\"devirt:").count();
            let runtime_stubs = code.matches("local function luraph_runtime").count();
            if lift_markers > 0 || runtime_stubs > 0 {
                progress!(
                    "[!] partial devirtualization: {lift_markers} unresolved lift marker(s), {runtime_stubs} Luraph runtime stub(s); output is incomplete"
                );
            }
            return Ok((dpath, functions));
        }
        progress!(
            "[!] the devirtualized output is broken ({nil_calls} calls of nil); writing behaviour trace instead"
        );
        if !args.debug {
            let _ = fs::remove_file(dpath);
        }
    } else if devirt {
        progress!("[!] devirtualization produced no output; writing behaviour trace");
    }
    Ok((save_trace(job, &result, &skip)?, None))
}
