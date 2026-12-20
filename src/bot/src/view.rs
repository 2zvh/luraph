//! The messages the bot shows, as Discord components (V2).

use std::time::Instant;

use serde_json::{Value, json};

use crate::config::Config;

/// Marks a message as made of components.
const COMPONENTS: u64 = 1 << 15;
const GREEN: u32 = 0x57F287;
const YELLOW: u32 = 0xFEE75C;
const RED: u32 = 0xED4245;
const PREVIEW_LINES: usize = 5;

#[derive(Clone, Copy, PartialEq, PartialOrd)]
pub enum Phase {
    Queued,
    Capture,
    Lift,
    Write,
}

#[derive(Clone)]
pub struct Progress {
    pub phase: Phase,
    pub round: Option<i64>,
    pub label: Option<String>,
    pub size: u64,
    pub started: Instant,
}

/// What a finished run gave.
pub struct Finished<'a> {
    pub label: Option<&'a str>,
    pub text: &'a str,
    pub functions: Option<u64>,
    pub unlifted: u64,
    pub trace: bool,
    pub seconds: f64,
    pub file: &'a str,
}

fn text(content: impl Into<String>) -> Value {
    json!({"type": 10, "content": content.into()})
}

fn line() -> Value {
    json!({"type": 14, "divider": true, "spacing": 1})
}

fn card(accent: Option<u32>, parts: Vec<Value>) -> Value {
    let mut container = json!({"type": 17, "components": parts});
    if let Some(accent) = accent {
        container["accent_color"] = json!(accent);
    }
    json!({
        "flags": COMPONENTS,
        "components": [container],
        "allowed_mentions": {"parse": [], "replied_user": false},
    })
}

fn sponsor(config: &Config) -> String {
    if config.sponsor.trim().is_empty() {
        String::new()
    } else {
        format!("\n-# {}", config.sponsor.trim())
    }
}

pub fn size(bytes: u64) -> String {
    let kb = bytes as f64 / 1024.0;
    if kb < 1024.0 {
        format!("{kb:.1} KB")
    } else {
        format!("{:.2} MB", kb / 1024.0)
    }
}

fn plural(count: u64, word: &str) -> String {
    format!("{count} {word}{}", if count == 1 { "" } else { "s" })
}

/// The obfuscator's name from the deobfuscator's version field.
pub fn label(version: &str) -> Option<String> {
    match version {
        "v15.1" => Some("Luraph v15.1".to_owned()),
        "v14" => Some("Luraph v14".to_owned()),
        "Luarmor" => Some("Luarmor".to_owned()),
        _ => None,
    }
}

pub fn running(config: &Config, progress: &Progress) -> Value {
    let loading = &config.emoji.loading;
    let doing = match (&progress.phase, &progress.label) {
        (Phase::Queued, _) => "Waiting for a free worker.".to_owned(),
        (_, Some(label)) => format!("Working on your {label} sample."),
        _ => "Working on your sample.".to_owned(),
    };
    let head = format!("### {loading} Running Luraph Deobfuscator\n{doing}");
    let mut steps = String::new();
    for (phase, name) in [
        (Phase::Capture, "Decrypting the Luraph payload"),
        (Phase::Lift, "Lifting VM functions"),
        (Phase::Write, "Preparing download"),
    ] {
        if progress.phase > phase {
            steps += &format!("✓ {name}\n");
        } else if progress.phase == phase {
            steps += &format!("{loading} **{name}**");
            if let (Phase::Lift, Some(round)) = (phase, progress.round) {
                steps += &format!(" · round {round}");
            }
            steps.push('\n');
        } else {
            steps += &format!("▫ {name}\n");
        }
    }
    steps += &format!(
        "-# {} input • {:.1}s elapsed",
        size(progress.size),
        progress.started.elapsed().as_secs_f64()
    );
    steps += &sponsor(config);
    card(None, vec![text(head), line(), text(steps)])
}

pub fn finished(config: &Config, run: &Finished<'_>) -> Value {
    let label = run.label.unwrap_or("Script");
    let (accent, head) = if run.trace {
        (
            YELLOW,
            format!(
                "### {} Could not devirtualize\n{label}: the VM could not be lifted, so this is a trace of what the script does when it runs.",
                config.emoji.warning
            ),
        )
    } else {
        let mut notes = Vec::new();
        if let Some(functions) = run.functions {
            notes.push(format!("{} recovered", plural(functions, "function")));
        }
        if run.unlifted > 0 {
            notes.push(plural(run.unlifted, "unlifted block"));
        }
        let notes = if notes.is_empty() {
            String::new()
        } else {
            format!(" ({})", notes.join(", "))
        };
        let how = if run.unlifted > 0 {
            "Partially Deobfuscated"
        } else {
            "Deobfuscated"
        };
        (
            GREEN,
            format!(
                "### {} Deobfuscation complete\n{label} {how}{notes}!",
                config.emoji.done
            ),
        )
    };
    let (lines, more) = preview(run.text, PREVIEW_LINES);
    let mut code = format!("**Preview (first {PREVIEW_LINES} lines):**\n```lua\n");
    for line in &lines {
        code += line;
        code.push('\n');
    }
    if more > 0 {
        code += &format!("... and {more} more!\n");
    }
    code += "```";
    let footer = format!(
        "-# This file was generated in {:.4}s by {}{}",
        run.seconds,
        config.brand,
        sponsor(config)
    );
    card(
        Some(accent),
        vec![
            text(head),
            line(),
            text(code),
            line(),
            text(footer),
            json!({"type": 13, "file": {"url": format!("attachment://{}", run.file)}}),
        ],
    )
}

pub fn failed(config: &Config, reason: &str, seconds: Option<f64>) -> Value {
    let reason: String = reason.chars().take(900).collect();
    let reason = reason.replace("```", "`\u{200b}``");
    let mut parts = vec![text(format!(
        "### {} Deobfuscation failed\n```\n{reason}\n```",
        config.emoji.error
    ))];
    let mut footer = match seconds {
        Some(seconds) => format!("-# Stopped after {seconds:.1}s"),
        None => String::new(),
    };
    footer += &sponsor(config);
    let footer = footer.trim_start_matches('\n');
    if !footer.is_empty() {
        parts.push(line());
        parts.push(text(footer));
    }
    card(Some(RED), parts)
}

/// Something the bot will not run, with how to fix it.
pub fn refused(config: &Config, reason: &str) -> Value {
    card(
        Some(RED),
        vec![text(format!(
            "### {} Can't deobfuscate that\n{reason}",
            config.emoji.error
        ))],
    )
}

/// The first lines of the script, past the watermark, the comments on top
/// and the stubs of Luraph's runtime, and how many lines come after them.
pub fn preview(text: &str, count: usize) -> (Vec<String>, usize) {
    let lines: Vec<&str> = text.lines().collect();
    let mut start = 0;
    while start < lines.len() {
        let line = lines[start].trim_end();
        if line.trim().is_empty() || line.trim_start().starts_with("--") {
            start += 1;
        } else if line.starts_with("local function luraph_runtime") {
            match lines[start..]
                .iter()
                .position(|line| line.trim_end() == "end")
            {
                Some(end) => start += end + 1,
                None => break,
            }
        } else {
            break;
        }
    }
    if start == lines.len() {
        start = 0;
    }
    let shown: Vec<String> = lines[start..]
        .iter()
        .take(count)
        .map(|line| clip(line))
        .collect();
    let more = lines.len() - start - shown.len();
    (shown, more)
}

fn clip(line: &str) -> String {
    const WIDTH: usize = 90;
    let line = line.replace('\t', "    ").replace("```", "`\u{200b}``");
    if line.chars().count() > WIDTH {
        let mut cut: String = line.chars().take(WIDTH - 1).collect();
        cut.push('…');
        cut
    } else {
        line
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_preview_starts_at_the_code() {
        let text = "-- Deobfuscated by 2zvh | discord.gg/syncrypt\n\n-- note\nlocal function luraph_runtime1(...)\n\terror(\"x\")\nend\n\nlocal a = 1\n\nprint(a)\nb()\nc()\nd()\ne()\n";
        let (lines, more) = preview(text, 5);
        assert_eq!(lines, ["local a = 1", "", "print(a)", "b()", "c()"]);
        assert_eq!(more, 2);
    }

    #[test]
    fn a_long_line_is_cut() {
        let (lines, more) = preview(&format!("x = \"{}\"\n\ty()", "a".repeat(200)), 5);
        assert_eq!(lines[0].chars().count(), 90);
        assert!(lines[0].ends_with('…'));
        assert_eq!(lines[1], "    y()");
        assert_eq!(more, 0);
    }

    #[test]
    fn sizes() {
        assert_eq!(size(418_517), "408.7 KB");
        assert_eq!(size(2_414_425), "2.30 MB");
    }
}
