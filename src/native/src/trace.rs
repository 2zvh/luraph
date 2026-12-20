use regex::Regex;
use std::collections::HashSet;
use std::sync::LazyLock;

static STMT_COUNT: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"-- ([0-9]+) statements recorded\b").unwrap());
static SUMMARY: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"^\s*--\s*[0-9]+\s+statements recorded\b").unwrap());
static DETAIL: LazyLock<Regex> = LazyLock::new(|| Regex::new(r"^\s*--\s{2,}\S").unwrap());
static PROBES: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"\b(?:Path2D\w*:GetTangentOnCurveArcLength\b|ScreenGui\w*:Destroy\(\))").unwrap()
});
static MARKERS: LazyLock<Regex> = LazyLock::new(|| Regex::new(r"--@\S*\n?").unwrap());
static PROTOCOL: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"\x00[0-9a-f]{8,32}[^\n]*\n?").unwrap());
static STRINGS: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"\x00[0-9a-f]{8,32}ENVLOG-STRINGS\n").unwrap());
static CHUNK: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"\x00[0-9a-f]{8,32}CHUNK \S+\n[0-9a-f]*\n").unwrap());
static WORD: LazyLock<Regex> = LazyLock::new(|| Regex::new(r"\w+").unwrap());
static DECLARATION: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"\blocal\s+([\w ,]+)|\bfor\s+([\w ,]+)\bin\b|\bfunction\s*\w*\s*\(([\w ,.]*)\)")
        .unwrap()
});
static HARNESS_PATH: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"([ \t])(?:[A-Za-z]:)?[^:\s][^:\n]*?\.luau:").unwrap());
static HARNESS_LINE: LazyLock<Regex> = LazyLock::new(|| Regex::new(r"harness:[0-9]+: ").unwrap());
static QUOTED: LazyLock<Regex> = LazyLock::new(|| Regex::new(r#""(?:[^"\\\n]|\\.)*""#).unwrap());
static NUMBER: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"-?[0-9]+(?:\.[0-9]+)?(?:e[-+]?[0-9]+)?").unwrap());

pub fn count(body: &str) -> usize {
    STMT_COUNT
        .captures(body)
        .and_then(|match_| match_[1].parse().ok())
        .unwrap_or(0)
}

pub fn status(body: &str) {
    if let Some(status) = body
        .lines()
        .find_map(|line| line.strip_prefix("-- run status:"))
    {
        progress!("[*] run status:{status}");
    }
}

pub fn contract(body: &str) -> String {
    let body = STRINGS
        .find(body)
        .map_or(body, |mark| &body[..mark.start()]);
    let body = CHUNK.replace_all(body, "");
    let body = PROTOCOL.replace_all(&body, "");
    let body = HARNESS_PATH.replace_all(&body, |m: &regex::Captures| format!("{}harness:", &m[1]));
    let body = HARNESS_LINE.replace_all(&body, "");
    let body = QUOTED.replace_all(&body, "\"\"");
    NUMBER.replace_all(&body, "0").into_owned()
}

pub fn same_contract(a: &str, b: &str) -> bool {
    if a == b {
        return true;
    }
    fn mask(text: &str, words: &HashSet<&str>) -> String {
        WORD.replace_all(text, |captures: &regex::Captures| {
            let word = &captures[0];
            if words.contains(word) {
                "_".to_owned()
            } else {
                word.to_owned()
            }
        })
        .into_owned()
    }
    let wa: HashSet<_> = WORD.find_iter(a).map(|word| word.as_str()).collect();
    let wb: HashSet<_> = WORD.find_iter(b).map(|word| word.as_str()).collect();
    let only = wa.symmetric_difference(&wb).copied().collect();
    if mask(a, &only) == mask(b, &only) {
        return true;
    }

    let names = [a, b]
        .into_iter()
        .flat_map(|body| DECLARATION.captures_iter(body))
        .filter_map(|captures| (1..=3).find_map(|group| captures.get(group)))
        .flat_map(|names| WORD.find_iter(names.as_str()).map(|name| name.as_str()))
        .collect();
    let a = mask(a, &names);
    let b = mask(b, &names);
    let sorted = |text: &str| {
        let mut lines: Vec<_> = text.lines().map(str::to_owned).collect();
        lines.sort_unstable();
        lines
    };
    sorted(&a) == sorted(&b)
}

fn bootstrap_error(body: &str) -> bool {
    let mut lines = body.lines().map(str::trim_start);
    let Some(status) = lines.find(|line| {
        line.strip_prefix("--").is_some_and(|line| {
            line.trim_start()
                .to_ascii_lowercase()
                .starts_with("run status:")
        })
    }) else {
        return false;
    };
    let mut status = status.to_owned();
    for line in lines.take_while(|line| line.starts_with("--") && !SUMMARY.is_match(line)) {
        status.push('\n');
        status.push_str(line);
    }
    let status = status.to_ascii_lowercase();
    status.contains("script error")
        && status
            .split_once("environment compatibility check failed")
            .is_some_and(|(_, suffix)| suffix.trim_start().starts_with("(pc-r01)"))
}

fn strip_annotations(body: &str) -> String {
    let mut block = false;
    let mut kept = Vec::new();
    for line in body.split('\n') {
        let trim = line.trim();
        if [
            "-- URLs requested:",
            "-- remotes fired/invoked:",
            "-- non-standard globals touched:",
            "-- anti-tamper trap",
        ]
        .iter()
        .any(|prefix| trim.starts_with(prefix))
        {
            block = true;
            continue;
        }
        if block {
            if trim == "--" || trim.starts_with("--   ") {
                continue;
            }
            block = false;
        }
        if [
            "-- isfolder(",
            "-- isfile(",
            "-- identifyexecutor(",
            "-- condition:",
            "-- loadstring() of",
        ]
        .iter()
        .any(|prefix| trim.starts_with(prefix))
        {
            continue;
        }
        kept.push(line);
    }
    kept.join("\n").trim_start_matches('\n').to_owned()
}

pub fn tidy(body: &str, preamble: bool, diagnose: bool) -> String {
    let compatibility_error = diagnose && bootstrap_error(body);
    let body = MARKERS.replace_all(body, "");
    if compatibility_error {
        return body.into_owned();
    }
    let body = strip_annotations(&body);
    if !preamble {
        return body;
    }

    let lines: Vec<_> = body.split('\n').collect();
    let mut prefix = 0;
    if lines
        .first()
        .is_some_and(|line| line.trim_start().starts_with("-- run status:"))
    {
        prefix = 1;
        while lines.get(prefix).is_some_and(|line| DETAIL.is_match(line)) {
            prefix += 1;
        }
    }
    if lines.get(prefix).is_some_and(|line| SUMMARY.is_match(line)) {
        prefix += 1;
    }
    let cut = lines
        .iter()
        .enumerate()
        .skip(prefix)
        .take(120)
        .filter_map(|(index, line)| PROBES.is_match(line).then_some(index + 1))
        .next_back();
    if let Some(cut) = cut {
        return lines[..prefix]
            .iter()
            .chain(&lines[cut..])
            .copied()
            .collect::<Vec<_>>()
            .join("\n")
            .trim_start_matches('\n')
            .to_owned();
    }
    body
}
