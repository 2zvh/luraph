use regex::bytes::Regex;
use std::borrow::Cow;
use std::sync::LazyLock;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Plugin {
    V14,
    V15,
    Luarmor,
    Generic,
}

impl Plugin {
    pub fn from_argument(name: &str) -> Option<Self> {
        match name {
            "luraph_v14" => Some(Self::V14),
            "luraph_v15" => Some(Self::V15),
            "luarmor_client" => Some(Self::Luarmor),
            _ => None,
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Self::V14 => "luraph_v14",
            Self::V15 => "luraph_v15",
            Self::Luarmor => "luarmor_client",
            Self::Generic => "generic",
        }
    }

    pub fn label(self) -> &'static str {
        match self {
            Self::V14 => "Luraph v14.x",
            Self::V15 => "Luraph v15",
            Self::Luarmor => "Luarmor whitelist client (loader; payload not devirtualizable)",
            Self::Generic => "unknown obfuscator (behaviour trace only)",
        }
    }
}

static HEADER: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"This file was protected using Luraph Obfuscator v([0-9]+)").unwrap()
});
static FUSED_HEADER: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"--[ \t]*This file was protected using Luraph Obfuscator v[0-9.]+[ \t]*\[https?://lura\.ph/?\]").unwrap()
});
static VM_SHAPE: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"(?-u:\[[0-9]+\]=(bit32|buffer|string|table|math)\.\w+)").unwrap()
});
static LUARMOR: LazyLock<regex::bytes::RegexSet> = LazyLock::new(|| {
    regex::bytes::RegexSet::new([
        r"(?i:luarmor\.net|Luarmor)",
        r"\bluraph_runtime1\s*\(",
        r#"GetTutorialState\(\s*"nil\s+nil\s+"#,
        r"getfenv\(\)\s*\[\s*tbl\w+\s*\]\s*=",
        r#"writefile\(\s*"luarmor-error-log\.txt""#,
        r"[a-z]{1,3}[0-9]-roblox-auth\.luarmor\.net",
        r"ce_like_loadstring_fn",
        r#"Kick\(\s*"\[Luarmor\]"#,
    ])
    .unwrap()
});

fn head(source: &[u8], limit: usize) -> &[u8] {
    &source[..source.len().min(limit)]
}

fn contains(source: &[u8], needle: &[u8]) -> bool {
    source.windows(needle.len()).any(|part| part == needle)
}

pub fn detect(source: &[u8]) -> (Plugin, f64) {
    let header = HEADER.captures(head(source, 500));
    let major = header
        .as_ref()
        .and_then(|m| std::str::from_utf8(&m[1]).ok())
        .and_then(|m| m.parse::<u64>().ok());

    if header.as_ref().is_some_and(|m| &m[1] == b"14") {
        return (Plugin::V14, 1.0);
    }
    let v14 = if contains(head(source, 2000), b"LPH}")
        && contains(
            &source[source.len().saturating_sub(800)..],
            b"Luraph decompression error",
        ) {
        0.85
    } else {
        0.0
    };
    if major.is_some_and(|n| n >= 15) {
        return (Plugin::V15, 1.0);
    }

    let v15 = if major == Some(14) {
        0.95
    } else if header.is_none()
        && let Some(position) = head(source, 65536)
            .windows(b"return setmetatable({".len())
            .position(|part| part == b"return setmetatable({")
        && (VM_SHAPE.is_match(head(&source[position..], 2000))
            || contains(head(&source[position..], 200000), b"LPH"))
    {
        0.8
    } else {
        0.0
    };

    let luarmor = match LUARMOR.matches(source).iter().count() {
        4.. => 1.0,
        3 => 0.9,
        2 => 0.7,
        _ => 0.0,
    };
    if luarmor > v14 && luarmor > v15 {
        (Plugin::Luarmor, luarmor)
    } else if v14 >= v15 && v14 > 0.0 {
        (Plugin::V14, v14)
    } else if v15 > 0.0 {
        (Plugin::V15, v15)
    } else {
        (Plugin::Generic, 0.0)
    }
}

pub fn restore_header(source: &[u8]) -> Cow<'_, [u8]> {
    let Some(matched) = FUSED_HEADER.find(source) else {
        return Cow::Borrowed(source);
    };
    let end = matched.end();
    if matches!(source.get(end), Some(b'\r' | b'\n') | None) {
        return Cow::Borrowed(source);
    }
    let rest = &source[end..];
    let body = rest
        .iter()
        .position(|c| !matches!(c, b' ' | b'\t'))
        .unwrap_or(rest.len());
    let mut fixed = Vec::with_capacity(source.len() + 1);
    fixed.extend_from_slice(&source[..end]);
    fixed.push(b'\n');
    fixed.extend_from_slice(&rest[body..]);
    Cow::Owned(fixed)
}
