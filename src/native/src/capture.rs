use crate::process::{self, Deadline, Limits, Session};
use anyhow::{Context, Result, bail};
use regex::Regex;
use serde::Deserialize;
use serde_json::{Map, Value};
use std::env;
use std::ffi::OsString;
use std::fmt::Write as _;
use std::fs::{self, OpenOptions};
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::{LazyLock, atomic::AtomicBool};
use std::time::Duration;

pub type Chunks = Vec<(String, Vec<u8>)>;

#[derive(Deserialize)]
struct Protocol {
    chunk_hash: ChunkHash,
    nonce_hex_bytes: usize,
    heartbeat_seconds: u64,
    stall_seconds: u64,
}

#[derive(Deserialize)]
struct ChunkHash {
    multiplier: u64,
    modulus: u64,
    stride: u64,
    min_len: u64,
}

static PROTOCOL: LazyLock<Protocol> = LazyLock::new(|| {
    serde_json::from_str(include_str!("../../resources/protocol.json")).expect("bundled protocol")
});
static PROTO_LINE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"local PROTO = \{[^}]*\}").unwrap());

const SHIELD: &str = r#"local __STDLIB = {
        string = string, math = math, table = table, os = os, debug = debug,
        coroutine = coroutine, bit32 = bit32, buffer = buffer, utf8 = utf8, vector = vector,
        type = type, typeof = typeof, pairs = pairs, ipairs = ipairs, next = next,
        select = select, rawget = rawget, rawset = rawset, rawequal = rawequal,
        rawlen = rawlen, setmetatable = setmetatable, getmetatable = getmetatable,
        tostring = tostring, tonumber = tonumber, error = error, assert = assert, print = print,
        pcall = pcall, xpcall = xpcall, unpack = table.unpack, newproxy = newproxy,
}
local __SHIELD = setmetatable({}, { __index = __STDLIB })
"#;

pub fn latin1(bytes: &[u8]) -> String {
    bytes.iter().map(|&byte| char::from(byte)).collect()
}

pub fn latin1_encode(text: &str) -> Vec<u8> {
    text.encode_utf16().map(|value| value as u8).collect()
}

pub fn chunk_key(bytes: &[u8]) -> String {
    let h = &PROTOCOL.chunk_hash;
    let hash = if h.modulus.is_power_of_two() {
        let mask = h.modulus - 1;
        bytes.iter().fold(0u64, |value, &byte| {
            (value
                .wrapping_mul(h.multiplier)
                .wrapping_add(u64::from(byte)))
                & mask
        })
    } else {
        bytes.iter().fold(0u64, |value, &byte| {
            (value * h.multiplier + u64::from(byte)) % h.modulus
        })
    };
    format!("{}_{hash}", bytes.len())
}

pub fn executable(root: &Path, name: &str) -> Result<PathBuf> {
    let filename = format!("{name}{}", env::consts::EXE_SUFFIX);
    let override_name = if name == "luau-ast" {
        "LUAU_AST_BIN"
    } else {
        "LUAU_BIN"
    };
    let local = root
        .join("src")
        .join("bin")
        .join(format!("{}-{}", env::consts::OS, env::consts::ARCH))
        .join(&filename);
    let found = env::var_os(override_name)
        .map(PathBuf::from)
        .or_else(|| local.is_file().then(|| local.clone()))
        .or_else(|| {
            env::var_os("PATH")
                .into_iter()
                .flat_map(|value| env::split_paths(&value).collect::<Vec<_>>())
                .map(|dir| dir.join(&filename))
                .find(|path| path.is_file())
        });
    let path = found.with_context(|| {
        format!(
            "{filename} not found. Build Luau with tools/build_luau.py or set {override_name}; searched {}.",
            local.parent().unwrap_or(root).display()
        )
    })?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let metadata = fs::metadata(&path)?;
        let perms = metadata.permissions();
        if perms.mode() & 0o111 == 0 {
            let _ = fs::set_permissions(&path, fs::Permissions::from_mode(perms.mode() | 0o111));
        }
    }
    Ok(path)
}

fn quoted(value: &str, output: &mut Vec<u8>) {
    output.push(b'"');
    for byte in latin1_encode(value) {
        match byte {
            b'\\' => output.extend_from_slice(b"\\\\"),
            b'"' => output.extend_from_slice(b"\\\""),
            b'\n' => output.extend_from_slice(b"\\n"),
            b'\r' => output.extend_from_slice(b"\\r"),
            _ => output.push(byte),
        }
    }
    output.push(b'"');
}

fn lua_value(value: &Value, output: &mut Vec<u8>) {
    match value {
        Value::String(text) => quoted(text, output),
        Value::Array(values) => {
            output.push(b'{');
            for (index, value) in values.iter().enumerate() {
                if index > 0 {
                    output.extend_from_slice(b", ");
                }
                lua_value(value, output);
            }
            output.push(b'}');
        }
        Value::Object(values) => {
            output.push(b'{');
            for (index, (key, value)) in values.iter().enumerate() {
                if index > 0 {
                    output.extend_from_slice(b", ");
                }
                output.push(b'[');
                quoted(key, output);
                output.extend_from_slice(b"] = ");
                lua_value(value, output);
            }
            output.push(b'}');
        }
        Value::Null => output.extend_from_slice(b"nil"),
        _ => output.extend_from_slice(value.to_string().as_bytes()),
    }
}

fn long_string(bytes: &[u8], output: &mut Vec<u8>) {
    // Luau uses matching brackets with an arbitrary number of '=' bytes.
    let mut level = 0;
    loop {
        let closing = format!("]{}]", "=".repeat(level));
        if !bytes
            .windows(closing.len())
            .any(|part| part == closing.as_bytes())
        {
            break;
        }
        level += 1;
    }
    let eq = "=".repeat(level);
    output.extend_from_slice(format!("[{eq}[\n").as_bytes());
    output.extend_from_slice(bytes);
    output.extend_from_slice(format!("]{eq}]").as_bytes());
}

pub fn cache(input: &Path) -> Result<(PathBuf, Value)> {
    let path = input.with_extension("path2d");
    let mut data = Map::new();
    if path.is_file() {
        for line in fs::read_to_string(&path)?.split('\n') {
            if let Some((key, value)) = line.split_once('\t')
                && !key.is_empty()
            {
                data.insert(key.to_owned(), Value::String(value.to_owned()));
            }
        }
        progress!(
            "[*] replaying {} recorded Path2D results from {}",
            data.len(),
            path.display()
        );
    }
    Ok((path, Value::Object(data)))
}

pub struct Harness {
    pub luau: PathBuf,
    prefix: Vec<u8>,
}

impl Harness {
    pub fn load(root: &Path) -> Result<Self> {
        let folder = root.join("src").join("runtime");
        let mut prefix = SHIELD.to_owned();
        for (name, target) in [
            ("unicode_data", "local __UNICODE"),
            ("roblox_api", "local __ROBLOX"),
            ("datatypes", "__ROBLOX.datatypes"),
            ("zstd", "__ROBLOX.zstd"),
        ] {
            let path = folder.join(format!("{name}.luau"));
            if name == "zstd" && !path.exists() {
                continue;
            }
            let text = fs::read_to_string(&path).with_context(|| path.display().to_string())?;
            writeln!(
                prefix,
                "{target} = (function()\n{}\nend)()",
                text.replacen("--!nocheck", "", 1)
            )?;
        }
        prefix.push_str(
            "local __RAW = { getfenv = getfenv, setfenv = setfenv, loadstring = loadstring, collectgarbage = collectgarbage }\n\
             local __RUN = function(__MARK, __SOURCE, __CONFIG, __P2D, __CHUNKS, __UNICODE, __ROBLOX, __RAW)\n",
        );
        let runtime_path = folder.join("envlog.luau");
        let runtime = fs::read_to_string(&runtime_path)
            .with_context(|| runtime_path.display().to_string())?
            .replacen("--!nocheck", "", 1);
        if !PROTO_LINE.is_match(&runtime) {
            bail!("runtime/envlog.luau is missing its PROTO table");
        }
        let h = &PROTOCOL.chunk_hash;
        let proto = format!(
            "local PROTO = {{ hash_mult = {}, hash_mod = {}, hash_stride = {}, chunk_min = {} }}",
            h.multiplier, h.modulus, h.stride, h.min_len,
        );
        prefix.push_str(&PROTO_LINE.replace(&runtime, proto.as_str()));
        prefix.push_str("\nend\nsetfenv(__RUN, __SHIELD)\n");
        Ok(Self {
            luau: executable(root, "luau")?,
            prefix: latin1_encode(&prefix),
        })
    }

    fn write(&self, job: &TraceInput<'_>, heartbeat: bool) -> Result<String> {
        let mut nonce = vec![0; PROTOCOL.nonce_hex_bytes];
        getrandom::fill(&mut nonce)
            .map_err(|err| anyhow::anyhow!("could not create trace nonce: {err}"))?;
        let nonce = nonce
            .into_iter()
            .map(|byte| format!("{byte:02x}"))
            .collect::<String>();
        let mut harness = Vec::with_capacity(
            self.prefix.len()
                + job.source.len()
                + job.chunks.iter().map(|(_, c)| c.len()).sum::<usize>()
                + 512,
        );
        let mut cfg = Map::new();
        if heartbeat {
            cfg.insert("heartbeat".to_owned(), PROTOCOL.heartbeat_seconds.into());
        }
        cfg.extend(job.config.clone());
        harness.extend_from_slice(&self.prefix);
        harness.extend_from_slice(b"return __RUN(");
        quoted(&nonce, &mut harness);
        harness.extend_from_slice(b", ");
        long_string(job.source, &mut harness);
        harness.extend_from_slice(b", ");
        lua_value(&Value::Object(cfg), &mut harness);
        harness.extend_from_slice(b",\n  ");
        lua_value(job.path2d, &mut harness);
        harness.extend_from_slice(b", {");
        for (key, chunk) in job.chunks {
            harness.push(b'[');
            quoted(key, &mut harness);
            harness.extend_from_slice(b"] = ");
            long_string(chunk, &mut harness);
            harness.extend_from_slice(b",\n");
        }
        harness.extend_from_slice(b"}, __UNICODE, __ROBLOX, __RAW)\n");
        fs::write(job.path, harness)?;
        Ok(format!("\0{nonce}"))
    }

    pub fn run(&self, job: TraceInput<'_>) -> Result<Trace> {
        self.run_with_cancel(job, None)
    }

    pub fn run_with_cancel(
        &self,
        job: TraceInput<'_>,
        cancel: Option<&AtomicBool>,
    ) -> Result<Trace> {
        let prefix = self.write(&job, true)?;
        let mut command = Command::new(&self.luau);
        let kib = env::var("DEOB_LUAU_MEM_KB")
            .ok()
            .and_then(|value| value.parse().ok())
            .unwrap_or(4_194_304);
        process::memory_limit(&mut command, kib);
        let run = process::collect(
            command.arg(job.path),
            Limits {
                hard: job.timeout,
                idle: Some(Duration::from_secs(PROTOCOL.stall_seconds)),
                idle_on_stderr: false,
                forward_stderr: false,
                cancel,
                output_bytes: None,
            },
        );
        if !job.keep {
            let _ = fs::remove_file(job.path);
        }
        let run = run?;
        let mut stdout = String::from_utf8_lossy(&run.stdout).replace("\r\n", "\n");
        let mut stderr = String::from_utf8_lossy(&run.stderr).into_owned();
        if let Some(reason) = &run.interrupted {
            writeln!(stderr, "\n{reason}")?;
        }

        let hb = format!("{prefix}HB\n{}\n", " ".repeat(16384));
        if stdout.contains(&hb) {
            stdout = stdout.replace(&hb, "");
        }
        if let Some(raw) = env::var_os("DEOB_RAW")
            && let Ok(mut writer) = OpenOptions::new().create(true).append(true).open(raw)
        {
            let _ = writer.write_all(&latin1_encode(&stdout));
            let _ = writer.write_all(&latin1_encode(&stderr));
        }

        let begin = format!("{prefix}ENVLOG-BEGIN\n");
        let end = format!("{prefix}ENVLOG-END");
        let Some((_, body)) = stdout
            .split_once(&begin)
            .and_then(|(_, rest)| rest.split_once(&end).map(|(body, _)| ((), body)))
        else {
            let small_tail = |s: String| {
                let start = s
                    .char_indices()
                    .rev()
                    .nth(2999)
                    .map_or(0, |(index, _)| index);
                s[start..].to_owned()
            };
            bail!("{}\n{}", small_tail(stdout), small_tail(stderr));
        };
        if body.is_empty() {
            bail!("trace failed without output");
        }
        let mut body = body.to_owned();
        let path = job.path.to_string_lossy();
        for variant in [path.to_string(), path.replace('\\', "/")] {
            if body.contains(&format!("{variant}:")) {
                let re = Regex::new(&format!(r"{}:[0-9]+: ", regex::escape(&variant)))?;
                body = re.replace_all(&body, "").into_owned();
            }
        }
        Ok(Trace { prefix, body })
    }
}

pub struct Live {
    session: Session,
    directory: tempfile::TempDir,
    prefix: String,
    modules: u64,
}

impl Live {
    pub fn start(
        harness: &Harness,
        input: TraceInput<'_>,
        deadline: &Deadline<'_>,
    ) -> Result<(Self, Trace)> {
        let directory = tempfile::Builder::new().prefix("deobf_serve_").tempdir()?;
        let path = directory.path().join("harness.luau");
        let mut config = input.config.clone();
        config.insert("serve".into(), true.into());
        let prefix = harness.write(
            &TraceInput {
                path: &path,
                config: &config,
                ..input
            },
            false,
        )?;
        let mut session = Session::start(
            Command::new(&harness.luau).current_dir(directory.path()),
            false,
        )?;
        session.send(b"__S = require(\"./harness\")\n__S(\"\", \"\", \"start\")\n")?;
        let mut live = Self {
            session,
            directory,
            prefix,
            modules: 0,
        };
        let first = live.reply(deadline, input.timeout)?;
        Ok((live, first))
    }

    fn reply(&mut self, deadline: &Deadline<'_>, timeout: Duration) -> Result<Trace> {
        let end = format!("{}ENVLOG-END", self.prefix);
        let bytes = self
            .session
            .receive(end.as_bytes(), deadline, Some(timeout), None)?;
        let text = String::from_utf8_lossy(&bytes);
        let begin = format!("{}ENVLOG-BEGIN", self.prefix);
        let (_, body) = text
            .split_once(&begin)
            .context("missing live trace marker")?;
        let body = body
            .strip_prefix("\r\n")
            .or_else(|| body.strip_prefix('\n'))
            .context("malformed live trace marker")?;
        Ok(Trace {
            prefix: self.prefix.clone(),
            body: body.replace("\r\n", "\n"),
        })
    }

    pub fn request(
        &mut self,
        requests: &str,
        patches: &str,
        mode: &str,
        deadline: &Deadline<'_>,
        timeout: Duration,
    ) -> Result<Trace> {
        if requests.len() + patches.len() < 2000
            && requests
                .bytes()
                .chain(patches.bytes())
                .all(|byte| byte.is_ascii_alphanumeric() || b"_,@.;=+/:*-".contains(&byte))
        {
            self.session
                .send(format!("__S(\"{requests}\", \"{patches}\", \"{mode}\")\n").as_bytes())?;
        } else {
            self.modules += 1;
            let name = format!("req_{}", self.modules);
            let mut module = b"return {".to_vec();
            long_string(requests.as_bytes(), &mut module);
            module.push(b',');
            long_string(patches.as_bytes(), &mut module);
            module.extend_from_slice(format!(",\"{mode}\"}}\n").as_bytes());
            fs::write(self.directory.path().join(format!("{name}.luau")), module)?;
            self.session
                .send(format!("__S(table.unpack(require(\"./{name}\")))\n").as_bytes())?;
        }
        self.reply(deadline, timeout)
    }
}

pub struct TraceInput<'a> {
    pub source: &'a [u8],
    pub config: &'a Map<String, Value>,
    pub path2d: &'a Value,
    pub chunks: &'a Chunks,
    pub path: &'a Path,
    pub timeout: Duration,
    pub keep: bool,
}

pub struct Trace {
    prefix: String,
    pub body: String,
}

impl Trace {
    pub fn take_line(&mut self, name: &str) -> Option<String> {
        let mark = format!("{}{name} ", self.prefix);
        let start = self.body.find(&mark)?;
        let expected = start + mark.len();
        let end = expected + self.body[expected..].find('\n')?;
        let result = self.body[expected..end].to_owned();
        self.body.drain(start..end + 1);
        Some(result)
    }

    pub fn trigger(&self) -> Option<u64> {
        let tail = self.body.split_once(&format!("{}TRIGGER ", self.prefix))?.1;
        let digits = tail
            .bytes()
            .take_while(|byte| byte.is_ascii_digit())
            .count();
        tail[..digits].parse().ok()
    }

    pub fn take_strings(&mut self) -> Option<String> {
        let mark = format!("{}ENVLOG-STRINGS\n", self.prefix);
        let start = self.body.find(&mark)?;
        let result = self.body[start + mark.len()..].to_owned();
        self.body.truncate(start);
        Some(result)
    }

    pub fn remove_p2d(&mut self) {
        let p2d = format!("{}P2D ", self.prefix);
        let mut count = 0;
        self.body.retain_lines(|line| {
            if line.strip_prefix(&p2d).is_some_and(|line| {
                line.split_once('\t')
                    .is_some_and(|(key, _)| !key.is_empty())
            }) {
                if line.trim_end_matches('\n').ends_with("\tmodel") {
                    count += 1;
                }
                false
            } else {
                true
            }
        });
        if count > 0 {
            progress!("[*] {count} Path2D answers computed by the offline engine model");
        }
    }

    pub fn remove_p2d_miss(&mut self, path: &Path) {
        let missed = format!("{}P2DMISS", self.prefix);
        if self.body.contains(&missed) {
            progress!(
                "[!] Path2D call outside the offline model; replay data can be read from {}",
                path.display()
            );
            self.body = self.body.replace(&format!("{missed}\n"), "");
        }
    }

    pub fn take_chunks(&mut self) -> Chunks {
        let header = format!("{}CHUNK ", self.prefix);
        let data = format!("{}CHUNKDATA ", self.prefix);
        if !self.body.contains(&header) && !self.body.contains(&data) {
            return Vec::new();
        }
        let mut found = Vec::new();
        let mut segmented: Vec<Segmented<'_>> = Vec::new();
        let mut kept = String::with_capacity(self.body.len());
        let mut lines = self.body.split_inclusive('\n').peekable();
        while let Some(raw) = lines.next() {
            let line = raw.trim_end_matches(['\r', '\n']);
            if let Some(fields) = line.strip_prefix(&header) {
                let mut fields = fields.split_whitespace();
                let key = fields.next().unwrap_or_default();
                if !safe_chunk_key(key) {
                    warn_chunk(key, "invalid chunk key");
                    continue;
                }
                match (fields.next(), fields.next(), fields.next()) {
                    (Some(bytes), Some(parts), None) => {
                        if let (Ok(bytes), Ok(parts)) =
                            (bytes.parse::<usize>(), parts.parse::<usize>())
                            && (1..=100000).contains(&parts)
                        {
                            segmented.push(Segmented {
                                key,
                                bytes,
                                parts: vec![None; parts],
                            });
                        } else {
                            warn_chunk(key, "invalid chunk header");
                        }
                        continue;
                    }
                    (None, None, None) => {
                        if let Some(next) = lines
                            .peek()
                            .and_then(|x| hex(x.trim_end_matches(['\r', '\n'])))
                        {
                            found.push((key.to_owned(), next));
                            lines.next();
                        } else {
                            warn_chunk(key, "legacy hex payload was truncated or malformed");
                        }
                        continue;
                    }
                    _ => {}
                }
            }
            if let Some(fields) = line.strip_prefix(&data) {
                let mut fields = fields.split(' ');
                let key = fields.next().unwrap_or_default();
                let part = fields.next().and_then(|part| part.parse::<usize>().ok());
                if let (Some(part), Some(payload), None) = (part, fields.next(), fields.next())
                    && !payload.is_empty()
                    && payload.bytes().all(|byte| byte.is_ascii_hexdigit())
                {
                    if let Some(entry) = segmented.iter_mut().rev().find(|entry| entry.key == key)
                        && let Some(slot) = part
                            .checked_sub(1)
                            .and_then(|part| entry.parts.get_mut(part))
                    {
                        if slot.is_some() {
                            warn_chunk(key, &format!("duplicate chunk data record {part}"));
                        } else {
                            *slot = Some(payload);
                        }
                    } else {
                        warn_chunk(key, "chunk data arrived without a matching header");
                    }
                } else {
                    warn_chunk(key, "malformed chunk data record");
                }
                continue;
            }
            kept.push_str(raw);
        }

        for entry in segmented {
            if entry.parts.iter().any(Option::is_none) {
                let missing = entry
                    .parts
                    .iter()
                    .enumerate()
                    .filter(|(_, part)| part.is_none())
                    .take(12)
                    .map(|(index, _)| (index + 1).to_string())
                    .collect::<Vec<_>>()
                    .join(", ");
                warn_chunk(
                    entry.key,
                    &format!("missing chunk data record(s): {missing}"),
                );
            } else if let Some(bytes) = hex(&entry.parts.into_iter().flatten().collect::<String>())
            {
                if bytes.len() == entry.bytes {
                    found.push((entry.key.to_owned(), bytes));
                } else {
                    warn_chunk(
                        entry.key,
                        &format!("captured {} bytes, expected {}", bytes.len(), entry.bytes),
                    );
                }
            } else {
                warn_chunk(entry.key, "chunk data ended on a partial byte");
            }
        }

        self.body = kept;
        found
    }
}

struct Segmented<'a> {
    key: &'a str,
    bytes: usize,
    parts: Vec<Option<&'a str>>,
}

fn safe_chunk_key(key: &str) -> bool {
    !key.is_empty()
        && key
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || matches!(byte, b'_' | b'-'))
}

fn warn_chunk(key: &str, reason: &str) {
    progress!("[!] dynamic VM chunk {key} was not reconstructed: {reason}");
}

fn hex(data: &str) -> Option<Vec<u8>> {
    let (pairs, remainder) = data.as_bytes().as_chunks::<2>();
    if !remainder.is_empty() {
        return None;
    }
    pairs
        .iter()
        .map(|&[hi, lo]| {
            let hi = char::from(hi).to_digit(16)?;
            let lo = char::from(lo).to_digit(16)?;
            Some((hi * 16 + lo) as u8)
        })
        .collect()
}

trait RetainLines {
    fn retain_lines(&mut self, keep: impl FnMut(&str) -> bool);
}

impl RetainLines for String {
    fn retain_lines(&mut self, mut keep: impl FnMut(&str) -> bool) {
        if let Some(cut) = self.split_inclusive('\n').find(|line| !keep(line)) {
            // The prefix has already been evaluated. Start after the first removal.
            let start = cut.as_ptr() as usize - self.as_ptr() as usize;
            let after = start + cut.len();
            let mut filtered = self[..start].to_owned();
            for line in self[after..]
                .split_inclusive('\n')
                .filter(|line| keep(line))
            {
                filtered.push_str(line);
            }
            *self = filtered;
        }
    }
}

pub fn appended(path: &Path, suffix: &str) -> PathBuf {
    let mut name = OsString::from(path);
    name.push(suffix);
    PathBuf::from(name)
}
