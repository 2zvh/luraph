//! Settings from bot.toml, with the token from DISCORD_TOKEN when set.

use std::env;
use std::fs;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, ensure};
use serde::Deserialize;

#[derive(Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct Config {
    pub token: String,
    /// What starts a command, such as `.` in `.deobf`.
    pub prefix: String,
    pub commands: Vec<String>,
    /// The luraph-deob executable; found next to the bot when left out.
    pub deob: Option<PathBuf>,
    /// The deobfuscator's project folder, when `deob` is not inside it.
    pub root: Option<PathBuf>,
    /// How many samples run at the same time.
    pub workers: usize,
    pub max_size_mb: f64,
    /// Discord's upload limit for the server.
    pub max_upload_mb: f64,
    /// Seconds before a sample is given up.
    pub timeout: u64,
    /// Channel ids the bot answers in; empty means everywhere.
    pub channels: Vec<u64>,
    pub file_name: String,
    /// Shown in "This file was generated in ...s by <brand>".
    pub brand: String,
    /// An optional last line, in Discord markdown.
    pub sponsor: String,
    pub emoji: Emoji,
}

#[derive(Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct Emoji {
    pub loading: String,
    pub done: String,
    pub warning: String,
    pub error: String,
}

impl Default for Config {
    fn default() -> Self {
        Self {
            token: String::new(),
            prefix: ".".to_owned(),
            commands: vec!["deobf".to_owned(), "deob".to_owned()],
            deob: None,
            root: None,
            workers: 2,
            max_size_mb: 10.0,
            max_upload_mb: 10.0,
            timeout: 600,
            channels: Vec::new(),
            file_name: "deobfuscated.lua".to_owned(),
            brand: "2zvh :3".to_owned(),
            sponsor: String::new(),
            emoji: Emoji::default(),
        }
    }
}

impl Default for Emoji {
    fn default() -> Self {
        Self {
            loading: "⏳".to_owned(),
            done: "✅".to_owned(),
            warning: "⚠️".to_owned(),
            error: "❌".to_owned(),
        }
    }
}

/// Where the bot finds what it runs.
pub struct Setup {
    pub config: Config,
    pub deob: PathBuf,
    /// The project folder, to hide from what is sent.
    pub root: Option<PathBuf>,
}

impl Config {
    /// The given file, or the first bot.toml found in the current folder or
    /// above the executable. Without Discord the token may be missing.
    pub fn load(path: Option<PathBuf>, discord: bool) -> Result<Setup> {
        let path = match path {
            Some(path) => Some(path),
            None => places()
                .map(|folder| folder.join("bot.toml"))
                .find(|path| path.is_file()),
        };
        let (mut config, base) = match &path {
            Some(path) => {
                let text = fs::read_to_string(path)
                    .with_context(|| format!("could not read {}", path.display()))?;
                let config: Config = toml::from_str(&text)
                    .with_context(|| format!("{} is not valid", path.display()))?;
                (config, path.parent().map(Path::to_path_buf))
            }
            None => (Config::default(), None),
        };
        // The environment first, then a .env file, then bot.toml.
        let dotenv = places()
            .map(|folder| folder.join(".env"))
            .find(|path| path.is_file())
            .map(|path| dotenv(&fs::read_to_string(path).unwrap_or_default()))
            .unwrap_or_default();
        let setting = |name: &str| {
            env::var(name)
                .ok()
                .filter(|value| !value.trim().is_empty())
                .or_else(|| {
                    dotenv
                        .iter()
                        .find(|(key, _)| key.eq_ignore_ascii_case(name))
                        .map(|(_, value)| value.clone())
                })
                .filter(|value| !value.trim().is_empty())
        };
        if let Some(token) = setting("DISCORD_TOKEN") {
            config.token = token;
        }
        if let Some(prefix) = setting("PREFIX") {
            config.prefix = prefix.trim().to_owned();
        }
        config.token = config.token.trim().trim_start_matches("Bot ").to_owned();
        ensure!(
            !discord || !config.token.is_empty(),
            "no bot token: put DISCORD_TOKEN in src/bot/.env"
        );
        ensure!(!config.commands.is_empty(), "commands is empty");
        config.workers = config.workers.max(1);

        let resolve = |path: &Path| match &base {
            Some(base) if path.is_relative() => base.join(path),
            _ => path.to_path_buf(),
        };
        let root = config.root.as_deref().map(resolve);
        let exe = format!("luraph-deob{}", env::consts::EXE_SUFFIX);
        let (deob, found_root) = match config.deob.as_deref().map(resolve) {
            Some(deob) => (deob, None),
            None => places()
                .find_map(|folder| {
                    let deob = folder.join("src/native/target/release").join(&exe);
                    deob.is_file().then_some((deob, Some(folder)))
                })
                .context(
                    "luraph-deob not found: build it with `cargo build --release` in src/native, or set deob in bot.toml",
                )?,
        };
        ensure!(deob.is_file(), "{} does not exist", deob.display());
        config.root = root.clone();
        Ok(Setup {
            config,
            deob,
            root: root.or(found_root),
        })
    }
}

/// `KEY=value` lines; `#` starts a comment, and quotes around a value go.
fn dotenv(text: &str) -> Vec<(String, String)> {
    text.lines()
        .filter_map(|line| {
            let line = line.trim();
            let line = line.strip_prefix("export ").unwrap_or(line);
            if line.starts_with('#') {
                return None;
            }
            let (key, value) = line.split_once('=')?;
            let value = value.trim();
            let value = [('"', '"'), ('\'', '\'')]
                .iter()
                .find_map(|&(open, close)| value.strip_prefix(open)?.strip_suffix(close))
                .unwrap_or(value);
            Some((key.trim().to_owned(), value.to_owned()))
        })
        .collect()
}

#[cfg(test)]
mod tests {
    #[test]
    fn dotenv_lines() {
        let pairs =
            super::dotenv("# token\nDISCORD_TOKEN=\"abc.def\"\r\nexport PREFIX = !\n\nbroken\n");
        assert_eq!(
            pairs,
            [
                ("DISCORD_TOKEN".to_owned(), "abc.def".to_owned()),
                ("PREFIX".to_owned(), "!".to_owned())
            ]
        );
    }
}

/// The current folder and those above the executable.
fn places() -> impl Iterator<Item = PathBuf> {
    let current = env::current_dir().ok();
    let exe = env::current_exe().ok();
    let above_exe = exe.into_iter().flat_map(|exe| {
        exe.ancestors()
            .skip(1)
            .map(Path::to_path_buf)
            .collect::<Vec<_>>()
    });
    current
        .into_iter()
        .flat_map(|current| {
            current
                .ancestors()
                .map(Path::to_path_buf)
                .collect::<Vec<_>>()
        })
        .chain(above_exe)
}
