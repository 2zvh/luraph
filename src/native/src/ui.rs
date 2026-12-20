//! What the CLI prints: a few coloured lines, or every step with `--verbose`.

use std::env;
use std::io::IsTerminal;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicBool, Ordering};

/// The first line of every output.
pub const WATERMARK: &str = "-- Deobfuscated by 2zvh | discord.gg/syncrypt";

pub const GREEN: &str = "1;32";
pub const RED: &str = "1;31";
pub const YELLOW: &str = "1;33";
pub const CYAN: &str = "1;36";
pub const PINK: &str = "1;35";
pub const WHITE: &str = "1;97";
pub const GRAY: &str = "90";

static VERBOSE: AtomicBool = AtomicBool::new(false);
static JSON: AtomicBool = AtomicBool::new(false);

/// `--json`: one JSON object per line on standard output, for programs
/// such as the Discord bot.
pub fn set_json(on: bool) {
    JSON.store(on, Ordering::Relaxed);
}

pub fn event(value: serde_json::Value) {
    if JSON.load(Ordering::Relaxed) {
        println!("{value}");
    }
}

/// The step the work is at: capture, lift (with its round) or write.
pub fn stage(name: &str, round: Option<i64>) {
    event(serde_json::json!({"event": "stage", "stage": name, "round": round}));
}

pub fn set_verbose(on: bool) {
    VERBOSE.store(on, Ordering::Relaxed);
}

/// Whether the steps of the work are shown.
pub fn verbose() -> bool {
    VERBOSE.load(Ordering::Relaxed)
}

/// Colours go to a console that shows them, unless NO_COLOR is set.
fn colours() -> bool {
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| {
        env::var_os("NO_COLOR").is_none_or(|value| value.is_empty())
            && std::io::stderr().is_terminal()
            && enable_ansi()
    })
}

pub fn paint(text: &str, colour: &str) -> String {
    if colours() {
        format!("\x1b[{colour}m{text}\x1b[0m")
    } else {
        text.to_owned()
    }
}

pub fn done(message: &str) {
    eprintln!("{} {message}", paint("[+]", GREEN));
}

pub fn warn(message: &str) {
    eprintln!("{} {}", paint("[!]", YELLOW), paint(message, YELLOW));
}

pub fn error(message: &str) {
    eprintln!("{} {}", paint("[-]", RED), paint(message, RED));
}

/// Windows consoles show ANSI colours once asked to.
#[cfg(windows)]
fn enable_ansi() -> bool {
    type Handle = *mut std::ffi::c_void;
    const STD_ERROR_HANDLE: u32 = -12i32 as u32;
    const ENABLE_VIRTUAL_TERMINAL_PROCESSING: u32 = 0x0004;
    #[link(name = "kernel32")]
    unsafe extern "system" {
        fn GetStdHandle(id: u32) -> Handle;
        fn GetConsoleMode(handle: Handle, mode: *mut u32) -> i32;
        fn SetConsoleMode(handle: Handle, mode: u32) -> i32;
    }
    // SAFETY: console calls on this process's own standard error handle,
    // with a valid pointer for the mode.
    unsafe {
        let handle = GetStdHandle(STD_ERROR_HANDLE);
        let mut mode = 0;
        GetConsoleMode(handle, &mut mode) != 0
            && (mode & ENABLE_VIRTUAL_TERMINAL_PROCESSING != 0
                || SetConsoleMode(handle, mode | ENABLE_VIRTUAL_TERMINAL_PROCESSING) != 0)
    }
}

#[cfg(not(windows))]
fn enable_ansi() -> bool {
    true
}
