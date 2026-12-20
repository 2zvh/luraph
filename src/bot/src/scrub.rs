//! Takes file paths out of text before it goes to Discord: a path becomes
//! its file name, and a user's home folder never shows.

use std::cmp::Reverse;
use std::path::PathBuf;

pub struct Scrubber {
    /// Folders to hide, longest first, in every spelling a path can take.
    roots: Vec<String>,
}

impl Scrubber {
    pub fn new(paths: impl IntoIterator<Item = PathBuf>) -> Self {
        let mut roots = Vec::new();
        for path in paths {
            let mut forms = vec![path.clone()];
            forms.extend(path.canonicalize());
            for form in forms {
                let text = form.to_string_lossy();
                let text = text
                    .trim_start_matches(r"\\?\")
                    .trim_end_matches(['\\', '/']);
                // A drive or the file system root would hide everything.
                if text.len() < 4 {
                    continue;
                }
                for variant in [
                    text.to_owned(),
                    text.replace('\\', "/"),
                    text.replace('/', "\\"),
                    text.replace('\\', "\\\\").replace('/', "\\\\"),
                ] {
                    if !roots.contains(&variant) {
                        roots.push(variant);
                    }
                }
            }
        }
        roots.sort_by_key(|root| Reverse(root.len()));
        Self { roots }
    }

    pub fn clean(&self, text: &str) -> String {
        let mut text = text.to_owned();
        for root in &self.roots {
            if contains_ignoring_case(&text, root) {
                text = replace_root(&text, root);
            }
        }
        absolute_paths(&text)
    }
}

fn contains_ignoring_case(text: &str, needle: &str) -> bool {
    text.to_ascii_lowercase()
        .contains(&needle.to_ascii_lowercase())
}

/// Where a path written in text stops.
fn is_end(byte: u8) -> bool {
    byte.is_ascii_whitespace() || b"\"'`<>|,;()[]{}*?:".contains(&byte)
}

fn token_end(bytes: &[u8], from: usize) -> usize {
    bytes[from..]
        .iter()
        .position(|&byte| is_end(byte))
        .map_or(bytes.len(), |offset| from + offset)
}

fn parts(path: &str) -> Vec<&str> {
    path.split(['\\', '/'])
        .filter(|part| !part.is_empty())
        .collect()
}

/// What a path is shown as: its file name, unless that is a user's folder.
fn shown(path: &str) -> String {
    let parts = parts(path);
    match parts.as_slice() {
        [.., parent, _] if ["users", "home"].contains(&parent.to_ascii_lowercase().as_str()) => {
            "<path>".to_owned()
        }
        [.., last] if !last.ends_with(':') => (*last).to_owned(),
        _ => "<path>".to_owned(),
    }
}

/// Every path under `root` becomes the name of what it points at.
fn replace_root(text: &str, root: &str) -> String {
    let lower = text.to_ascii_lowercase();
    let needle = root.to_ascii_lowercase();
    let bytes = text.as_bytes();
    let mut output = String::with_capacity(text.len());
    let (mut copied, mut from) = (0, 0);
    while let Some(found) = lower[from..].find(&needle) {
        let start = from + found;
        let after = start + needle.len();
        // `C:\Users\Al` is not a folder of `C:\Users\Alex`.
        if after < bytes.len() && !matches!(bytes[after], b'\\' | b'/') && !is_end(bytes[after]) {
            from = after;
            continue;
        }
        let begin = if text[..start].ends_with(r"\\?\") {
            start - 4
        } else {
            start
        };
        let end = token_end(bytes, after);
        output.push_str(&text[copied..begin]);
        match parts(&text[after..end]).last() {
            Some(name) => output.push_str(name),
            None => output.push_str("<path>"),
        }
        copied = end;
        from = end;
    }
    output.push_str(&text[copied..]);
    output
}

/// Any other absolute path: `C:\...`, `C:/...` or a Unix home or temp path.
fn absolute_paths(text: &str) -> String {
    const UNIX: [&str; 6] = ["/home/", "/Users/", "/root/", "/tmp/", "/var/", "/mnt/"];
    let bytes = text.as_bytes();
    let mut output = String::with_capacity(text.len());
    let (mut copied, mut at) = (0, 0);
    while at < bytes.len() {
        let free = at == 0
            || !(bytes[at - 1].is_ascii_alphanumeric() || b"./:_-".contains(&bytes[at - 1]));
        let drive = at + 2 < bytes.len()
            && bytes[at].is_ascii_alphabetic()
            && bytes[at + 1] == b':'
            && matches!(bytes[at + 2], b'\\' | b'/');
        let unix = bytes[at] == b'/' && UNIX.iter().any(|root| text[at..].starts_with(root));
        if free && (drive || unix) {
            let end = token_end(bytes, if drive { at + 2 } else { at });
            output.push_str(&text[copied..at]);
            output.push_str(&shown(&text[at..end]));
            copied = end;
            at = end;
            continue;
        }
        at += 1;
        while at < bytes.len() && !text.is_char_boundary(at) {
            at += 1;
        }
    }
    output.push_str(&text[copied..]);
    output
}

#[cfg(test)]
mod tests {
    use super::*;

    fn scrubber() -> Scrubber {
        Scrubber::new([
            PathBuf::from(r"C:\Users\Alex\AppData\Local\Temp"),
            PathBuf::from(r"C:\Users\Alex\Downloads\deob tool (2)"),
            PathBuf::from(r"C:\Users\Alex"),
        ])
    }

    #[test]
    fn paths_become_file_names() {
        let s = scrubber();
        assert_eq!(
            s.clean(
                r"could not read C:\Users\Alex\AppData\Local\Temp\deob_bot_x\input.lua: denied"
            ),
            "could not read input.lua: denied"
        );
        assert_eq!(
            s.clean(
                r#"error("C:/Users/Alex/Downloads/deob tool (2)/src/runtime/envlog.luau:12: x")"#
            ),
            r#"error("envlog.luau:12: x")"#
        );
        assert_eq!(
            s.clean(r#"local p = "C:\\Users\\Alex\\AppData\\Local\\Temp\\job\\input.lua""#),
            r#"local p = "input.lua""#
        );
        assert_eq!(s.clean(r"\\?\C:\Users\Alex\x.lua"), "x.lua");
    }

    #[test]
    fn a_home_folder_never_shows() {
        let s = scrubber();
        assert_eq!(s.clean(r"in C:\Users\Alex now"), "in <path> now");
        assert_eq!(s.clean(r"in D:\Users\Sam now"), "in <path> now");
        assert_eq!(s.clean("at /home/sam ok"), "at <path> ok");
        assert_eq!(s.clean("at /tmp/job/input.lua:3:"), "at input.lua:3:");
    }

    #[test]
    fn code_and_links_stay() {
        let s = scrubber();
        for text in [
            r#"game:HttpGet("https://pastebin.com/raw/abc")"#,
            r#"Image = "rbxassetid://18245826428""#,
            "local a = b:c(d) / e",
            "x = t[1]:Clone()",
            "s = 'é:/ü'",
        ] {
            assert_eq!(s.clean(text), text);
        }
    }
}
