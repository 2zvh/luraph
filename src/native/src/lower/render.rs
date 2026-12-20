//! Prints statements and expressions as Luau.

use super::ir::*;
use super::simplify::expands;
use regex::Regex;
use std::collections::HashMap;
use std::fmt::Write;
use std::rc::Rc;
use std::sync::OnceLock;

const TABLE_WIDTH: usize = 100;
/// Binds tighter than every operator: before `.x`, `[k]` or `(...)`.
const PREFIX: u8 = 11;
const UNARY: u8 = 8;

const KEYWORDS: [&str; 22] = [
    "and", "break", "do", "else", "elseif", "end", "false", "for", "function", "if", "in", "local",
    "nil", "not", "or", "repeat", "return", "then", "true", "until", "while", "continue",
];

fn is_name(text: &str) -> bool {
    text.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
        && text.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
        && !KEYWORDS.contains(&text)
}

/// A string constant that can be written as a name after a dot.
fn field(key: &Expr) -> Option<&str> {
    std::str::from_utf8(key.bytes()?)
        .ok()
        .filter(|name| is_name(name))
}

/// The operator's text and how tightly it binds.
fn operator(op: Op) -> (&'static str, u8) {
    match op {
        Op::Or => ("or", 1),
        Op::And => ("and", 2),
        Op::Eq => ("==", 3),
        Op::Ne => ("~=", 3),
        Op::Lt => ("<", 3),
        Op::Le => ("<=", 3),
        Op::Gt => (">", 3),
        Op::Ge => (">=", 3),
        Op::Concat => ("..", 5),
        Op::Add => ("+", 6),
        Op::Sub => ("-", 6),
        Op::Mul => ("*", 7),
        Op::Div => ("/", 7),
        Op::FloorDiv => ("//", 7),
        Op::Mod => ("%", 7),
        Op::Pow => ("^", 10),
    }
}

fn is_arithmetic(op: Op) -> bool {
    operator(op).1 > 3
}

/// The same path of names and constant keys: reads the same value twice.
pub fn same_path(a: &E, b: &E) -> bool {
    fn equal(a: &E, b: &E) -> Option<bool> {
        Some(match (&**a, &**b) {
            (Expr::Const(a), Expr::Const(b)) => a.identical(b),
            (Expr::Reg(a), Expr::Reg(b)) => a == b,
            (Expr::Upval(a), Expr::Upval(b)) => a == b,
            (Expr::Global(a), Expr::Global(b)) | (Expr::Local(a), Expr::Local(b)) => a == b,
            (Expr::Index(a, i), Expr::Index(b, k)) => {
                equal(a, b).unwrap_or_else(|| Rc::ptr_eq(a, b))
                    && equal(i, k).unwrap_or_else(|| Rc::ptr_eq(i, k))
            }
            _ => return None,
        })
    }
    equal(a, b).unwrap_or(false)
}

pub struct Renderer<'a> {
    names: &'a HashMap<Up, Name>,
    loops: &'a Loops,
    /// Indentation of the statement being printed.
    indent: String,
}

impl<'a> Renderer<'a> {
    pub fn new(names: &'a HashMap<Up, Name>, loops: &'a Loops) -> Self {
        Self {
            names,
            loops,
            indent: String::new(),
        }
    }

    fn list(&mut self, exprs: &[E]) -> String {
        let parts: Vec<_> = exprs.iter().map(|expr| self.expr(expr, 0)).collect();
        parts.join(", ")
    }

    pub fn expr(&mut self, expr: &Expr, outer: u8) -> String {
        match expr {
            Expr::Const(value) => {
                let text = constant(value);
                if text.starts_with('-') && outer > UNARY {
                    format!("({text})")
                } else {
                    text
                }
            }
            Expr::Reg(reg) => format!("r{reg}"),
            Expr::Local(name) => name.to_string(),
            Expr::Pseudo(name, depth) => format!("{name}_{depth}"),
            Expr::Global(name) if &**name == "_ENV" => "getfenv()".to_owned(),
            Expr::Global(name) if name.split('.').all(is_name) => name.to_string(),
            Expr::Global(name) => {
                let bytes: Vec<u8> = name.chars().map(|c| c as u8).collect();
                format!("getfenv()[{}]", quote(&bytes))
            }
            Expr::Upval(up) => match (self.names.get(up), up) {
                (Some(name), _) => name.to_string(),
                (None, Up(index, None)) => format!("upv{index}"),
                (None, Up(index, Some(reg))) => format!("upv{index}_{reg}"),
            },
            Expr::Vararg(1) => "...".to_owned(),
            Expr::Vararg(index) => format!("select({index}, ...)"),
            Expr::Index(object, key) => self.index(object, key),
            Expr::Bin(op, a, b) => self.binary(*op, a, b, outer),
            Expr::Un(op, a) => {
                let operand = self.expr(a, UNARY);
                let text = match op {
                    UnOp::Not => format!("not {operand}"),
                    // Two dashes would start a comment.
                    UnOp::Minus if operand.starts_with('-') => format!("-({operand})"),
                    UnOp::Minus => format!("-{operand}"),
                    UnOp::Len => format!("#{operand}"),
                };
                if outer > UNARY {
                    format!("({text})")
                } else {
                    text
                }
            }
            Expr::Call(function, args) => self.call(function, args),
            Expr::Table(items, tail) => self.table(items, tail.as_ref()),
            Expr::Closure(_) => "function(...) --[[ closure ]] end".to_owned(),
            Expr::Func(function) => function.lines.join(&format!("\n{}", self.indent)),
            Expr::Stepper(generic, count, args) => {
                let args = self.list(args);
                let names: Vec<_> = (1..=(*count).max(1)).map(|i| format!("v{i}")).collect();
                let names = names.join(", ");
                let (params, head) = if *generic {
                    ("f, s, var", format!("for {names} in f, s, var do"))
                } else {
                    ("a, b, c", "for v1 = a, b, c do".to_owned())
                };
                format!(
                    "(function(...) local {params} = ...; local co = coroutine.wrap(function() coroutine.yield(); {head} coroutine.yield(true, {names}) end end); co(); return co end)({args})"
                )
            }
            Expr::Iterator(args) => format!(
                "(function(f, s, var) local co = coroutine.wrap(function() coroutine.yield(); for a, b, c, d, e, g, h, i, j, k in f, s, var do coroutine.yield(true, {{a, b, c, d, e, g, h, i, j, k}}) end end); co(); return co end)({})",
                self.list(args)
            ),
            Expr::TempVal(temp, index) => format!("t{temp}[{index}]"),
            Expr::Count(tail) => format!("select(\"#\", {})", self.tail(tail)),
            Expr::Tail(tail) => self.tail(tail),
            Expr::Pack(values) => format!("table.pack({})", self.multi(values, true)),
            Expr::Other(_, text) => rgb_source(text).unwrap_or_else(|| text.to_string()),
            Expr::NewTable(_) => "nil --[[?NewTable]]".to_owned(),
            Expr::GenIter(_) => "nil --[[?GenIter]]".to_owned(),
        }
    }

    fn index(&mut self, object: &E, key: &E) -> String {
        let field = field(key);
        if let Some(name) = field
            && object.is_global("_ENV")
        {
            return name.to_owned();
        }
        let object = self.prefix(object);
        match field {
            Some(name) => format!("{object}.{name}"),
            None => format!("{object}[{}]", self.expr(key, 0)),
        }
    }

    fn binary(&mut self, op: Op, a: &E, b: &E, outer: u8) -> String {
        if a.constant().is_some() && b.constant().is_none() {
            // `5 > x` reads better as `x < 5`.
            match op {
                Op::Lt => return self.binary(Op::Gt, b, a, outer),
                Op::Le => return self.binary(Op::Ge, b, a, outer),
                _ => {}
            }
        }
        let (text, level) = operator(op);
        let (left, right) = match op {
            Op::Concat | Op::Pow => (level + 1, level),
            Op::And | Op::Or => (level, level),
            // a - (b - c) is not a - b - c.
            _ => (level, level + 1),
        };
        let text = format!("{} {text} {}", self.expr(a, left), self.expr(b, right));
        if level < outer {
            format!("({text})")
        } else {
            text
        }
    }

    /// An expression usable before `.x`, `[k]`, `(args)` and `:m()`.
    fn prefix(&mut self, expr: &Expr) -> String {
        let text = self.expr(expr, PREFIX);
        let plain = match expr {
            Expr::Reg(_)
            | Expr::Global(_)
            | Expr::Upval(_)
            | Expr::Index(..)
            | Expr::Call(..)
            | Expr::Local(_)
            | Expr::Pseudo(..) => true,
            Expr::Const(_) => false,
            _ => text.starts_with('('),
        };
        if plain && text != "nil" {
            text
        } else {
            format!("({text})")
        }
    }

    fn call(&mut self, function: &E, args: &Multi) -> String {
        if let Expr::Index(object, key) = &**function
            && let Some(name) = field(key)
            && let Some(first) = args.items.first()
        {
            let mut text = None;
            let same = Rc::ptr_eq(object, first)
                || same_path(object, first)
                || std::mem::discriminant(&**object) == std::mem::discriminant(&**first) && {
                    let object = text.insert(self.prefix(object));
                    self.prefix(first) == **object
                };
            if same {
                let object = text.unwrap_or_else(|| self.prefix(object));
                let args = self.values(&args.items[1..], args.tail.as_ref(), true);
                return format!("{object}:{name}({args})");
            }
        }
        if let Some([r, g, b]) = rgb(function, args) {
            return format!("Color3.fromRGB({r}, {g}, {b})");
        }
        format!("{}({})", self.prefix(function), self.multi(args, true))
    }

    fn tail(&mut self, tail: &Tail) -> String {
        match tail {
            Tail::Call(call) => self.expr(call, 0),
            Tail::Temp(temp, start) => format!("table.unpack(t{temp}, {start}, t{temp}.n)"),
            Tail::Vararg(1) => "...".to_owned(),
            Tail::Vararg(start) => format!("select({start}, ...)"),
        }
    }

    fn multi(&mut self, values: &Multi, truncate: bool) -> String {
        self.values(&values.items, values.tail.as_ref(), truncate)
    }

    /// An expression list. A call or `...` in the last place would give all
    /// its values: as an item it means the first only, so it gets
    /// parentheses unless the context cuts the list anyway.
    fn values(&mut self, items: &[E], tail: Option<&Tail>, truncate: bool) -> String {
        let mut parts: Vec<_> = items.iter().map(|item| self.expr(item, 0)).collect();
        if let Some(tail) = tail {
            parts.push(self.tail(tail));
        } else if truncate
            && items.last().is_some_and(|last| expands(last))
            && let Some(last) = parts.last_mut()
        {
            *last = format!("({last})");
        }
        parts.join(", ")
    }

    /// One line when it fits, else one field per line.
    fn table(&mut self, items: &Items, tail: Option<&Tail>) -> String {
        if items.is_empty() && tail.is_none() {
            return "{}".to_owned();
        }
        let indent = self.indent.clone();
        self.indent.push('\t');
        let parts = self.fields(items, tail);
        self.indent.clone_from(&indent);
        let line = format!("{{ {} }}", parts.join(", "));
        if !parts.iter().any(|part| part.contains('\n'))
            && 4 * indent.len() + line.chars().count() <= TABLE_WIDTH
        {
            return line;
        }
        if let [(_, value)] = &items[..]
            && tail.is_none()
            && matches!(**value, Expr::Func(_))
        {
            return format!("{{ {} }}", self.fields(items, tail).join(", "));
        }
        let mut text = "{\n".to_owned();
        for part in parts {
            writeln!(text, "{indent}\t{part},").unwrap();
        }
        text.push_str(&indent);
        text.push('}');
        text
    }

    fn fields(&mut self, items: &Items, tail: Option<&Tail>) -> Vec<String> {
        let mut parts = Vec::with_capacity(items.len() + 1);
        for (i, (key, value)) in items.iter().enumerate() {
            let text = self.expr(value, 0);
            parts.push(match key {
                None if i + 1 == items.len() && tail.is_none() && expands(value) => {
                    format!("({text})")
                }
                None => text,
                Some(key) => match field(key) {
                    Some(name) => format!("{name} = {text}"),
                    None => format!("[{}] = {text}", self.expr(key, 0)),
                },
            });
        }
        parts.extend(tail.map(|tail| self.tail(tail)));
        parts
    }

    // ---- statements

    pub fn block(&mut self, stmts: &[Stmt], indent: &str) -> Vec<String> {
        let mut lines: Vec<String> = Vec::new();
        for stmt in stmts {
            let mut new = self.stmt(stmt, indent);
            if !lines.is_empty()
                && let Some(first) = new.first_mut()
                && first[indent.len()..].starts_with('(')
            {
                // It would continue the line before as a call.
                first.insert(indent.len(), ';');
            }
            for line in new {
                if line.contains('\n') {
                    lines.extend(line.split('\n').map(str::to_owned));
                } else {
                    lines.push(line);
                }
            }
        }
        lines
    }

    /// `head`, the indented body, then `end`.
    fn nested(&mut self, head: String, body: &[Stmt], end: &str, indent: &str) -> Vec<String> {
        let mut lines = vec![format!("{indent}{head}")];
        lines.extend(self.block(body, &format!("{indent}\t")));
        lines.push(format!("{indent}{end}"));
        lines
    }

    pub fn stmt(&mut self, stmt: &Stmt, indent: &str) -> Vec<String> {
        indent.clone_into(&mut self.indent);
        let line = match stmt {
            Stmt::Assign(assign) => self.assign(assign),
            Stmt::Call(call) => self.expr(call, 0),
            Stmt::Temp(temp, call) => {
                format!("local t{temp} = table.pack({})", self.expr(call, 0))
            }
            Stmt::SetList(table, start, values) if values.tail.is_none() => {
                if values.items.is_empty() {
                    return Vec::new();
                }
                let object = self.prefix(table);
                let targets: Vec<_> = (0..values.items.len() as i64)
                    .map(|i| format!("{object}[{}]", start + i))
                    .collect();
                format!("{} = {}", targets.join(", "), self.multi(values, false))
            }
            Stmt::SetList(table, start, values) => {
                let (values, table) = (self.multi(values, true), self.expr(table, 0));
                return vec![
                    format!("{indent}do"),
                    format!("{indent}\tlocal values = table.pack({values})"),
                    format!("{indent}\ttable.move(values, 1, values.n, {start}, {table})"),
                    format!("{indent}end"),
                ];
            }
            Stmt::Local(names) => format!("local {}", names.join(", ")),
            Stmt::Comment(text) if text.is_empty() => return Vec::new(),
            Stmt::Comment(text) => format!("-- {text}"),
            Stmt::Close(..) | Stmt::ForPrep(_) => return Vec::new(),
            Stmt::Do(body) => return self.nested("do".to_owned(), body, "end", indent),
            Stmt::If(cond, then, other) => return self.branch(cond, then, other, indent),
            Stmt::Loop(kind, body) => return self.repeat(kind, body, indent),
            Stmt::Break => "break".to_owned(),
            Stmt::Continue => "continue".to_owned(),
            Stmt::Return(values) => match values {
                Some(values) if !values.is_empty() => {
                    format!("return {}", self.multi(values, true))
                }
                _ => "return".to_owned(),
            },
            Stmt::Crash => "LPH_CRASH()".to_owned(),
            Stmt::Error(message) => {
                let message = message.replace('\\', "\\\\").replace('"', "'");
                format!("error(\"devirt: {message}\")")
            }
            Stmt::Goto(target) => format!(
                "error(\"devirt: unstructured jump to block_{target}\") -- goto block_{target}"
            ),
            Stmt::Set(..) | Stmt::Invoke(..) => unreachable!("converted by simplify"),
        };
        vec![format!("{indent}{line}")]
    }

    fn assign(&mut self, assign: &Assign) -> String {
        let values = self.multi(
            &assign.values,
            assign.targets.len() > assign.values.items.len(),
        );
        let targets: Vec<_> = assign
            .targets
            .iter()
            .map(|target| match &**target {
                Expr::Const(slot) if !matches!(slot, Val::Bytes(_)) => {
                    format!("__SLOT_{}__", constant(slot))
                }
                target => self.expr(target, 0),
            })
            .collect();
        let targets = targets.join(", ");
        // `local x` holds nil already.
        let nils = assign.values.tail.is_none()
            && assign
                .values
                .items
                .iter()
                .all(|value| matches!(**value, Expr::Const(Val::Nil)));
        if assign.local && nils {
            return format!("local {targets}");
        }
        if assign.local {
            return format!("local {targets} = {values}");
        }
        if let Some((target, value)) = assign.single()
            && matches!(**target, Expr::Local(_) | Expr::Reg(_) | Expr::Upval(_))
            && let Expr::Bin(op, a, b) = &**value
            && is_arithmetic(*op)
            && std::mem::discriminant(&**a) == std::mem::discriminant(&**target)
            && self.expr(a, 0) == targets
        {
            return format!("{targets} {}= {}", operator(*op).0, self.expr(b, 0));
        }
        format!("{targets} = {values}")
    }

    fn branch(&mut self, cond: &E, then: &[Stmt], mut other: &[Stmt], indent: &str) -> Vec<String> {
        let inner = format!("{indent}\t");
        let mut lines = vec![format!("{indent}if {} then", self.expr(cond, 0))];
        lines.extend(self.block(then, &inner));
        while let [Stmt::If(cond, then, next)] = other {
            lines.push(format!("{indent}elseif {} then", self.expr(cond, 0)));
            lines.extend(self.block(then, &inner));
            other = next;
        }
        if !other.is_empty() {
            lines.push(format!("{indent}else"));
            lines.extend(self.block(other, &inner));
        }
        lines.push(format!("{indent}end"));
        lines
    }

    fn repeat(&mut self, kind: &LoopKind, body: &[Stmt], indent: &str) -> Vec<String> {
        let loops = self.loops;
        let head = match kind {
            LoopKind::Forever => "while true do".to_owned(),
            LoopKind::While(cond) => format!("while {} do", self.expr(cond, 0)),
            LoopKind::Repeat(cond) => {
                let mut lines = vec![format!("{indent}repeat")];
                lines.extend(self.block(body, &format!("{indent}\t")));
                lines.push(format!("{indent}until {}", self.expr(cond, 0)));
                return lines;
            }
            LoopKind::For(variable, header) => {
                let header = &loops[*header];
                let unit = header[2].constant().is_some_and(|step| step.is(1));
                let shown = if unit { &header[..2] } else { &header[..] };
                format!("for {} = {} do", self.expr(variable, 0), self.list(shown))
            }
            LoopKind::ForIn(variables, header) => {
                let mut header = &loops[*header][..];
                // `next, t, nil` is what `next, t` gives.
                while let [before @ .., last] = header
                    && matches!(last.constant(), Some(Val::Nil))
                    && before.last().is_some_and(|value| !expands(value))
                {
                    header = before;
                }
                format!("for {} in {} do", self.list(variables), self.list(header))
            }
        };
        self.nested(head, body, "end", indent)
    }
}

// ---- constants

pub fn constant(value: &Val) -> String {
    let number = match value {
        Val::Nil => return "nil".to_owned(),
        Val::Bool(value) => return value.to_string(),
        Val::Bytes(bytes) => return quote(bytes),
        Val::Int(value) => *value as f64,
        Val::Float(value) => *value,
    };
    if number.is_nan() {
        return "(0/0)".to_owned();
    }
    if number.is_infinite() {
        return if number > 0.0 {
            "math.huge"
        } else {
            "-math.huge"
        }
        .to_owned();
    }
    if number.abs() >= 1e9 && number.fract() == 0.0 {
        // 3000000000 as 3e9, when three digits are exact.
        let short = format!("{number:.2e}");
        if short.parse() == Ok(number) {
            let (digits, exponent) = short.split_once('e').unwrap();
            let digits = digits.trim_end_matches('0').trim_end_matches('.');
            return format!("{digits}e{exponent}");
        }
    }
    number_text(value)
}

/// Printable as is: no controls, unassigned or private characters, format
/// characters or separators.
fn is_visible(c: char) -> bool {
    static HIDDEN: OnceLock<Regex> = OnceLock::new();
    let hidden = HIDDEN.get_or_init(|| Regex::new(r"^[\p{C}\p{Z}]$").unwrap());
    !hidden.is_match(c.encode_utf8(&mut [0; 4]))
}

/// `[==[...]==]` for text of several lines, if it needs no escapes.
fn long_string(bytes: &[u8]) -> Option<String> {
    let newlines = bytes.iter().filter(|&&byte| byte == b'\n').count();
    if newlines < 2 || bytes.len() < 60 || bytes.contains(&b'\r') {
        return None;
    }
    let text = std::str::from_utf8(bytes).ok()?;
    let mut previous = None;
    let mut rest = text.chars().peekable();
    while let Some(c) = rest.next() {
        let wide = |c: Option<char>| c.is_some_and(|c| !c.is_ascii());
        let shown = match c {
            '\n' | '\t' | ' '..='~' => true,
            // Joins the parts of an emoji.
            '\u{200d}' => wide(previous) && wide(rest.peek().copied()),
            c => !c.is_ascii() && is_visible(c),
        };
        if !shown {
            return None;
        }
        previous = Some(c);
    }
    let close = (0..)
        .map(|level| format!("]{}]", "=".repeat(level)))
        .find(|close| format!("{text}{close}").find(close) == Some(text.len()))?;
    let open = close.replace(']', "[");
    // The first newline of a long string does not count.
    let first = if text.starts_with('\n') { "\n" } else { "" };
    let body = format!("{first}{text}").replace('\n', crate::textpass::LONG_NEWLINE);
    Some(format!("{open}{body}{close}"))
}

pub fn quote(bytes: &[u8]) -> String {
    if let Some(text) = long_string(bytes) {
        return text;
    }
    let mut text = String::with_capacity(bytes.len() + 2);
    text.push('"');
    let mut i = 0;
    while i < bytes.len() {
        let byte = bytes[i];
        if let Some(c) = wide_char(&bytes[i..]) {
            let end = i + c.len_utf8();
            let shown = if c == '\u{200d}' {
                i > 0 && bytes[i - 1] >= 0x80 && bytes.get(end).is_some_and(|&next| next >= 0x80)
            } else {
                is_visible(c)
            };
            if shown {
                text.push(c);
            } else {
                write!(text, "\\u{{{:X}}}", u32::from(c)).unwrap();
            }
            i = end;
            continue;
        }
        i += 1;
        match byte {
            b'"' => text.push_str("\\\""),
            b'\\' => text.push_str("\\\\"),
            b'\n' => text.push_str("\\n"),
            b'\r' => text.push_str("\\r"),
            b'\t' => text.push_str("\\t"),
            b' '..=b'~' => text.push(char::from(byte)),
            _ if bytes.get(i).is_some_and(u8::is_ascii_digit) => {
                write!(text, "\\{byte:03}").unwrap();
            }
            _ => write!(text, "\\{byte}").unwrap(),
        }
    }
    text.push('"');
    text
}

/// The character of a UTF-8 sequence of two or more bytes at the start.
fn wide_char(bytes: &[u8]) -> Option<char> {
    let length = match bytes[0] {
        0xC2..=0xDF => 2,
        0xE0..=0xEF => 3,
        0xF0..=0xF4 => 4,
        _ => return None,
    };
    std::str::from_utf8(bytes.get(..length)?)
        .ok()?
        .chars()
        .next()
}

/// `Color3.new(r / 255, g / 255, b / 255)` as Roblox keeps it, in 32 bit
/// floats: the channels of `Color3.fromRGB`, which gives the same colour.
fn rgb(function: &E, args: &Multi) -> Option<[i64; 3]> {
    let is_new = match &**function {
        Expr::Global(name) | Expr::Other(_, name) => &**name == "Color3.new",
        Expr::Index(object, key) => object.is_global("Color3") && field(key) == Some("new"),
        _ => false,
    };
    let ([r, g, b], None) = (&args.items[..], &args.tail) else {
        return None;
    };
    if !is_new {
        return None;
    }
    let number = |value: &E| match **value {
        Expr::Const(Val::Int(value)) => Some(value as f64),
        Expr::Const(Val::Float(value)) => Some(value),
        _ => None,
    };
    channels([number(r)?, number(g)?, number(b)?])
}

/// The same for a colour the harness wrote as source.
fn rgb_source(text: &str) -> Option<String> {
    let inner = text.strip_prefix("Color3.new(")?.strip_suffix(')')?;
    let numbers: Vec<f64> = inner
        .split(',')
        .map(|part| part.trim().parse().ok())
        .collect::<Option<_>>()?;
    let [r, g, b] = channels(numbers.try_into().ok()?)?;
    Some(format!("Color3.fromRGB({r}, {g}, {b})"))
}

/// Whole channels out of 255, if some are not 0 or 1.
fn channels(values: [f64; 3]) -> Option<[i64; 3]> {
    let fraction = values.iter().any(|&value| value != 0.0 && value != 1.0);
    let channel = |value: f64| {
        let scaled = value * 255.0;
        let whole = scaled.round();
        ((0.0..=1.0).contains(&value) && (scaled - whole).abs() < 1e-4).then_some(whole as i64)
    };
    let channels = [
        channel(values[0])?,
        channel(values[1])?,
        channel(values[2])?,
    ];
    fraction.then_some(channels)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn show(expr: E) -> String {
        Renderer::new(&HashMap::new(), &Vec::new()).expr(&expr, 0)
    }

    fn reg(reg: i64) -> E {
        Rc::new(Expr::Reg(reg))
    }

    #[test]
    fn keeps_the_grouping_of_operators() {
        let sum = bin(Op::Add, reg(2), reg(3));
        assert_eq!(show(bin(Op::Sub, reg(1), sum.clone())), "r1 - (r2 + r3)");
        assert_eq!(show(bin(Op::Sub, sum.clone(), reg(1))), "r2 + r3 - r1");
        assert_eq!(show(bin(Op::Mul, sum, reg(1))), "(r2 + r3) * r1");
        let pow = bin(Op::Pow, reg(1), reg(2));
        assert_eq!(show(bin(Op::Pow, pow.clone(), reg(3))), "(r1 ^ r2) ^ r3");
        assert_eq!(show(bin(Op::Pow, reg(3), pow)), "r3 ^ r1 ^ r2");
        let minus = |a| Rc::new(Expr::Un(UnOp::Minus, a));
        assert_eq!(show(minus(minus(reg(1)))), "-(-r1)");
        assert_eq!(show(bin(Op::Lt, int(5), reg(1))), "r1 > 5");
    }

    #[test]
    fn writes_colours_out_of_255() {
        let color = "Color3.new(0.7764706015586853, 0.62745100259780884, 0.96470588445663452)";
        assert_eq!(
            rgb_source(color).as_deref(),
            Some("Color3.fromRGB(198, 160, 246)")
        );
        assert_eq!(
            rgb_source("Color3.new(0.89803922176361084, 0, 0)").as_deref(),
            Some("Color3.fromRGB(229, 0, 0)")
        );
        // Plain values stay.
        assert_eq!(rgb_source("Color3.new(0, 0, 0)"), None);
        assert_eq!(rgb_source("Color3.new(0.5, 1, 1)"), None);
        assert_eq!(rgb_source("Vector3.new(0.2, 0.4, 0.6)"), None);
    }

    #[test]
    fn writes_constants() {
        for (value, expected) in [
            (Val::Int(3_000_000_000), "3e9"),
            (Val::Int(1_230_000_000), "1.23e9"),
            (Val::Int(1_234_000_000), "1234000000"),
            (Val::Int(-5_000_000_000), "-5e9"),
            (Val::Float(1e100), "1e100"),
            (Val::Float(0.1), "0.1"),
            (Val::Float(f64::NEG_INFINITY), "-math.huge"),
        ] {
            assert_eq!(constant(&value), expected);
        }
        assert_eq!(quote(b"a\x001\x01b\"\n"), r#""a\0001\1b\"\n""#);
        assert_eq!(quote("\u{e9}\u{200b}".as_bytes()), "\"\u{e9}\\u{200B}\"");
        assert_eq!(quote(b"\xff"), r#""\255""#);
    }
}
