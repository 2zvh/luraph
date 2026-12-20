//! Arithmetic, and library functions called with known values.

use super::value::{Buf, Multi, Run, Stop, Val, number_text, unsupported, val_text};
use crate::lower::Op;
use unicode_normalization::UnicodeNormalization;

/// Integers as Luau prints them: no negative zero.
fn plain(value: f64) -> f64 {
    value + 0.0
}

/// The operand of arithmetic: numbers, and strings that hold one.
pub fn to_number(value: &Val) -> Option<f64> {
    match value {
        Val::Num(value) => Some(*value),
        Val::Str(text) => {
            let text = std::str::from_utf8(text).ok()?.trim();
            let (sign, digits) = match text.strip_prefix('-') {
                Some(rest) => (-1.0, rest),
                None => (1.0, text),
            };
            match digits
                .strip_prefix("0x")
                .or_else(|| digits.strip_prefix("0X"))
            {
                Some(hex) => Some(sign * i128::from_str_radix(hex, 16).ok()? as f64),
                None => text.parse().ok(),
            }
        }
        _ => None,
    }
}

pub fn arith(op: Op, a: f64, b: f64) -> f64 {
    plain(match op {
        Op::Add => a + b,
        Op::Sub => a - b,
        Op::Mul => a * b,
        Op::Div => a / b,
        Op::FloorDiv => (a / b).floor(),
        Op::Mod => {
            let rest = a % b;
            if rest != 0.0 && (rest < 0.0) != (b < 0.0) {
                rest + b
            } else {
                rest
            }
        }
        _ => a.powf(b),
    })
}

/// A number as bit32 and the buffer writers take it.
fn bits(value: f64) -> i128 {
    value as i128
}

/// `R[i]` of the integer kinds of buffer.read* and buffer.write*: size and
/// whether it has a sign; none for floats.
struct Layout {
    size: usize,
    signed: Option<bool>,
}

fn layout(kind: &str) -> Option<Layout> {
    let (signed, width) = match kind.split_at_checked(1)? {
        ("i", width) => (Some(true), width),
        ("u", width) => (Some(false), width),
        ("f", width @ ("32" | "64")) => (None, width),
        _ => return None,
    };
    let size = match width {
        "8" => 1,
        "16" => 2,
        "32" => 4,
        "64" if signed.is_none() => 8,
        _ => return None,
    };
    Some(Layout { size, signed })
}

impl Layout {
    fn decode(&self, bytes: &[u8]) -> f64 {
        let mut word = [0; 8];
        word[..bytes.len()].copy_from_slice(bytes);
        let raw = u64::from_le_bytes(word);
        let shift = 64 - 8 * self.size as u32;
        plain(match self.signed {
            Some(true) => (((raw << shift) as i64) >> shift) as f64,
            Some(false) => raw as f64,
            None if self.size == 4 => f32::from_bits(raw as u32).into(),
            None => f64::from_bits(raw),
        })
    }

    fn encode(&self, value: f64) -> Vec<u8> {
        let raw = match self.signed {
            Some(_) => bits(value) as u64,
            None if self.size == 4 => (value as f32).to_bits().into(),
            None => value.to_bits(),
        };
        raw.to_le_bytes()[..self.size].to_vec()
    }
}

/// The bytes a buffer function reads or writes.
pub enum Access {
    Read { at: usize, size: usize },
    Write { at: usize, bytes: Vec<u8> },
}

/// What a call of a buffer.read* or buffer.write* function accesses, if its
/// arguments after the buffer are known.
pub fn access(name: &str, args: &[Val], length: usize) -> Option<Run<Access>> {
    let offset = args.first()?.num()?;
    let check = |size: usize| {
        if offset < 0.0 || offset + size as f64 > length as f64 {
            return unsupported(format!(
                "{name} failed: offset {offset}..{} out of range {length}",
                offset + size as f64
            ));
        }
        Ok(offset as usize)
    };
    let name = name.strip_prefix("buffer.")?;
    if let Some(kind) = name.strip_prefix("read") {
        let size = match kind {
            "string" => args.get(1)?.num()? as usize,
            _ => layout(kind)?.size,
        };
        return Some(check(size).map(|at| Access::Read { at, size }));
    }
    let kind = name.strip_prefix("write")?;
    let bytes = match (kind, args.get(1)?) {
        ("string", Val::Str(text)) => {
            let count = args.get(2).and_then(Val::num);
            let count = count.map_or(text.len(), |count| count as usize);
            text.get(..count)?.to_vec()
        }
        (_, value) => layout(kind)?.encode(value.num()?),
    };
    Some(check(bytes.len()).map(|at| Access::Write { at, bytes }))
}

/// The value of a buffer.read* function that read `bytes`.
pub fn decode(name: &str, bytes: Vec<u8>) -> Val {
    match name.strip_prefix("buffer.read").and_then(layout) {
        Some(layout) => Val::Num(layout.decode(&bytes)),
        None => Val::Str(bytes.into()),
    }
}

pub const FUNCTIONS: [&str; 52] = [
    "string.byte",
    "string.sub",
    "string.len",
    "string.char",
    "string.rep",
    "utf8.nfdnormalize",
    "utf8.nfcnormalize",
    "math.floor",
    "math.ceil",
    "math.abs",
    "math.max",
    "math.min",
    "tonumber",
    "bit32.band",
    "bit32.bor",
    "bit32.bxor",
    "bit32.bnot",
    "bit32.lshift",
    "bit32.rshift",
    "bit32.arshift",
    "bit32.lrotate",
    "bit32.rrotate",
    "bit32.extract",
    "bit32.replace",
    "bit32.btest",
    "bit32.countlz",
    "bit32.countrz",
    "buffer.readi8",
    "buffer.writei8",
    "buffer.readu8",
    "buffer.writeu8",
    "buffer.readi16",
    "buffer.writei16",
    "buffer.readu16",
    "buffer.writeu16",
    "buffer.readi32",
    "buffer.writei32",
    "buffer.readu32",
    "buffer.writeu32",
    "buffer.readf32",
    "buffer.writef32",
    "buffer.readf64",
    "buffer.writef64",
    "buffer.len",
    "buffer.tostring",
    "buffer.fromstring",
    "buffer.create",
    "buffer.readstring",
    "table.pack",
    "table.unpack",
    "table.move",
    "table.create",
];

/// Whether `call` knows the function.
pub fn is_known(name: &str) -> bool {
    !name.starts_with("table.") && FUNCTIONS.contains(&name)
}

struct Args<'a> {
    name: &'a str,
    values: &'a [Val],
}

impl Args<'_> {
    fn fail<T>(&self, reason: &str) -> Run<T> {
        unsupported(format!("{} failed: {reason}", self.name))
    }

    fn number(&self, index: usize) -> Run<f64> {
        let value = self.values.get(index).and_then(to_number);
        match value {
            Some(value) => Ok(value),
            None => self.fail("a number is missing"),
        }
    }

    fn int(&self, index: usize) -> Run<i64> {
        Ok(self.number(index)? as i64)
    }

    fn or(&self, index: usize, default: i64) -> Run<i64> {
        match self.values.get(index) {
            None | Some(Val::Nil) => Ok(default),
            Some(_) => self.int(index),
        }
    }

    fn u32(&self, index: usize) -> Run<u32> {
        let value = self.number(index)?;
        if !value.is_finite() {
            return self.fail("not an integer");
        }
        Ok(bits(value) as u32)
    }

    fn text(&self, index: usize) -> Run<Vec<u8>> {
        match self.values.get(index) {
            Some(Val::Str(text)) => Ok(text.to_vec()),
            Some(Val::Num(value)) => Ok(number_text(*value).into_bytes()),
            _ => self.fail("a string is missing"),
        }
    }

    fn fold(&self, start: u32, join: fn(u32, u32) -> u32) -> Run<u32> {
        (0..self.values.len()).try_fold(start, |value, index| Ok(join(value, self.u32(index)?)))
    }

    /// The position and the mask of a bit field.
    fn field(&self, index: usize) -> Run<(u32, u32)> {
        let (at, width) = (self.int(index)?, self.or(index + 1, 1)?);
        if at < 0 || width < 1 || at + width > 32 {
            return self.fail("no such bits");
        }
        Ok((at as u32, u32::MAX >> (32 - width)))
    }
}

fn shift(value: u32, left: i64) -> u32 {
    match left {
        0..=31 => value << left,
        -31..=-1 => value >> -left,
        _ => 0,
    }
}

/// The text between two positions, which count from the end when negative.
fn slice(text: &[u8], from: i64, to: i64) -> &[u8] {
    let length = text.len() as i64;
    let place = |at: i64| if at < 0 { at + length + 1 } else { at };
    let (from, to) = (place(from).max(1), place(to).min(length));
    if from > to {
        return &[];
    }
    &text[from as usize - 1..to as usize]
}

pub fn call(name: &str, values: &[Val]) -> Run<Multi> {
    let args = Args { name, values };
    if let Some(Val::Buf(buf)) = values.first() {
        let length = buf.data.borrow().len();
        match access(name, &values[1..], length).transpose()? {
            Some(Access::Read { at, size }) => {
                let bytes = buf.data.borrow()[at..at + size].to_vec();
                return Ok(Multi::new(vec![decode(name, bytes)]));
            }
            Some(Access::Write { at, bytes }) => {
                buf.data.borrow_mut()[at..at + bytes.len()].copy_from_slice(&bytes);
                return Ok(Multi::new(vec![Val::Nil]));
            }
            None => {}
        }
    }
    let value = match name {
        "string.byte" => {
            let text = args.text(0)?;
            let from = args.or(1, 1)?;
            let bytes = slice(&text, from, args.or(2, from)?);
            return Ok(Multi::new(
                bytes.iter().map(|&byte| Val::Num(byte.into())).collect(),
            ));
        }
        "string.sub" => {
            let text = args.text(0)?;
            Val::Str(slice(&text, args.or(1, 1)?, args.or(2, -1)?).into())
        }
        "string.len" => Val::Num(args.text(0)?.len() as f64),
        "string.char" => {
            let bytes: Result<Vec<u8>, Stop> = (0..values.len())
                .map(|index| match u8::try_from(args.int(index)?) {
                    Ok(byte) => Ok(byte),
                    Err(_) => args.fail("not a byte"),
                })
                .collect();
            Val::Str(bytes?.into())
        }
        "string.rep" => {
            let (text, count) = (args.text(0)?, args.int(1)?.max(0) as usize);
            let between = if values.len() > 2 {
                args.text(2)?
            } else {
                Vec::new()
            };
            if (text.len() + between.len()).saturating_mul(count) > 1 << 28 {
                return args.fail("the result is too long");
            }
            Val::Str(vec![text; count].join(&between[..]).into())
        }
        "utf8.nfdnormalize" | "utf8.nfcnormalize" => {
            let text = args.text(0)?;
            let Ok(text) = std::str::from_utf8(&text) else {
                return args.fail("not UTF-8 text");
            };
            let text: String = if name == "utf8.nfdnormalize" {
                text.nfd().collect()
            } else {
                text.nfc().collect()
            };
            Val::Str(text.into_bytes().into())
        }
        "math.floor" => Val::Num(plain(args.number(0)?.floor())),
        "math.ceil" => Val::Num(plain(args.number(0)?.ceil())),
        "math.abs" => Val::Num(args.number(0)?.abs()),
        "math.max" | "math.min" => {
            let mut found = args.number(0)?;
            for index in 1..values.len() {
                let value = args.number(index)?;
                let better = if name == "math.max" {
                    value > found
                } else {
                    value < found
                };
                if better {
                    found = value;
                }
            }
            Val::Num(found)
        }
        "tonumber" => {
            let value = match values.get(1) {
                None | Some(Val::Nil) => values.first().and_then(to_number),
                Some(_) => {
                    let (text, base) = (args.text(0)?, args.int(1)?);
                    let text = String::from_utf8_lossy(&text).trim().to_lowercase();
                    if !(2..=36).contains(&base) {
                        return args.fail("no such base");
                    }
                    let digits = text.strip_prefix("0x").filter(|_| base == 16);
                    i64::from_str_radix(digits.unwrap_or(&text), base as u32)
                        .ok()
                        .map(|value| value as f64)
                }
            };
            value.map_or(Val::Nil, |value| Val::Num(plain(value)))
        }
        "bit32.btest" => Val::Bool(args.fold(u32::MAX, |a, b| a & b)? != 0),
        "buffer.len" | "buffer.tostring" => {
            let Some(Val::Buf(buf)) = values.first() else {
                return args.fail("a buffer is missing");
            };
            let data = buf.data.borrow();
            if name == "buffer.len" {
                Val::Num(data.len() as f64)
            } else {
                Val::Str(data[..].into())
            }
        }
        "buffer.fromstring" => Val::Buf(Buf::new(args.text(0)?)),
        "buffer.create" => match args.int(0)? {
            size @ 0..=0x4000_0000 => Val::Buf(Buf::new(vec![0; size as usize])),
            _ => return args.fail("no such size"),
        },
        _ => Val::Num(f64::from(bitwise(name, &args)?)),
    };
    Ok(Multi::new(vec![value]))
}

fn bitwise(name: &str, args: &Args<'_>) -> Run<u32> {
    Ok(match name {
        "bit32.band" => args.fold(u32::MAX, |a, b| a & b)?,
        "bit32.bor" => args.fold(0, |a, b| a | b)?,
        "bit32.bxor" => args.fold(0, |a, b| a ^ b)?,
        "bit32.bnot" => !args.u32(0)?,
        "bit32.lshift" => shift(args.u32(0)?, args.int(1)?),
        "bit32.rshift" => shift(args.u32(0)?, -args.int(1)?),
        "bit32.arshift" => {
            let (value, count) = (args.u32(0)?, args.int(1)?);
            if count >= 0 {
                (value as i32 >> count.min(31)) as u32
            } else {
                shift(value, -count)
            }
        }
        "bit32.lrotate" => args.u32(0)?.rotate_left(args.int(1)?.rem_euclid(32) as u32),
        "bit32.rrotate" => args
            .u32(0)?
            .rotate_right(args.int(1)?.rem_euclid(32) as u32),
        "bit32.extract" => {
            let (at, mask) = args.field(1)?;
            args.u32(0)? >> at & mask
        }
        "bit32.replace" => {
            let (at, mask) = args.field(2)?;
            args.u32(0)? & !(mask << at) | (args.u32(1)? & mask) << at
        }
        "bit32.countlz" => args.u32(0)?.leading_zeros(),
        "bit32.countrz" => args.u32(0)?.trailing_zeros(),
        _ => {
            let values: Vec<_> = args.values.iter().map(val_text).collect();
            return args.fail(&values.join(", "));
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn numbers(name: &str, args: &[f64]) -> Vec<f64> {
        let args: Vec<_> = args.iter().copied().map(Val::Num).collect();
        let found = call(name, &args).unwrap().items;
        found.iter().map(|value| value.num().unwrap()).collect()
    }

    #[test]
    fn computes_like_luau() {
        assert_eq!(arith(Op::Mod, -7.0, 3.0), 2.0);
        assert_eq!(arith(Op::Mod, 7.0, -3.0), -2.0);
        assert_eq!(arith(Op::FloorDiv, -7.0, 2.0), -4.0);
        assert!(arith(Op::Mul, -1.0, 0.0).is_sign_positive());
        assert_eq!(numbers("bit32.band", &[-1.0, 4294967301.0]), [5.0]);
        assert_eq!(
            numbers("bit32.arshift", &[2147483648.0, 4.0]),
            [4160749568.0]
        );
        assert_eq!(numbers("bit32.lshift", &[1.0, 32.0]), [0.0]);
        assert_eq!(numbers("bit32.lrotate", &[3.0, -1.0]), [2147483649.0]);
        assert_eq!(
            numbers("bit32.extract", &[0xabcd as f64, 4.0, 8.0]),
            [188.0]
        );
        assert_eq!(numbers("bit32.replace", &[255.0, 0.0, 4.0, 4.0]), [15.0]);
        assert_eq!(numbers("bit32.countlz", &[0.0]), [32.0]);
        assert!(call("bit32.extract", &[Val::Num(1.0), Val::Num(32.0)]).is_err());
    }

    #[test]
    fn cuts_strings_and_reads_numbers() {
        let text = Val::str("hello");
        let sub = |from, to| {
            let args = [text.clone(), Val::Num(from), Val::Num(to)];
            let Val::Str(cut) = call("string.sub", &args).unwrap().first() else {
                panic!()
            };
            String::from_utf8(cut.to_vec()).unwrap()
        };
        assert_eq!(sub(2.0, -2.0), "ell");
        assert_eq!(sub(-3.0, 99.0), "llo");
        assert_eq!(sub(4.0, 2.0), "");
        assert_eq!(to_number(&Val::str(" 0x1F ")), Some(31.0));
        assert_eq!(to_number(&Val::str("1e3")), Some(1000.0));
        assert_eq!(to_number(&Val::str("x")), None);
        let args = [Val::str("ff"), Val::Num(16.0)];
        assert_eq!(call("tonumber", &args).unwrap().first().num(), Some(255.0));
    }

    #[test]
    fn accesses_buffers() {
        let buf = Val::Buf(Buf::new(vec![0; 8]));
        let write = |name: &str, value: f64| {
            call(name, &[buf.clone(), Val::Num(1.0), Val::Num(value)]).unwrap();
        };
        let read = |name: &str| {
            let found = call(name, &[buf.clone(), Val::Num(1.0)]).unwrap();
            found.first().num().unwrap()
        };
        write("buffer.writei16", -2.0);
        assert_eq!(read("buffer.readu16"), 65534.0);
        assert_eq!(read("buffer.readi8"), -2.0);
        write("buffer.writef32", 0.5);
        assert_eq!(read("buffer.readf32"), 0.5);
        let last = [buf.clone(), Val::Num(5.0)];
        assert!(call("buffer.readu32", &last).is_err());
    }
}
