//! Arithmetic and bit32 calls on constants: Luraph builds numbers from long
//! chains of them.

use super::ir::*;
use super::simplify::{self, Map};
use std::rc::Rc;

/// Integers from here on are not exact as Luau numbers.
const EXACT: i64 = 1 << 53;

pub fn any(expr: &E) -> bool {
    simplify::any(expr, &mut |found| {
        found.expr().is_some_and(|expr| node(expr).is_some())
    })
}

/// Folds bottom-up; an expression without constants to fold stays the same.
pub fn expr(expr: &E) -> E {
    struct Children;
    impl Map for Children {
        fn expr(&mut self, child: &E) -> Option<E> {
            match &**child {
                Expr::Bin(..)
                | Expr::Call(..)
                | Expr::Index(..)
                | Expr::Un(..)
                | Expr::Table(..) => Some(fold(child)),
                _ => None,
            }
        }
    }
    fn fold(expr: &E) -> E {
        let new = simplify::map_children(expr, &mut Children);
        node(&new).unwrap_or(new)
    }
    if any(expr) {
        fold(expr)
    } else {
        Rc::clone(expr)
    }
}

/// One folding step on an expression whose operands are folded.
pub fn node(expr: &E) -> Option<E> {
    let value = match &**expr {
        Expr::Bin(op, a, b) => arith(*op, a.constant()?, b.constant()?)?,
        Expr::Call(function, Multi { items, tail: None }) if !items.is_empty() => {
            let Expr::Global(name) = &**function else {
                return None;
            };
            let name = name.strip_prefix("bit32.")?;
            let args = items
                .iter()
                .map(|item| integer(item.constant()?))
                .collect::<Option<Vec<_>>>()?;
            bit32(name, &args)?
        }
        Expr::Index(object, key) => {
            let (Expr::Call(function, Multi { items, tail: None }), Expr::Const(Val::Int(index))) =
                (&**object, &**key)
            else {
                return None;
            };
            if !function.is_global("table.pack")
                || items.iter().any(|item| item.constant().is_none())
            {
                return None;
            }
            let item = usize::try_from(index - 1).ok().and_then(|at| items.get(at));
            return Some(item.map_or_else(nil, Rc::clone));
        }
        _ => return None,
    };
    Some(Rc::new(Expr::Const(value)))
}

fn exact(value: i128) -> Option<Val> {
    (value.abs() < i128::from(EXACT)).then_some(Val::Int(value as i64))
}

fn float(value: f64) -> Option<Val> {
    if !value.is_finite() {
        None
    } else if value.fract() == 0.0 && value.abs() < 9_223_372_036_854_775_808.0 {
        exact(value as i128)
    } else {
        Some(Val::Float(value))
    }
}

fn arith(op: Op, a: &Val, b: &Val) -> Option<Val> {
    let (x, y) = (a.number()?, b.number()?);
    for value in [a, b] {
        if matches!(value, Val::Int(value) if value.abs() >= EXACT) {
            return None;
        }
    }
    let ints = match (a, b) {
        (Val::Int(a), Val::Int(b)) => Some((i128::from(*a), i128::from(*b))),
        _ => None,
    };
    match (op, ints) {
        (Op::Add, Some((a, b))) => exact(a + b),
        (Op::Sub, Some((a, b))) => exact(a - b),
        (Op::Mul, Some((a, b))) => exact(a * b),
        (Op::Add, None) => float(x + y),
        (Op::Sub, None) => float(x - y),
        (Op::Mul, None) => float(x * y),
        (Op::Div | Op::FloorDiv | Op::Mod, _) if y == 0.0 => None,
        (Op::Div, _) => float(x / y),
        (Op::FloorDiv, Some((a, b))) => {
            let quotient = a / b;
            exact(if a % b != 0 && (a < 0) != (b < 0) {
                quotient - 1
            } else {
                quotient
            })
        }
        (Op::FloorDiv, None) => {
            let quotient = (x / y).floor();
            (quotient.abs() < EXACT as f64).then_some(Val::Int(quotient as i64))
        }
        (Op::Mod, Some((a, b))) => {
            let rest = a % b;
            exact(if rest != 0 && (rest < 0) != (b < 0) {
                rest + b
            } else {
                rest
            })
        }
        (Op::Mod, None) => {
            let rest = x % y;
            float(if rest != 0.0 && (rest < 0.0) != (y < 0.0) {
                rest + y
            } else {
                rest
            })
        }
        (Op::Pow, _) => float(x.powf(y)),
        _ => None,
    }
}

fn integer(value: &Val) -> Option<i64> {
    let number = value.number()?;
    (number.fract() == 0.0 && number.abs() < EXACT as f64).then_some(number as i64)
}

fn bit32(name: &str, args: &[i64]) -> Option<Val> {
    fn shift(x: u32, left: i64) -> u32 {
        match left {
            0..32 => x << left,
            -31..0 => x >> -left,
            _ => 0,
        }
    }
    fn mask(width: i64) -> Option<u64> {
        Some((1 << u64::try_from(width).ok()?.min(32)) - 1)
    }
    // Two's complement of the low 32 bits, as Luau converts arguments.
    let low = |at: usize| args.get(at).map(|&value| value as u32);
    let x = low(0)?;
    let value = match (name, args) {
        ("band", _) => args.iter().fold(u32::MAX, |all, &value| all & value as u32),
        ("bor", _) => args.iter().fold(0, |all, &value| all | value as u32),
        ("bxor", _) => args.iter().fold(0, |all, &value| all ^ value as u32),
        ("btest", _) => {
            let all = args.iter().fold(u32::MAX, |all, &value| all & value as u32);
            return Some(Val::Bool(all != 0));
        }
        ("bnot", [_]) => !x,
        ("countlz", [_]) => x.leading_zeros(),
        ("countrz", [_]) => x.trailing_zeros(),
        ("lshift", &[_, by]) => shift(x, by),
        ("rshift", &[_, by]) => shift(x, -by),
        ("arshift", &[_, by]) if by >= 0 => (x as i32 >> by.min(31)) as u32,
        ("arshift", &[_, by]) => shift(x, -by),
        ("lrotate", &[_, by]) => x.rotate_left(by.rem_euclid(32) as u32),
        ("rrotate", &[_, by]) => x.rotate_right(by.rem_euclid(32) as u32),
        ("extract", &[_, field]) => return extract(x, field, mask(1)?),
        ("extract", &[_, field, width]) => return extract(x, field, mask(width)?),
        ("replace", &[_, _, field]) => return replace(x, low(1)?, field, mask(1)?),
        ("replace", &[_, _, field, width]) => return replace(x, low(1)?, field, mask(width)?),
        _ => return None,
    };
    Some(Val::Int(value.into()))
}

fn extract(x: u32, field: i64, mask: u64) -> Option<Val> {
    let field = u32::try_from(field).ok()?.min(32);
    Some(Val::Int(((u64::from(x) >> field) & mask) as i64))
}

fn replace(x: u32, value: u32, field: i64, mask: u64) -> Option<Val> {
    let field = u32::try_from(field).ok()?.min(32);
    let mask = mask << field;
    let bits = u64::from(x) & !mask | (u64::from(value) << field) & mask;
    Some(Val::Int(i64::from(bits as u32)))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn call(name: &str, args: &[i64]) -> Option<i64> {
        match bit32(name, args)? {
            Val::Int(value) => Some(value),
            _ => None,
        }
    }

    #[test]
    fn bit32_matches_luau() {
        assert_eq!(call("bxor", &[-1, 0xF0]), Some(0xFFFF_FF0F));
        assert_eq!(call("lshift", &[1, 32]), Some(0));
        assert_eq!(call("rshift", &[1, -4]), Some(16));
        assert_eq!(call("arshift", &[0x8000_0000, 40]), Some(0xFFFF_FFFF));
        assert_eq!(call("rrotate", &[1, 1]), Some(0x8000_0000));
        assert_eq!(call("extract", &[0xABCD, 4, 8]), Some(0xBC));
        assert_eq!(call("replace", &[0xFFFF_FFFF, 0, 28, 4]), Some(0x0FFF_FFFF));
        assert_eq!(call("countrz", &[0]), Some(32));
        assert_eq!(call("bnot", &[1, 2]), None);
    }

    #[test]
    fn arithmetic_matches_luau() {
        let int = Val::Int;
        let same = |op, a: Val, b: Val, expected: Option<Val>| match (arith(op, &a, &b), expected) {
            (Some(value), Some(expected)) => {
                assert!(value.identical(&expected), "{op:?} {value:?}")
            }
            (value, expected) => assert!(value.is_none() && expected.is_none(), "{op:?}"),
        };
        same(Op::Mod, int(-5), int(3), Some(int(1)));
        same(Op::Mod, Val::Float(5.5), int(-2), Some(Val::Float(-0.5)));
        same(Op::FloorDiv, int(-7), int(2), Some(int(-4)));
        same(Op::Div, int(6), int(3), Some(int(2)));
        same(Op::Div, int(1), int(0), None);
        same(Op::Mul, int(EXACT - 1), int(4), None);
        same(Op::Pow, int(2), int(10), Some(int(1024)));
        same(Op::Add, Val::Float(0.5), Val::Float(0.5), Some(int(1)));
    }
}
