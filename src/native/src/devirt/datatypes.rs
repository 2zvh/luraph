//! Pure functions of Roblox datatypes with known arguments. Scripts hide
//! constants behind them: points on a Path2D, numbers of a seeded Random.

use super::builtins;
use super::facts::{Data, Dict, Kind};
use super::value::{Key, Val, text_key};
use std::rc::Rc;

fn round(value: f64) -> f64 {
    f64::from(value as f32)
}

fn number(args: &[Data], index: usize) -> Option<f64> {
    match args.get(index) {
        None => Some(0.0),
        Some(data) => data.num(),
    }
}

fn dict(kind: Kind, fields: &[(&str, Data)]) -> Data {
    let mut made = Dict::new(Some(kind));
    for (name, value) in fields {
        made.items.insert(text_key(name), value.clone());
    }
    Data::Dict(Rc::new(made))
}

fn num(value: f64) -> Data {
    Data::Val(Val::Num(value + 0.0))
}

fn udim(scale: f64, offset: f64) -> Data {
    dict(
        Kind::UDim,
        &[
            ("Scale", num(round(scale))),
            ("Offset", num(offset.round())),
        ],
    )
}

fn udim2(x: Data, y: Data) -> Data {
    let fields = [
        ("X", x.clone()),
        ("Y", y.clone()),
        ("Width", x),
        ("Height", y),
    ];
    dict(Kind::UDim2, &fields)
}

fn vector2(x: f64, y: f64) -> Data {
    let (x, y) = (round(x), round(y));
    let fields = [
        ("X", num(x)),
        ("Y", num(y)),
        ("x", num(x)),
        ("y", num(y)),
        ("Magnitude", num(x.hypot(y))),
    ];
    dict(Kind::Vector2, &fields)
}

fn zero() -> Data {
    udim2(udim(0.0, 0.0), udim(0.0, 0.0))
}

fn field(data: &Data, name: &str) -> Option<Data> {
    data.dict()?.items.get(&text_key(name)).cloned()
}

fn axis(data: &Data, name: &str) -> Option<(f64, f64)> {
    let axis = field(data, name)?;
    Some((
        field(&axis, "Scale")?.num()?,
        field(&axis, "Offset")?.num()?,
    ))
}

/// One curve of a path: its polynomial, without the start added.
struct Curve {
    points: usize,
    start: [f64; 2],
    a: [f64; 2],
    b: [f64; 2],
    c: [f64; 2],
    length: f64,
}

type Pair = [f64; 2];

fn each(f: impl Fn(usize) -> f64) -> Pair {
    [f(0), f(1)]
}

impl Curve {
    fn new(p: &[Pair]) -> Self {
        let zero = [0.0; 2];
        let (a, b, c) = match p {
            [p0, p1] => (each(|i| round(p1[i] - p0[i])), zero, zero),
            [p0, p1, p2] => (
                each(|i| round(round(p1[i] - p0[i]) * 2.0)),
                each(|i| round(round(p0[i] - round(p1[i] * 2.0)) + p2[i])),
                zero,
            ),
            _ => (
                each(|i| round(round(p[1][i] - p[0][i]) * 3.0)),
                each(|i| {
                    let part = round(p[0][i] - round(p[1][i] * 2.0));
                    round(round(part + p[2][i]) * 3.0)
                }),
                each(|i| {
                    let part = round(round(p[3][i] - p[0][i]) + round(p[1][i] * 3.0));
                    round(part - round(p[2][i] * 3.0))
                }),
            ),
        };
        let mut curve = Self {
            points: p.len(),
            start: p[0],
            a,
            b,
            c,
            length: 0.0,
        };
        let (from, to) = (curve.offset(0.0), curve.offset(1.0));
        curve.length = curve.measure([0.0, 1.0], from, to, 0);
        curve
    }

    fn offset(&self, u: f64) -> Pair {
        each(|i| match self.points {
            2 => round(self.a[i] * u),
            3 => round(round(self.a[i] + round(self.b[i] * u)) * u),
            _ => {
                let inner = round(self.b[i] + round(self.c[i] * u));
                round(round(self.a[i] + round(inner * u)) * u)
            }
        })
    }

    fn position(&self, u: f64) -> Pair {
        let offset = self.offset(u);
        each(|i| round(self.start[i] + offset[i]))
    }

    fn tangent(&self, u: f64) -> Pair {
        each(|i| match self.points {
            2 => self.a[i],
            3 => round(self.a[i] + round(self.b[i] * round(u * 2.0))),
            _ => {
                let inner = round(round(self.b[i] * 2.0) + round(self.c[i] * round(3.0 * u)));
                round(self.a[i] + round(u * inner))
            }
        })
    }

    fn measure(&self, span: Pair, from: Pair, to: Pair, depth: u32) -> f64 {
        let middle = round(round(span[0] + span[1]) * 0.5);
        let at = self.offset(middle);
        let straight = distance(from, to);
        let bent = round(distance(from, at) + distance(at, to));
        if depth >= 30 || round(bent - straight) < round(1e-5) {
            return bent;
        }
        let left = self.measure([span[0], middle], from, at, depth + 1);
        let right = self.measure([middle, span[1]], at, to, depth + 1);
        round(left + right)
    }

    /// The parameter after an arc length, by Runge-Kutta in 32 steps.
    fn parameter(&self, arc: f64) -> f64 {
        let second = each(|i| round(self.b[i] * 2.0));
        let third = each(|i| round(self.c[i] * 3.0));
        let speed = |u: f64| {
            let [x, y] = each(|i| {
                let inner = if self.points == 3 {
                    round(second[i] * u)
                } else {
                    round(u * round(second[i] + round(u * third[i])))
                };
                round(self.a[i] + inner)
            });
            round(round(round(x * x) + round(y * y)).sqrt())
        };
        let h = round(arc / 32.0);
        let sixth = round(1.0 / 6.0);
        let mut u = 0.0;
        for _ in 0..32 {
            let k1 = round(h / speed(u));
            let k2 = round(h / speed(round(u + round(k1 * 0.5))));
            let k3 = round(h / speed(round(u + round(k2 * 0.5))));
            let k4 = round(h / speed(round(u + k3)));
            let sum = round(round(k1 + round(2.0 * round(k2 + k3))) + k4);
            u = round(u + round(sum * sixth));
        }
        u
    }
}

fn distance(a: Pair, b: Pair) -> f64 {
    let [x, y] = each(|i| round(b[i] - a[i]));
    round(round(round(x * x) + round(y * y)).sqrt())
}

struct Path {
    curves: Vec<Curve>,
    size: Pair,
}

impl Path {
    fn new(path: &Data) -> Option<Self> {
        let size = field(&field(path, "Parent")?, "Size")?;
        let (x, y) = (axis(&size, "X")?, axis(&size, "Y")?);
        if x.0 != 0.0 || y.0 != 0.0 {
            return None;
        }
        let size = [x.1, y.1];
        let points = field(path, "_pts")?;
        let points = points.dict()?;
        let resolve = |point: &Data, name: &str| -> Option<Pair> {
            let place = field(point, name)?;
            let (x, y) = (axis(&place, "X")?, axis(&place, "Y")?);
            Some([
                round(round(x.0 * size[0]) + x.1),
                round(round(y.0 * size[1]) + y.1),
            ])
        };
        let mut resolved = Vec::new();
        for index in 1.. {
            let Some(point) = points.items.get(&Key::Int(index)) else {
                break;
            };
            if point.dict()?.kind != Some(Kind::ControlPoint) {
                return None;
            }
            resolved.push([
                resolve(point, "Position")?,
                resolve(point, "LeftTangent")?,
                resolve(point, "RightTangent")?,
            ]);
        }
        if resolved.len() < 2 {
            return None;
        }
        let add = |a: Pair, b: Pair| each(|i| round(a[i] + b[i]));
        let curves = resolved.windows(2).map(|pair| {
            let ([from, _, right], [to, left, _]) = (pair[0], pair[1]);
            let mut points = vec![from];
            if right != [0.0; 2] {
                points.push(add(from, right));
            }
            if left != [0.0; 2] {
                points.push(add(to, left));
            }
            points.push(to);
            Curve::new(&points)
        });
        Some(Self {
            curves: curves.collect(),
            size,
        })
    }

    fn length(&self) -> f64 {
        self.curves
            .iter()
            .fold(0.0, |sum, curve| round(sum + curve.length))
    }

    fn locate(&self, at: f64, by_arc: bool) -> (&Curve, f64) {
        let at = round(at).clamp(0.0, 1.0);
        if !by_arc {
            let count = self.curves.len();
            let place = round(at * count as f64);
            let index = (place.floor() as usize).min(count - 1);
            return (&self.curves[index], round(place - index as f64));
        }
        let mut arc = round(at * self.length());
        for curve in &self.curves {
            if arc <= curve.length {
                let u = if curve.points == 2 {
                    round(arc / curve.length)
                } else {
                    curve.parameter(arc)
                };
                return (curve, u);
            }
            arc = round(arc - curve.length);
        }
        (&self.curves[0], 0.0)
    }
}

const MULTIPLIER: u64 = 6_364_136_223_846_793_005;

/// The next 32 bits of a Random, a PCG generator.
fn next_word(state: &mut u64) -> u64 {
    let old = *state;
    *state = old.wrapping_mul(MULTIPLIER).wrapping_add(105);
    let shifted = (((old >> 18) ^ old) >> 27) as u32;
    shifted.rotate_right((old >> 59) as u32).into()
}

fn random(seed: f64) -> Data {
    let start = if seed.is_nan() {
        1 << 63
    } else if seed.abs() < 9_007_199_254_740_992.0 {
        seed.floor() as i64 as u64
    } else {
        0
    };
    let mut made = Dict::new(Some(Kind::Random));
    let state = start.wrapping_add(105).wrapping_mul(MULTIPLIER);
    made.state = state.wrapping_add(105);
    Data::Dict(Rc::new(made))
}

/// A number of a Random, and its state afterwards.
pub fn next_random(name: &str, args: &[Data]) -> Option<(Rc<Dict>, Data)> {
    let mut next = Dict::clone(args.first()?.dict()?);
    if next.kind != Some(Kind::Random) {
        return None;
    }
    let state = &mut next.state;
    let value = if name == "Random.NextNumber" {
        let (low, high) = (next_word(state) as f64, next_word(state) as f64);
        let unit = high / 4_294_967_296.0 + low / 18_446_744_073_709_551_616.0;
        match (args.get(1), args.get(2)) {
            (Some(a), Some(b)) => {
                let (a, b) = (a.num()?, b.num()?);
                a.min(b) + (a.max(b) - a.min(b)) * unit
            }
            _ => unit,
        }
    } else {
        let (a, b) = (args.get(1)?.num()?.floor(), args.get(2)?.num()?.floor());
        let (low, high) = (a.min(b) as i128, a.max(b) as i128);
        let span = high - low + 1;
        let offset = if span <= 4_294_967_294 {
            (i128::from(next_word(state)) * span) >> 32
        } else {
            let word = next_word(state) | next_word(state) << 32;
            ((u128::from(word) * u128::from(span as u64)) >> 64) as i128
        };
        (low + offset) as f64
    };
    Some((Rc::new(next), num(value)))
}

/// Whether the result of a function depends on its arguments alone.
pub fn is_pure(name: &str) -> bool {
    builtins::is_known(name)
        || matches!(
            name,
            "type"
                | "typeof"
                | "UDim.new"
                | "UDim2.new"
                | "UDim2.fromScale"
                | "UDim2.fromOffset"
                | "Vector2.new"
                | "Path2DControlPoint.new"
                | "Instance.new"
                | "Path2D.GetLength"
                | "Path2D.GetPositionOnCurve"
                | "Path2D.GetPositionOnCurveArcLength"
                | "Path2D.GetTangentOnCurve"
                | "Path2D.GetTangentOnCurveArcLength"
                | "Random.new"
                | "Random.Clone"
        )
}

fn type_name(value: &Data) -> Option<&'static str> {
    Some(match value {
        Data::Dict(_) | Data::Val(Val::Table(_)) => "table",
        Data::Val(Val::Nil) => "nil",
        Data::Val(Val::Bool(_)) => "boolean",
        Data::Val(Val::Num(_)) => "number",
        Data::Val(Val::Str(_)) => "string",
        _ => return None,
    })
}

/// The results of a pure function, if it can be computed.
pub fn call(name: &str, args: &[Data]) -> Option<Vec<Data>> {
    if builtins::is_known(name) {
        let values: Option<Vec<_>> = args.iter().map(|data| data.val().cloned()).collect();
        let found = builtins::call(name, &values?).ok()?;
        return Some(found.items.into_iter().map(Data::Val).collect());
    }
    let first = args.first();
    let curve = |by_arc: bool| {
        let path = Path::new(first?)?;
        let (curve, u) = path.locate(args.get(1)?.num()?, by_arc);
        Some((curve.position(u), curve.tangent(u), path.size))
    };
    let place = |by_arc: bool| {
        let (at, _, size) = curve(by_arc)?;
        Some(udim2(
            udim(round(at[0] / size[0]), 0.0),
            udim(round(at[1] / size[1]), 0.0),
        ))
    };
    let direction = |by_arc: bool| curve(by_arc).map(|(_, [x, y], _)| vector2(x, y));
    let dict_or_zero = |index: usize| match args.get(index) {
        Some(data @ Data::Dict(_)) => data.clone(),
        _ => zero(),
    };
    Some(vec![match name {
        "type" | "typeof" => {
            let value = first?;
            let kind = value.dict().and_then(|dict| dict.kind);
            let name = match kind {
                Some(kind) if name == "typeof" => kind.name(),
                _ => type_name(value)?,
            };
            Data::Val(Val::str(name))
        }
        "UDim.new" => udim(number(args, 0)?, number(args, 1)?),
        "UDim2.new" => {
            let is_udim = |data: &Data| data.dict().is_some_and(|d| d.kind == Some(Kind::UDim));
            match first {
                Some(x) if is_udim(x) => {
                    let y = args.get(1).filter(|data| is_udim(data)).cloned();
                    udim2(x.clone(), y.unwrap_or_else(|| udim(0.0, 0.0)))
                }
                _ => udim2(
                    udim(number(args, 0)?, number(args, 1)?),
                    udim(number(args, 2)?, number(args, 3)?),
                ),
            }
        }
        "UDim2.fromScale" => udim2(udim(number(args, 0)?, 0.0), udim(number(args, 1)?, 0.0)),
        "UDim2.fromOffset" => udim2(udim(0.0, number(args, 0)?), udim(0.0, number(args, 1)?)),
        "Vector2.new" => vector2(number(args, 0)?, number(args, 1)?),
        "Path2DControlPoint.new" => dict(
            Kind::ControlPoint,
            &[
                ("Position", dict_or_zero(0)),
                ("LeftTangent", dict_or_zero(1)),
                ("RightTangent", dict_or_zero(2)),
            ],
        ),
        "Instance.new" => dict(
            Kind::Instance,
            &[
                ("ClassName", first?.clone()),
                (
                    "Parent",
                    args.get(1).cloned().unwrap_or(Data::Val(Val::Nil)),
                ),
                ("Size", zero()),
                ("Position", zero()),
            ],
        ),
        "Path2D.GetLength" => num(Path::new(first?)?.length()),
        "Path2D.GetPositionOnCurve" => place(false)?,
        "Path2D.GetPositionOnCurveArcLength" => place(true)?,
        "Path2D.GetTangentOnCurve" => direction(false)?,
        "Path2D.GetTangentOnCurveArcLength" => direction(true)?,
        "Random.new" => random(number(args, 0)?),
        "Random.Clone" => {
            let random = first?.dict()?;
            if random.kind != Some(Kind::Random) {
                return None;
            }
            Data::Dict(Rc::new(Dict::clone(random)))
        }
        _ => return None,
    }])
}

#[cfg(test)]
mod tests {
    use super::*;

    fn n(value: f64) -> Data {
        Data::Val(Val::Num(value))
    }

    #[test]
    fn follows_a_seeded_random() {
        // Random.new(42):NextInteger(1, 100), twice, then NextNumber().
        let mut state = call("Random.new", &[n(42.0)]).unwrap().remove(0);
        let mut seen = Vec::new();
        for _ in 0..2 {
            let args = [state.clone(), n(1.0), n(100.0)];
            let (next, value) = next_random("Random.NextInteger", &args).unwrap();
            state = Data::Dict(next);
            seen.push(value.num().unwrap());
        }
        assert!(seen.iter().all(|value| (1.0..=100.0).contains(value)));
        let (_, value) = next_random("Random.NextNumber", &[state]).unwrap();
        assert!((0.0..1.0).contains(&value.num().unwrap()));
    }

    #[test]
    fn measures_a_straight_path() {
        let size = call("UDim2.fromOffset", &[n(100.0), n(100.0)])
            .unwrap()
            .remove(0);
        let mut parent = Dict::new(Some(Kind::Instance));
        parent.items.insert(text_key("Size"), size);
        let point = |x: f64, y: f64| {
            let place = call("UDim2.fromOffset", &[n(x), n(y)]).unwrap();
            call("Path2DControlPoint.new", &place).unwrap().remove(0)
        };
        let mut points = Dict::new(None);
        points.items.insert(Key::Int(1), point(0.0, 0.0));
        points.items.insert(Key::Int(2), point(30.0, 40.0));
        let mut path = Dict::new(Some(Kind::Instance));
        let parent = Data::Dict(Rc::new(parent));
        path.items.insert(text_key("Parent"), parent);
        path.items
            .insert(text_key("_pts"), Data::Dict(Rc::new(points)));
        let path = Data::Dict(Rc::new(path));
        let length = call("Path2D.GetLength", std::slice::from_ref(&path)).unwrap();
        assert_eq!(length[0].num(), Some(50.0));
        let place = call("Path2D.GetPositionOnCurve", &[path, n(0.5)]).unwrap();
        assert_eq!(axis(&place[0], "Y"), Some((round(0.2), 0.0)));
    }
}
