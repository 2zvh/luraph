//! What the walk knows about variables at an instruction, and how statements
//! and branches change it.

use super::builtins::arith;
use super::code::{FrameCall, Node, Outcome, State, Stmt};
use super::datatypes;
use super::lifter::Lifter;
use super::shared::{self, Source};
use super::value::*;
use crate::lower::{Name, Op, UnOp, Up};
use indexmap::IndexMap;
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

/// Registers of locals the interpreter keeps between instructions.
pub const CARRIED: i64 = 800_000;
const CARRIED_END: i64 = 810_000;

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum Var {
    Reg(i64),
    Upval(Up),
    Vararg(i64),
    Temp(Name),
    /// Luraph made up the number in this variable. The fact is false if it may
    /// not hold the number on every path: the walk guesses then.
    Key(Rc<Self>),
    /// This variable is neither nil nor false, although the script may test it.
    Firm(Rc<Self>),
    /// The functions that a register may hold.
    Sources(i64),
    /// A closure, by number, still shares the variable in one of its upvalues.
    Open(usize, i64),
    /// Anything may run this closure.
    Loose(usize),
}

impl Var {
    fn is_carried(&self) -> bool {
        matches!(self, Self::Reg(reg) if (CARRIED + 1..CARRIED_END).contains(reg))
    }

    /// The variable that this says something about.
    pub fn subject(&self) -> &Self {
        match self {
            Self::Key(var) | Self::Firm(var) => var,
            var => var,
        }
    }

    /// Whether it holds after two paths join if it held on one of them.
    fn is_possible(&self) -> bool {
        match self {
            Self::Sources(_) | Self::Open(..) | Self::Loose(_) => true,
            Self::Key(var) => var.is_carried(),
            _ => false,
        }
    }
}

pub type Facts = Map<Var, Fact>;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Kind {
    UDim,
    UDim2,
    Vector2,
    ControlPoint,
    Instance,
    Random,
}

impl Kind {
    pub fn name(self) -> &'static str {
        match self {
            Self::UDim => "UDim",
            Self::UDim2 => "UDim2",
            Self::Vector2 => "Vector2",
            Self::ControlPoint => "Path2DControlPoint",
            Self::Instance => "Instance",
            Self::Random => "Random",
        }
    }
}

/// A table of the script, or a datatype, with known fields. Changes make a
/// copy: the other paths keep theirs.
#[derive(Clone, Debug)]
pub struct Dict {
    pub kind: Option<Kind>,
    /// Of a Random.
    pub state: u64,
    pub items: IndexMap<Key, Data>,
    /// Other functions may see it.
    pub loose: bool,
}

impl Dict {
    pub fn new(kind: Option<Kind>) -> Self {
        Self {
            kind,
            state: 0,
            items: IndexMap::new(),
            loose: false,
        }
    }

    /// Whether nothing can change its fields.
    pub fn is_immutable(&self) -> bool {
        !matches!(self.kind, None | Some(Kind::Instance | Kind::Random))
    }

    /// Other functions see the table, with the tables inside it, from now on.
    pub fn share(table: &Rc<Self>, facts: &mut Facts) {
        if table.loose || table.is_immutable() {
            return;
        }
        let mut shared = Self::clone(table);
        shared.loose = true;
        for value in table.items.values() {
            if let Data::Dict(inner) = value {
                Self::share(inner, facts);
            }
        }
        replace(facts, table, &Rc::new(shared));
    }
}

#[derive(Clone, Debug)]
pub enum Data {
    Val(Val),
    Dict(Rc<Dict>),
    Range(f64, f64),
}

impl Data {
    pub fn val(&self) -> Option<&Val> {
        match self {
            Self::Val(value) => Some(value),
            _ => None,
        }
    }

    pub fn num(&self) -> Option<f64> {
        self.val()?.num()
    }

    pub fn dict(&self) -> Option<&Rc<Dict>> {
        match self {
            Self::Dict(dict) => Some(dict),
            _ => None,
        }
    }

    fn is(&self, dict: &Rc<Dict>) -> bool {
        self.dict().is_some_and(|own| Rc::ptr_eq(own, dict))
    }
}

impl PartialEq for Data {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Val(a), Self::Val(b)) => a.identical(b),
            (Self::Dict(a), Self::Dict(b)) => same_dict(a, b),
            (Self::Range(a, b), Self::Range(c, d)) => (a, b) == (c, d),
            _ => false,
        }
    }
}

fn same_dict(a: &Rc<Dict>, b: &Rc<Dict>) -> bool {
    Rc::ptr_eq(a, b)
        || a.kind == b.kind && a.state == b.state && a.loose == b.loose && a.items == b.items
}

#[derive(Clone, Debug)]
pub enum Fact {
    Const(Data),
    /// A table the script made, with these fields among others.
    Table(Rc<Dict>),
    Global(Name),
    /// Neither nil nor false; perhaps this closure.
    True(Option<Rc<Closure>>),
    False,
    /// None of these constants. Whether it is neither nil nor false, too.
    Not(Rc<[Val]>, bool),
    /// Equals another register.
    Same(i64),
    /// True if another register is neither nil nor false, or the other way
    /// round.
    Truth(i64, bool),
    /// The result of `register == value`, or of `~=`.
    Compare(Op, i64, Val),
    /// The field of a table that a register names.
    Item(Rc<Dict>, i64),
    Range(f64, f64),
    /// The results of a call.
    Many(Rc<[Data]>),
    /// In order.
    Sources(Rc<[Source]>),
}

impl PartialEq for Fact {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Const(a), Self::Const(b)) => a == b,
            (Self::Table(a), Self::Table(b)) => same_dict(a, b),
            (Self::Global(a), Self::Global(b)) => a == b,
            (Self::True(Some(a)), Self::True(Some(b))) => Rc::ptr_eq(a, b),
            (Self::True(None), Self::True(None)) | (Self::False, Self::False) => true,
            (Self::Not(a, truth), Self::Not(b, truth2)) => {
                truth == truth2
                    && a.len() == b.len()
                    && a.iter().zip(b.iter()).all(|(a, b)| a.identical(b))
            }
            (Self::Same(a), Self::Same(b)) => a == b,
            (Self::Truth(a, sign), Self::Truth(b, sign2)) => (a, sign) == (b, sign2),
            (Self::Compare(op, reg, value), Self::Compare(op2, reg2, value2)) => {
                op == op2 && reg == reg2 && value.identical(value2)
            }
            (Self::Item(a, reg), Self::Item(b, reg2)) => reg == reg2 && same_dict(a, b),
            (Self::Range(a, b), Self::Range(c, d)) => (a, b) == (c, d),
            (Self::Many(a), Self::Many(b)) => a == b,
            (Self::Sources(a), Self::Sources(b)) => a == b,
            _ => false,
        }
    }
}

impl From<Data> for Fact {
    fn from(data: Data) -> Self {
        match data {
            Data::Range(from, to) => Self::Range(from, to),
            data => Self::Const(data),
        }
    }
}

impl From<Val> for Fact {
    fn from(value: Val) -> Self {
        Self::Const(Data::Val(value))
    }
}

impl Fact {
    fn data(&self) -> Option<&Data> {
        match self {
            Self::Const(data) => Some(data),
            _ => None,
        }
    }

    pub fn value(&self) -> Option<&Val> {
        self.data()?.val()
    }

    pub fn num(&self) -> Option<f64> {
        self.value()?.num()
    }

    pub fn int(&self) -> Option<i64> {
        self.value()?.as_int()
    }

    pub fn closure(&self) -> Option<&Rc<Closure>> {
        match self {
            Self::True(closure) => closure.as_ref(),
            _ => None,
        }
    }

    pub fn truth(&self) -> Option<bool> {
        match self {
            Self::Const(Data::Val(value)) => Some(value.truthy()),
            Self::Const(_) | Self::Table(_) | Self::True(_) => Some(true),
            Self::Not(_, true) => Some(true),
            Self::False => Some(false),
            _ => None,
        }
    }

    /// Whether the value surely is another one than this constant.
    fn excludes(&self, value: &Val) -> bool {
        match self {
            Self::Const(Data::Val(own)) => !own.same(value),
            Self::Not(values, truth) => {
                values.iter().any(|other| other.same(value)) || *truth && !value.truthy()
            }
            fact => fact.truth() == Some(!value.truthy()),
        }
    }

    /// What is left of it once the value is known not to be this constant.
    fn without(known: Option<&Self>, value: &Val) -> Option<Self> {
        let (mut values, truth) = match known {
            None => (Vec::new(), false),
            Some(Self::True(None)) => (Vec::new(), true),
            Some(Self::Not(values, truth)) => (values.to_vec(), *truth),
            _ => return None,
        };
        if !values.iter().any(|other| other.same(value)) {
            values.push(value.clone());
        }
        let excludes = |value: Val| values.iter().any(|other| other.same(&value));
        let truth = truth || excludes(Val::Nil) && excludes(Val::Bool(false));
        Some(Self::Not(values.into(), truth))
    }

    /// The constants that neither value is.
    fn neither(&self, other: &Self) -> Option<Self> {
        let (values, other) = match (self, other) {
            (Self::Not(values, _), other) | (other, Self::Not(values, _)) => (values, other),
            _ => return None,
        };
        let kept: Rc<[Val]> = values
            .iter()
            .filter(|value| other.excludes(value))
            .cloned()
            .collect();
        let truth = self.truth() == Some(true) && other.truth() == Some(true);
        match kept.len() {
            0 => truth.then_some(Self::True(None)),
            _ => Some(Self::Not(kept, truth)),
        }
    }

    /// The table it is about, if statements can change that table.
    pub fn table(&self) -> Option<&Rc<Dict>> {
        match self {
            Self::Table(dict) | Self::Const(Data::Dict(dict)) => Some(dict),
            _ => None,
        }
    }

    fn with_table(&self, dict: Rc<Dict>) -> Self {
        match self {
            Self::Table(_) => Self::Table(dict),
            _ => Self::Const(Data::Dict(dict)),
        }
    }
}

fn low_bits(value: f64) -> f64 {
    (value as i64 & 0xffff_ffff) as f64
}

/// What is known about the register that a value was copied from, if a fact
/// only names that.
fn named<'a>(fact: &'a Fact, facts: &'a Facts) -> &'a Fact {
    match fact {
        Fact::Same(source) => facts.get(&Var::Reg(*source)).unwrap_or(fact),
        _ => fact,
    }
}

/// What holds on both of two paths. A constant and another value that agree on
/// truthiness still give that. Notes the registers that hold different
/// integers.
pub fn meet(a: &Facts, b: &Facts, merged: &mut Set<i64>) -> Facts {
    let mut out = Facts::default();
    let mut guesses = Vec::new();
    let constant = |fact: &Fact| matches!(fact, Fact::Const(_));
    // Whether the register of `item` names, on the other path, `value`.
    let names = |item: &Fact, other: &Facts, value: &Fact| {
        let Fact::Item(dict, reg) = item else {
            return false;
        };
        let key = other.get(&Var::Reg(*reg)).and_then(Fact::value);
        let key = key.and_then(|key| Key::of(key).ok().flatten());
        let field = key.and_then(|key| dict.items.get(&key));
        field.is_some() && field == value.data()
    };
    for (var, f) in a {
        let Some(g) = b.get(var) else {
            if var.is_possible() || var.is_carried() && constant(f) {
                out.insert(var.clone(), f.clone());
                guesses.extend(var.is_carried().then(|| var.clone()));
            }
            continue;
        };
        let same = f == g;
        let (f, g) = if same {
            (f, g)
        } else {
            (named(f, a), named(g, b))
        };
        if same || f == g {
            out.insert(var.clone(), f.clone());
            continue;
        }
        if let Var::Key(_) = var {
            out.insert(var.clone(), Fact::False);
            continue;
        }
        if let (Fact::Sources(x), Fact::Sources(y)) = (f, g) {
            let all: BTreeSet<_> = x.iter().chain(y.iter()).copied().collect();
            out.insert(var.clone(), Fact::Sources(all.into_iter().collect()));
            continue;
        }
        if let (Some(x), Some(y)) = (f.int(), g.int()) {
            if let Var::Reg(reg) = var {
                merged.insert(*reg);
            }
            let (x, y) = (low_bits(x as f64), low_bits(y as f64));
            if x == y {
                out.insert(var.clone(), Val::Num(x).into());
                continue;
            }
        }
        let kept = if var.is_carried() && constant(f) != constant(g) {
            guesses.push(var.clone());
            Some(if constant(f) { f.clone() } else { g.clone() })
        } else if constant(g) && names(f, b, g) {
            Some(f.clone())
        } else if constant(f) && names(g, a, f) {
            Some(g.clone())
        } else {
            match (f, g) {
                (Fact::Table(x), Fact::Table(y)) => {
                    let mut common = Dict::new(None);
                    common.loose = x.loose || y.loose;
                    for (key, value) in &x.items {
                        if y.items.get(key) == Some(value) {
                            common.items.insert(key.clone(), value.clone());
                        }
                    }
                    Some(Fact::Table(Rc::new(common)))
                }
                (Fact::Range(from, to), Fact::Range(from2, to2)) => {
                    Some(Fact::Range(from.min(*from2), to.max(*to2)))
                }
                _ => f.neither(g).or_else(|| match (f.truth(), g.truth()) {
                    (Some(true), Some(true)) => Some(Fact::True(None)),
                    (Some(false), Some(false)) => Some(Fact::False),
                    _ => None,
                }),
            }
        };
        if let Some(fact) = kept {
            out.insert(var.clone(), fact);
        }
    }
    for (var, g) in b {
        let kept = var.is_possible() || var.is_carried() && constant(g);
        if kept && !a.contains_key(var) {
            out.insert(var.clone(), g.clone());
            guesses.extend(var.is_carried().then(|| var.clone()));
        }
    }
    for var in guesses {
        out.insert(Var::Key(Rc::new(var)), Fact::False);
    }
    // What one path has a mark for can be a fact of the other.
    for (marks, facts) in [(a, b), (b, a)] {
        for var in marks.keys() {
            if let Var::Firm(subject) = var
                && let Some(fact) = facts.get(subject)
                && named(fact, facts).truth() == Some(true)
            {
                out.insert(var.clone(), Fact::True(None));
            }
        }
    }
    out
}

/// The constant items of a list, as fields.
fn list_fields(list: &List) -> Fact {
    let mut dict = Dict::new(None);
    for (at, item) in (1..).zip(list.items.borrow().iter()) {
        if let Some(value) = item.sym().and_then(|expr| expr.constant()) {
            dict.items.insert(Key::Int(at), Data::Val(value.clone()));
        }
    }
    Fact::Table(Rc::new(dict))
}

/// What a register holds after `value` is assigned to it, from the form of
/// the value alone.
fn of_value(value: &Expr) -> Option<Fact> {
    Some(match value {
        Expr::Const(value) => value.clone().into(),
        Expr::Global(name) => Fact::Global(Rc::clone(name)),
        Expr::FrameArg => Fact::Global(FRAME_ARG.into()),
        Expr::NewTable(items) if items.is_empty() => Fact::Table(Rc::new(Dict::new(None))),
        Expr::List(list) if list.tail.is_none() => list_fields(list),
        Expr::Closure(closure) => Fact::True(Some(Rc::clone(closure))),
        Expr::NewTable(_) | Expr::Vector(_) | Expr::Opaque(..) => Fact::True(None),
        _ => return None,
    })
}

/// What is known about the value of an expression.
pub fn eval(expr: &Expr, facts: &Facts) -> Option<Fact> {
    match expr {
        Expr::Const(value) => Some(value.clone().into()),
        Expr::Global(name) => Some(Fact::Global(Rc::clone(name))),
        Expr::FrameArg => Some(Fact::Global(FRAME_ARG.into())),
        Expr::List(list) if list.tail.is_none() => Some(list_fields(list)),
        Expr::Reg(reg) => {
            let fact = facts.get(&Var::Reg(reg.n))?;
            let source = match fact {
                Fact::Same(source) => facts.get(&Var::Reg(*source)),
                _ => None,
            };
            let fact = source.filter(|fact| fact.data().is_some()).unwrap_or(fact);
            match fact.num() {
                Some(value) if reg.unsigned => Some(Val::Num(low_bits(value)).into()),
                _ => Some(fact.clone()),
            }
        }
        Expr::Upval(up) => facts.get(&Var::Upval(*up)).cloned(),
        Expr::Vararg(index) => facts.get(&Var::Vararg(*index)).cloned(),
        Expr::TempVal(name, index) => match facts.get(&Var::Temp(Rc::clone(name)))? {
            Fact::Many(values) => {
                let value = values.get(usize::try_from(index - 1).ok()?)?;
                Some(value.clone().into())
            }
            _ => None,
        },
        Expr::Index(object, key) => eval_index(object, key, facts),
        Expr::Un(UnOp::Not, value) => {
            if let Some(truth) = truth(value, facts) {
                return Some(Val::Bool(!truth).into());
            }
            let reg = value.copied_reg()?;
            Some(match facts.get(&Var::Reg(reg)) {
                Some(Fact::Compare(op, source, value)) => {
                    let op = if *op == Op::Eq { Op::Ne } else { Op::Eq };
                    Fact::Compare(op, *source, value.clone())
                }
                Some(Fact::Truth(source, sign)) => Fact::Truth(*source, !sign),
                _ => Fact::Truth(origin(reg, facts), false),
            })
        }
        Expr::Bin(op, a, b) => match op {
            Op::Eq | Op::Ne | Op::Lt | Op::Le | Op::Gt | Op::Ge => eval_compare(*op, a, b, facts),
            Op::And | Op::Or => None,
            _ => eval_arith(*op, &eval(a, facts)?, &eval(b, facts)?),
        },
        _ => None,
    }
}

/// Whether a value is neither nil nor false, if that is known.
pub fn truth(expr: &Expr, facts: &Facts) -> Option<bool> {
    let known = known_truth(expr, facts);
    known.or_else(|| is_firm(expr, facts).then_some(true))
}

/// Like `truth`, without what `is_firm` tells.
fn known_truth(expr: &Expr, facts: &Facts) -> Option<bool> {
    match eval(expr, facts)? {
        Fact::Same(source) => facts.get(&Var::Reg(source))?.truth(),
        fact => fact.truth(),
    }
}

/// Whether a value surely is neither nil nor false.
pub fn is_firm(expr: &Expr, facts: &Facts) -> bool {
    let is_marked = |var: Var| facts.contains_key(&Var::Firm(Rc::new(var)));
    let marked = match expr {
        Expr::Reg(reg) => is_marked(Var::Reg(reg.n)),
        Expr::Upval(up) => is_marked(Var::Upval(*up)),
        Expr::TempVal(name, 1) => is_marked(Var::Temp(Rc::clone(name))),
        Expr::Global(name) => is_standard(name),
        Expr::Bin(op, ..) => matches!(
            op,
            Op::Add | Op::Sub | Op::Mul | Op::Div | Op::FloorDiv | Op::Mod | Op::Pow | Op::Concat
        ),
        Expr::Un(op, _) => *op != UnOp::Not,
        _ => false,
    };
    marked
        || match eval(expr, facts) {
            Some(Fact::Global(name)) => is_standard(&name),
            Some(Fact::Same(source)) => {
                facts.get(&Var::Reg(source)).and_then(Fact::truth) == Some(true)
            }
            Some(fact) => fact.truth() == Some(true),
            None => false,
        }
}

/// Whether every Roblox script has this global.
fn is_standard(name: &str) -> bool {
    let name = name.split('.').next().unwrap_or_default();
    [
        "_G",
        "assert",
        "bit32",
        "buffer",
        "coroutine",
        "debug",
        "error",
        "getfenv",
        "getmetatable",
        "ipairs",
        "loadstring",
        "math",
        "newproxy",
        "next",
        "os",
        "pairs",
        "pcall",
        "print",
        "rawequal",
        "rawget",
        "rawlen",
        "rawset",
        "require",
        "select",
        "setfenv",
        "setmetatable",
        "string",
        "table",
        "tonumber",
        "tostring",
        "type",
        "typeof",
        "unpack",
        "utf8",
        "vector",
        "xpcall",
        "game",
        "workspace",
        "script",
        "shared",
        "task",
        "delay",
        "spawn",
        "wait",
        "tick",
        "time",
        "warn",
        "Enum",
        "Instance",
        "Vector2",
        "Vector3",
        "CFrame",
        "Color3",
        "UDim",
        "UDim2",
        "BrickColor",
        "Ray",
        "Region3",
        "Rect",
        "TweenInfo",
        "NumberRange",
        "NumberSequence",
        "NumberSequenceKeypoint",
        "ColorSequence",
        "ColorSequenceKeypoint",
        "Random",
        "RaycastParams",
        "OverlapParams",
        "DateTime",
        "Font",
        "PhysicalProperties",
    ]
    .contains(&name)
}

pub fn mark_firm(var: &Var, firm: bool, facts: &mut Facts) {
    let mark = Var::Firm(Rc::new(var.clone()));
    match firm {
        true => facts.insert(mark, Fact::True(None)),
        false => facts.remove(&mark),
    };
}

fn eval_index(object: &E, key: &E, facts: &Facts) -> Option<Fact> {
    let of = eval(object, facts)?;
    let name = eval(key, facts).as_ref().and_then(Fact::value).cloned();
    if let Some(key) = name.and_then(|value| Key::of(&value).ok().flatten()) {
        let word = match &key {
            Key::Str(text) => std::str::from_utf8(text).ok(),
            _ => None,
        };
        let member = |library: &str, word: &str| Fact::Global(format!("{library}.{word}").into());
        match (&of, word) {
            (Fact::Global(library), Some(word)) => {
                if datatypes::is_pure(&format!("{library}.{word}")) {
                    return Some(member(library, word));
                }
            }
            (Fact::Const(Data::Val(Val::Str(_))), Some(word)) => {
                if datatypes::is_pure(&format!("string.{word}")) {
                    return Some(member("string", word));
                }
            }
            (Fact::Const(Data::Dict(dict)) | Fact::Table(dict), _) => {
                if let Some(value) = dict.items.get(&key) {
                    return Some(value.clone().into());
                }
                let is_path = || {
                    let class = dict.items.get(&text_key("ClassName"));
                    class == Some(&Data::Val(Val::str("Path2D")))
                };
                match (dict.kind, word) {
                    (Some(Kind::Instance), Some(word))
                        if is_path()
                            && (word == "SetControlPoints"
                                || datatypes::is_pure(&format!("Path2D.{word}"))) =>
                    {
                        return Some(member("Path2D", word));
                    }
                    (Some(Kind::Random), Some(word @ ("NextNumber" | "NextInteger" | "Clone"))) => {
                        return Some(member("Random", word));
                    }
                    _ => {}
                }
            }
            _ => {}
        }
    }
    match (of, &**key) {
        (Fact::Table(dict), key) => Some(Fact::Item(dict, key.copied_reg()?)),
        _ => None,
    }
}

fn eval_arith(op: Op, a: &Fact, b: &Fact) -> Option<Fact> {
    match (a, b) {
        (Fact::Range(from, to), b) => {
            let by = match op {
                Op::Add => b.num()?,
                Op::Sub => -b.num()?,
                _ => return None,
            };
            Some(Fact::Range(from + by, to + by))
        }
        (a, Fact::Range(from, to)) if op == Op::Add => {
            let by = a.num()?;
            Some(Fact::Range(from + by, to + by))
        }
        _ => {
            let (a, b) = (a.num()?, b.num()?);
            let is_division = matches!(op, Op::Div | Op::Mod | Op::FloorDiv);
            let is_known = is_division && b != 0.0 || matches!(op, Op::Add | Op::Sub | Op::Mul);
            is_known.then(|| Val::Num(arith(op, a, b)).into())
        }
    }
}

/// Whether `op` holds for every pair of two ranges, or for none.
fn compare_ranges(op: Op, a: (f64, f64), b: (f64, f64)) -> Option<bool> {
    match op {
        Op::Lt if a.1 < b.0 => Some(true),
        Op::Lt if a.0 >= b.1 => Some(false),
        Op::Le if a.1 <= b.0 => Some(true),
        Op::Le if a.0 > b.1 => Some(false),
        Op::Gt => compare_ranges(Op::Lt, b, a),
        Op::Ge => compare_ranges(Op::Le, b, a),
        _ => None,
    }
}

fn eval_compare(op: Op, a: &E, b: &E, facts: &Facts) -> Option<Fact> {
    let truth = |value: bool| Some(Val::Bool(value).into());
    if let (Some(x), Some(y)) = (eval(a, facts), eval(b, facts)) {
        match (&x, &y) {
            (Fact::Range(from, to), y) if y.num().is_some() => {
                let y = y.num()?;
                return truth(compare_ranges(op, (*from, *to), (y, y))?);
            }
            (x, Fact::Range(from, to)) if x.num().is_some() => {
                let x = x.num()?;
                return truth(compare_ranges(op, (x, x), (*from, *to))?);
            }
            (Fact::Const(x), Fact::Const(y)) => {
                let same = match (x, y) {
                    (Data::Val(x), Data::Val(y)) => x.same(y),
                    (Data::Dict(x), Data::Dict(y)) => Rc::ptr_eq(x, y),
                    _ => false,
                };
                let order = match (op, x, y) {
                    (Op::Eq, ..) => return truth(same),
                    (Op::Ne, ..) => return truth(!same),
                    (_, Data::Val(Val::Num(x)), Data::Val(Val::Num(y))) => x.partial_cmp(y),
                    (_, Data::Val(Val::Str(x)), Data::Val(Val::Str(y))) => Some(x.cmp(y)),
                    _ => return None,
                };
                return truth(ordered(op, order));
            }
            _ => {}
        }
    }
    let (reg, value) = match (op, &**a, &**b) {
        (Op::Eq | Op::Ne, reg, Expr::Const(value)) | (Op::Eq | Op::Ne, Expr::Const(value), reg) => {
            (reg.copied_reg()?, value)
        }
        _ => return None,
    };
    let reg = origin(reg, facts);
    if facts
        .get(&Var::Reg(reg))
        .is_some_and(|fact| fact.excludes(value))
    {
        return truth(op == Op::Ne);
    }
    Some(Fact::Compare(op, reg, value.clone()))
}

pub fn ordered(op: Op, order: Option<Ordering>) -> bool {
    order.is_some_and(|order| match op {
        Op::Lt => order.is_lt(),
        Op::Le => order.is_le(),
        Op::Gt => order.is_gt(),
        _ => order.is_ge(),
    })
}

/// The register that a copy holds the value of.
fn origin(reg: i64, facts: &Facts) -> i64 {
    match facts.get(&Var::Reg(reg)) {
        Some(Fact::Same(source)) => *source,
        _ => reg,
    }
}

/// A condition without the `not`s in front of it, and the side it then stands
/// for.
fn positive(mut condition: &Expr) -> (&Expr, bool) {
    let mut sign = true;
    while let Expr::Un(UnOp::Not, inner) = condition {
        condition = inner;
        sign = !sign;
    }
    (condition, sign)
}

fn learn_truth(reg: i64, truthy: bool, facts: &mut Facts) {
    let var = Var::Reg(reg);
    let fact = match facts.get(&var) {
        Some(Fact::Not(values, _)) if truthy => Fact::Not(Rc::clone(values), true),
        Some(fact) if fact.truth().is_some() => return,
        _ if truthy => Fact::True(None),
        _ => Fact::False,
    };
    facts.insert(var, fact);
}

/// What holds on one side of a branch.
fn edge(condition: &Expr, taken: bool, facts: &Facts) -> Facts {
    let mut out = facts.clone();
    let (condition, sign) = positive(condition);
    let taken = taken == sign;
    let mut learned = None;
    let mut excluded = None;
    match condition {
        Expr::Reg(reg) => {
            let var = Var::Reg(reg.n);
            match out.get(&var).cloned() {
                Some(Fact::Compare(op, source, value)) => {
                    if source != reg.n {
                        let equal = taken == (op == Op::Eq);
                        *(if equal { &mut learned } else { &mut excluded }) = Some((source, value));
                    }
                    out.insert(var, Val::Bool(taken).into());
                }
                Some(Fact::Truth(source, sign)) => {
                    if source != reg.n {
                        learn_truth(source, taken == sign, &mut out);
                    }
                    out.insert(var, Val::Bool(taken).into());
                }
                Some(Fact::Same(source)) => learn_truth(source, taken, &mut out),
                _ => learn_truth(reg.n, taken, &mut out),
            }
        }
        Expr::Bin(op @ (Op::Eq | Op::Ne), a, b) => {
            if let (reg, Expr::Const(value)) | (Expr::Const(value), reg) = (&**a, &**b)
                && let Some(reg) = reg.copied_reg()
            {
                let equal = taken == (*op == Op::Eq);
                *(if equal { &mut learned } else { &mut excluded }) = Some((reg, value.clone()));
            }
        }
        _ => {}
    }
    if let Some((reg, value)) = excluded {
        // Copies name the register they copy: the fact is about that one.
        let var = Var::Reg(origin(reg, facts));
        if let Some(fact) = Fact::without(out.get(&var), &value) {
            out.insert(var, fact);
        }
    }
    let Some((reg, value)) = learned else {
        return out;
    };
    let key = Key::of(&value).ok().flatten();
    out.insert(Var::Reg(reg), value.into());
    if let Some(key) = key {
        for fact in out.values_mut() {
            if let Fact::Item(dict, index) = fact
                && *index == reg
                && let Some(value) = dict.items.get(&key)
            {
                *fact = value.clone().into();
            }
        }
    }
    out
}

/// Sets or removes a field of a known table, wherever the table is known.
fn change(facts: &mut Facts, old: &Rc<Dict>, key: Key, value: Option<Data>) {
    let mut new = Dict::clone(old);
    match value {
        Some(value) => {
            new.items.insert(key, value);
        }
        None => {
            new.items.shift_remove(&key);
        }
    }
    replace(facts, old, &Rc::new(new));
}

fn replace(facts: &mut Facts, old: &Rc<Dict>, new: &Rc<Dict>) {
    for fact in facts.values_mut() {
        let Some(table) = fact.table() else {
            continue;
        };
        if Rc::ptr_eq(table, old) {
            *fact = fact.with_table(Rc::clone(new));
        } else if table.items.values().any(|value| value.is(old)) {
            let mut outer = Dict::clone(table);
            for value in outer.items.values_mut().filter(|value| value.is(old)) {
                *value = Data::Dict(Rc::clone(new));
            }
            *fact = fact.with_table(Rc::new(outer));
        }
    }
}

/// The values of a list of arguments, if all are known and accepted.
fn all_values(
    args: &Args,
    facts: &Facts,
    accept: impl Fn(Fact) -> Option<Data>,
) -> Option<Vec<Data>> {
    let mut values = args
        .items
        .iter()
        .map(|arg| accept(eval(arg, facts)?))
        .collect::<Option<Vec<_>>>()?;
    if let Some(tail) = &args.tail {
        let Tail::Temp(name, start) = tail else {
            return None;
        };
        let Some(Fact::Many(rest)) = facts.get(&Var::Temp(Rc::clone(name))) else {
            return None;
        };
        values.extend(rest.iter().skip(*start as usize - 1).cloned());
    }
    Some(values)
}

/// Updates the facts after a statement.
fn apply(stmt: &mut Stmt, facts: &mut Facts, lf: &mut Lifter<'_, '_>) {
    match stmt {
        Stmt::Close(reg) => shared::close(*reg, facts, lf),
        Stmt::Assign { target, value, .. } => match &**target {
            Expr::Reg(reg) => assign_register(reg.n, value, facts, lf),
            Expr::Upval(up) => shared::assign_upvalue(*up, value, facts, lf),
            target => {
                shared::take(value, facts, lf);
                shared::give(value, facts, lf);
                let mut own = false;
                if let Expr::Index(object, key) = target
                    && let Expr::Reg(table) = &**object
                {
                    own = matches!(facts.get(&Var::Reg(table.n)), Some(Fact::Table(_)));
                    assign_field(table.n, key, value, facts);
                }
                if !own {
                    shared::run_others(facts, lf);
                }
            }
        },
        Stmt::SetList {
            table,
            start,
            values,
        } => {
            shared::give_all(values, facts, lf);
            let Expr::Reg(reg) = &**table else {
                return;
            };
            let Some(Fact::Table(old)) = facts.get(&Var::Reg(reg.n)).cloned() else {
                return;
            };
            let known = all_values(values, facts, |fact| match fact {
                Fact::Const(data) => Some(data),
                Fact::Range(from, to) => Some(Data::Range(from, to)),
                _ => None,
            });
            if let Some(values) = known {
                let mut new = Dict::clone(&old);
                for (index, value) in (*start..).zip(values) {
                    new.items.insert(Key::Int(index), value);
                }
                replace(facts, &old, &Rc::new(new));
            }
        }
        Stmt::Call { .. } => call(stmt, facts, lf),
    }
}

fn assign_register(reg: i64, value: &E, facts: &mut Facts, lf: &mut Lifter<'_, '_>) {
    let sources = shared::take(value, facts, lf);
    let mut fact = of_value(value).or_else(|| eval(value, facts));
    if matches!(
        fact,
        None | Some(Fact::Not(..) | Fact::True(None) | Fact::False)
    ) && let Some(source) = value.copied_reg()
    {
        fact = Some(Fact::Same(source));
    }
    let var = Var::Reg(reg);
    let firm = is_firm(value, facts);
    shared::mark(&var, shared::key(value, facts), facts);
    dependents(&var, facts);
    if matches!(fact, Some(Fact::Compare(_, source, _) | Fact::Truth(source, _)) if source == reg) {
        fact = None;
    }
    match fact.as_ref().and_then(Fact::num) {
        Some(number) => lf.constants.insert(reg, number),
        None => lf.constants.remove(&reg),
    };
    match fact {
        Some(fact) => facts.insert(var.clone(), fact),
        None => facts.remove(&var),
    };
    mark_firm(&var, firm, facts);
    shared::assigned(&var, sources, facts, lf);
}

/// Forgets what is only known in terms of a register that changes. Its copies
/// keep what is known about the value.
pub fn dependents(var: &Var, facts: &mut Facts) {
    let Var::Reg(reg) = var else {
        return;
    };
    let old = facts.get(var).cloned();
    facts.retain(|other, fact| match fact {
        _ if other == var => true,
        Fact::Same(source) if source == reg => match &old {
            Some(old) => {
                *fact = old.clone();
                true
            }
            None => false,
        },
        Fact::Compare(_, source, _) | Fact::Item(_, source) | Fact::Truth(source, _) => {
            source != reg
        }
        _ => true,
    });
}

fn assign_field(table: i64, key: &E, value: &E, facts: &mut Facts) {
    let (Some(fact), Some(key)) = (
        facts.get(&Var::Reg(table)).cloned(),
        eval(key, facts).as_ref().and_then(Fact::value).cloned(),
    ) else {
        return;
    };
    let (Some(old), Ok(Some(key))) = (fact.table(), Key::of(&key)) else {
        return;
    };
    let known = match eval(value, facts) {
        Some(Fact::Const(data)) => Some(data),
        Some(Fact::Table(dict)) => Some(Data::Dict(dict)),
        Some(Fact::Range(from, to)) => Some(Data::Range(from, to)),
        _ => None,
    };
    // A field that gets several numbers: a loop counts in it.
    let is_number = |data: &Data| matches!(data, Data::Val(Val::Num(_) | Val::Bool(_)));
    let current = old.items.get(&key);
    let varies = matches!(fact, Fact::Table(_))
        && current
            .zip(known.as_ref())
            .is_some_and(|(current, new)| is_number(current) && is_number(new) && current != new);
    if varies {
        change(facts, old, key, None);
    } else if known.is_some() || current.is_some() {
        change(facts, old, key, known);
    }
}

fn call(stmt: &mut Stmt, facts: &mut Facts, lf: &mut Lifter<'_, '_>) {
    let Stmt::Call {
        temp,
        func,
        args,
        frame,
    } = stmt
    else {
        return;
    };
    let result = Var::Temp(Rc::clone(temp));
    let callee = match &**func {
        Expr::Reg(reg) => {
            let fact = facts.get(&Var::Reg(reg.n));
            fact.and_then(Fact::closure).cloned()
        }
        _ => None,
    };
    if callee.is_some() && args.tail.is_none() {
        seeded(args, &result, facts);
    }
    let function = match eval(func, facts) {
        Some(Fact::Global(name)) => Some(name),
        _ => None,
    };
    let mut pure = facts.contains_key(&result);
    let name = function.as_deref().unwrap_or_default();
    let changes = matches!(
        name,
        "Path2D.SetControlPoints" | "Random.NextNumber" | "Random.NextInteger"
    );
    if changes || datatypes::is_pure(name) {
        pure = true;
        let values = all_values(args, facts, |fact| match fact {
            Fact::Const(data) => Some(data),
            Fact::Table(dict) => Some(Data::Dict(dict)),
            _ => None,
        });
        match values {
            Some(values) if name == "Path2D.SetControlPoints" => {
                if let [Data::Dict(path), Data::Dict(points), ..] = &values[..] {
                    let points = Data::Dict(Rc::new(Dict::clone(points)));
                    change(facts, path, text_key("_pts"), Some(points));
                }
            }
            Some(values) if changes => {
                if let Some((next, value)) = datatypes::next_random(name, &values)
                    && let Some(Data::Dict(old)) = values.first()
                {
                    replace(facts, old, &next);
                    facts.insert(result, Fact::Many([value].into()));
                }
            }
            Some(values) => {
                if let Some(found) = datatypes::call(name, &values) {
                    let keys = args.items.iter().map(|arg| shared::key(arg, facts));
                    shared::mark(&result, keys.fold(None, shared::both), facts);
                    facts.insert(result, Fact::Many(found.into()));
                }
            }
            None => {}
        }
    }
    mark_firm(&Var::Temp(Rc::clone(temp)), gives_truthy(name), facts);
    if args.items.iter().any(|arg| matches!(**arg, Expr::FrameArg)) {
        let writes = frame_call(func, args, facts, lf);
        *frame = match (writes, std::mem::take(frame)) {
            (Some(writes), FrameCall::Unknown) => FrameCall::Writes(writes),
            (Some(writes), FrameCall::Writes(before)) if same_writes(&before, &writes) => {
                FrameCall::Writes(before)
            }
            _ => FrameCall::Fails,
        };
        match frame {
            FrameCall::Writes(writes) if !writes.is_empty() => {
                for (reg, value) in writes {
                    let var = Var::Reg(*reg);
                    dependents(&var, facts);
                    facts.insert(var.clone(), value.clone().into());
                    let expr = Expr::Const(value.clone());
                    shared::mark(&var, shared::key(&expr, facts), facts);
                    mark_firm(&var, value.truthy(), facts);
                    shared::assigned(&var, Rc::default(), facts, lf);
                }
            }
            _ => {
                shared::lose_track(facts, lf);
                return;
            }
        }
    }
    if !pure || callee.is_some() {
        shared::call(func, args, function.as_deref(), callee.is_some(), facts, lf);
    }
}

/// Whether the first result of a library function is neither nil nor false.
fn gives_truthy(name: &str) -> bool {
    let (library, member) = name.split_once('.').unwrap_or(("", name));
    match library {
        "" => matches!(
            member,
            "setmetatable"
                | "tostring"
                | "type"
                | "typeof"
                | "ipairs"
                | "pairs"
                | "tick"
                | "time"
                | "getfenv"
                | "getgenv"
                | "newproxy"
        ),
        "string" => !matches!(member, "find" | "match" | "byte" | "unpack"),
        "bit32" => member != "btest",
        "table" => matches!(member, "pack" | "create" | "concat" | "clone"),
        "math" => member != "noise",
        "os" => matches!(member, "time" | "clock" | "date"),
        "coroutine" => matches!(member, "create" | "wrap" | "running" | "status"),
        "task" => matches!(member, "spawn" | "defer" | "delay" | "wait"),
        "buffer" => matches!(member, "create" | "fromstring"),
        "Instance" | "Vector3" | "Vector2" | "CFrame" | "Color3" | "UDim2" | "UDim" | "Random"
        | "TweenInfo" | "NumberRange" | "NumberSequence" | "ColorSequence" | "RaycastParams"
        | "OverlapParams" | "Ray" | "Rect" => {
            member.starts_with("new") || member.starts_with("from")
        }
        _ => false,
    }
}

fn same_writes(a: &BTreeMap<i64, Val>, b: &BTreeMap<i64, Val>) -> bool {
    a.len() == b.len()
        && a.iter()
            .zip(b)
            .all(|((reg, value), (reg2, value2))| reg == reg2 && value.identical(value2))
}

pub fn forget(facts: &mut Facts, regs: &Set<i64>) {
    facts.retain(|var, fact| match var.subject() {
        Var::Reg(reg) => matches!(fact, Fact::Global(_)) || !regs.contains(reg),
        _ => true,
    });
}

/// `f(seed, low, high)` gives a random number.
fn seeded(args: &Args, result: &Var, facts: &mut Facts) {
    if args.items.len() != 3 {
        return;
    }
    let int = |index: usize| eval(&args.items[index], facts).and_then(|fact| whole(fact.num()?));
    if let (Some(_), Some(low), Some(high)) = (int(0), int(1), int(2))
        && 1 <= low
        && low <= high
        && high <= 10000
    {
        let range = Data::Range(low as f64, high as f64);
        facts.insert(result.clone(), Fact::Many([range].into()));
    }
}

/// The registers a call writes when it gets the caller's register file and
/// constants: decryptors leave the plain text there. The live session runs the
/// closure, which must not have upvalues.
fn frame_call(
    func: &E,
    args: &Args,
    facts: &Facts,
    lf: &mut Lifter<'_, '_>,
) -> Option<BTreeMap<i64, Val>> {
    let closure = facts.get(&Var::Reg(func.reg()?))?.closure()?;
    if !closure.upvalues.is_empty() || args.tail.is_some() {
        return None;
    }
    let path = lf.dump.path(closure.proto.table()?.tid?)?;
    let mut request = format!("!{}!", path.replace(',', "~"));
    for (at, arg) in args.items.iter().enumerate() {
        if at > 0 {
            request.push('/');
        }
        if matches!(**arg, Expr::FrameArg) {
            request.push('F');
            continue;
        }
        let fact = eval(arg, facts)?;
        match fact.value()? {
            Val::Nil => request.push('z'),
            Val::Bool(value) => request.push(if *value { 't' } else { 'f' }),
            Val::Num(value) if value.is_finite() => {
                request.push('n');
                request.push_str(&number_text(*value));
            }
            Val::Str(text) => {
                request.push('s');
                for byte in text.iter() {
                    request.push_str(&format!("{byte:02x}"));
                }
            }
            _ => return None,
        }
    }
    let Val::Table(written) = lf.dump.request(request)? else {
        return None;
    };
    let mut writes = BTreeMap::new();
    for (key, value) in written.entries() {
        if !value.is_plain() {
            return None;
        }
        writes.insert(key.int()?, value);
    }
    closure.evaluated.set(true);
    Some(writes)
}

/// Finds a comparison with a constant of a register that holds different
/// integers: part of the script's own flattened control flow. The states keep
/// the values of such a register apart.
fn flattened(expr: &Expr, facts: &Facts, lf: &mut Lifter<'_, '_>) -> bool {
    if lf.stack_base.is_some() {
        return false;
    }
    let Expr::Bin(Op::Le | Op::Lt | Op::Ge | Op::Gt | Op::Eq, a, b) = expr else {
        return false;
    };
    for (side, other) in [(a, b), (b, a)] {
        if let (Some(reg), Some(Some(_))) = (side.reg(), other.constant().map(Val::as_int)) {
            let reg = origin(reg, facts);
            let known = matches!(facts.get(&Var::Reg(reg)), Some(Fact::Const(_)));
            if !known
                && lf.merged.contains(&reg)
                && !lf.selectors.contains(&reg)
                && !lf.computed.contains(&reg)
            {
                lf.selectors.insert(reg);
                lf.jump_regs.insert(reg);
                return true;
            }
        }
    }
    false
}

// ---- numbers that Luraph computes

/// An expression with the numbers that Luraph computes from its own instead of
/// how it does that, if it has such.
fn settled(expr: &E, facts: &Facts) -> Option<E> {
    let known = match &**expr {
        Expr::Const(_) => return None,
        _ if shared::key(expr, facts) == Some(true) => eval(expr, facts),
        _ => None,
    };
    if let Some(value) = known
        .and_then(|fact| fact.num())
        .filter(|value| value.is_finite())
    {
        return Some(constant(Val::Num(value)));
    }
    let pair = |a: &E, b: &E| {
        let (new_a, new_b) = (settled(a, facts), settled(b, facts));
        let changed = new_a.is_some() || new_b.is_some();
        changed.then(|| {
            let a = new_a.unwrap_or_else(|| Rc::clone(a));
            (a, new_b.unwrap_or_else(|| Rc::clone(b)))
        })
    };
    let new = match &**expr {
        Expr::Bin(op, a, b) => {
            let (a, b) = pair(a, b)?;
            Expr::Bin(*op, a, b)
        }
        Expr::Index(object, key) => {
            let (object, key) = pair(object, key)?;
            Expr::Index(object, key)
        }
        Expr::Un(op, value) => Expr::Un(*op, settled(value, facts)?),
        Expr::NewTable(items) => {
            let mut items = items.clone();
            let mut changed = false;
            for (_, value) in &mut items {
                if let Some(new) = settled(value, facts) {
                    *value = new;
                    changed = true;
                }
            }
            if !changed {
                return None;
            }
            Expr::NewTable(items)
        }
        _ => return None,
    };
    Some(Rc::new(new))
}

fn settle_all(args: &mut Args, facts: &Facts) {
    for arg in &mut args.items {
        if let Some(new) = settled(arg, facts) {
            *arg = new;
        }
    }
}

/// A call of Luraph's, with nothing but known numbers: what it calls, and them.
fn own_call(func: &E, args: &Args, facts: &Facts) -> Option<(Name, Vec<E>)> {
    let Fact::Global(name) = eval(func, facts)? else {
        return None;
    };
    let mut numbers = Vec::new();
    let mut own = &*name == "type";
    for arg in &args.items {
        match shared::key(arg, facts) {
            Some(false) => return None,
            key => own |= key.is_some() && name.starts_with("bit32."),
        }
        let number = eval(arg, facts)?
            .num()
            .filter(|number| number.is_finite())?;
        numbers.push(constant(Val::Num(number)));
    }
    (own && args.tail.is_none()).then_some((name, numbers))
}

fn settle(stmt: &mut Stmt, facts: &Facts) {
    match stmt {
        Stmt::Assign { target, value, .. } => {
            if let Expr::Index(object, key) = &**target
                && let Some(key) = settled(key, facts)
            {
                *target = Rc::new(Expr::Index(Rc::clone(object), key));
            }
            if let Some(new) = settled(value, facts) {
                *value = new;
            }
        }
        Stmt::Call { func, args, .. } => match own_call(func, args, facts) {
            Some((name, numbers)) => {
                // Luraph reads its library functions anew each time.
                *func = Rc::new(Expr::Global(name));
                args.items = numbers;
            }
            None => settle_all(args, facts),
        },
        Stmt::SetList { values, .. } => settle_all(values, facts),
        Stmt::Close(_) => {}
    }
}

/// A state that an instruction leads to: the facts there, and which leaf of
/// the instruction's tree it is.
pub struct Edge {
    pub state: Rc<State>,
    pub facts: Facts,
    pub leaf: Vec<bool>,
}

/// Walks the tree of an instruction under `facts` and collects the states it
/// can reach. False if the walk must start again.
pub fn propagate(
    node: &mut Node,
    mut facts: Facts,
    leaf: &mut Vec<bool>,
    edges: &mut Vec<Edge>,
    lf: &mut Lifter<'_, '_>,
) -> bool {
    // The last pass knows all facts there are.
    let last = lf.notes.is_some();
    for stmt in &mut node.stmts {
        if let Stmt::Assign { value, .. } = stmt
            && flattened(value, &facts, lf)
        {
            return false;
        }
        if !last {
            apply(stmt, &mut facts, lf);
            continue;
        }
        let mut original = stmt.clone();
        settle(stmt, &facts);
        apply(&mut original, &mut facts, lf);
        if let (Stmt::Call { frame, .. }, Stmt::Call { frame: found, .. }) = (stmt, original) {
            *frame = found;
        }
    }
    let Some(condition) = &node.condition else {
        match &mut node.outcome {
            Outcome::Next(state) => edges.push(Edge {
                state: Rc::clone(state),
                facts,
                leaf: leaf.clone(),
            }),
            Outcome::Return(values) => {
                shared::give_all(values, &mut facts, lf);
                if last {
                    settle_all(values, &facts);
                }
            }
            _ => {}
        }
        return true;
    };
    if flattened(condition, &facts, lf) {
        return false;
    }
    let decided = known_truth(condition, &facts).or_else(|| {
        // Scripts test such values too.
        let (tested, sign) = positive(condition);
        let firm = is_firm(tested, &facts);
        (firm && lf.decides_test(leaf, sign)).then_some(sign)
    });
    let shown = last.then(|| settled(condition, &facts)).flatten();
    let sides = match decided {
        Some(taken) => {
            node.decided = match node.decided {
                None => Some(Some(taken)),
                Some(Some(before)) if before == taken => Some(Some(taken)),
                _ => Some(None),
            };
            vec![(taken, edge(condition, taken, &facts))]
        }
        None => {
            node.decided = Some(None);
            vec![
                (false, edge(condition, false, &facts)),
                (true, edge(condition, true, &facts)),
            ]
        }
    };
    if shown.is_some() {
        node.condition = shown;
    }
    for (side, facts) in sides {
        let child = if side {
            &mut node.then
        } else {
            &mut node.other
        };
        if let Some(child) = child {
            leaf.push(side);
            if !propagate(child, facts, leaf, edges, lf) {
                return false;
            }
            leaf.pop();
        }
    }
    true
}
