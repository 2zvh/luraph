//! Expressions and statements of a lifted function.

use anyhow::{Result, bail};
use std::cell::{OnceCell, RefCell};
use std::collections::{HashMap, HashSet};
use std::fmt::Write;
use std::rc::Rc;

pub type Name = Rc<str>;
pub type E = Rc<Expr>;
pub type Id = usize;

#[derive(Clone, Debug)]
pub enum Val {
    Nil,
    Bool(bool),
    Int(i64),
    Float(f64),
    Bytes(Rc<[u8]>),
}

impl Val {
    /// The value of a number; booleans are not numbers here.
    pub fn number(&self) -> Option<f64> {
        match self {
            Self::Int(value) => Some(*value as f64),
            Self::Float(value) => Some(*value),
            _ => None,
        }
    }

    pub fn is(&self, number: i64) -> bool {
        self.number() == Some(number as f64)
    }

    pub fn same(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Nil, Self::Nil) => true,
            (Self::Bool(a), Self::Bool(b)) => a == b,
            (Self::Int(a), Self::Int(b)) => a == b,
            (Self::Bytes(a), Self::Bytes(b)) => a == b,
            _ => self.number().is_some() && self.number() == other.number(),
        }
    }

    /// Equal in type and written form too: 1 is not 1.0, 0.0 is not -0.0.
    pub fn identical(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Float(a), Self::Float(b)) => {
                a.to_bits() == b.to_bits() || a.is_nan() && b.is_nan()
            }
            (Self::Int(_), Self::Float(_)) | (Self::Float(_), Self::Int(_)) => false,
            _ => self.same(other),
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum Op {
    Add,
    Sub,
    Mul,
    Div,
    FloorDiv,
    Mod,
    Pow,
    Concat,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
}

impl Op {
    pub fn parse(name: &str) -> Result<Self> {
        Ok(match name {
            "Add" => Self::Add,
            "Sub" => Self::Sub,
            "Mul" => Self::Mul,
            "Div" => Self::Div,
            "FloorDiv" => Self::FloorDiv,
            "Mod" => Self::Mod,
            "Pow" => Self::Pow,
            "Concat" => Self::Concat,
            "CompareEq" => Self::Eq,
            "CompareNe" => Self::Ne,
            "CompareLt" => Self::Lt,
            "CompareLe" => Self::Le,
            "CompareGt" => Self::Gt,
            "CompareGe" => Self::Ge,
            "And" => Self::And,
            "Or" => Self::Or,
            _ => bail!("unknown binary operator {name}"),
        })
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum UnOp {
    Not,
    Minus,
    Len,
}

/// An upvalue: its index, or one register of a captured frame.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Up(pub i64, pub Option<i64>);

#[derive(Debug)]
pub enum Capture {
    Box(i64),
    /// Integers held by a table that also holds the register file.
    Table(Vec<i64>),
    Value(i64),
}

/// A child function, lifted by the front end once its variables have names.
#[derive(Debug)]
pub struct Closure {
    pub id: usize,
    text: RefCell<Name>,
    pub captures: Vec<Capture>,
    pub frame: Vec<i64>,
    pub evaluated: bool,
    pseudos: Vec<(Name, i64)>,
    pub names: RefCell<Vec<(i64, Name)>>,
}

impl Closure {
    pub fn new(
        id: usize,
        text: Name,
        captures: Vec<Capture>,
        frame: Vec<i64>,
        evaluated: bool,
        pseudos: Vec<(Name, i64)>,
    ) -> Self {
        Self {
            id,
            text: RefCell::new(text),
            captures,
            frame,
            evaluated,
            pseudos,
            names: RefCell::default(),
        }
    }

    /// The register each upvalue reads.
    pub fn values(&self) -> impl DoubleEndedIterator<Item = i64> {
        self.captures.iter().filter_map(|capture| match capture {
            Capture::Box(reg) | Capture::Value(reg) => Some(*reg),
            Capture::Table(regs) => regs.first().copied(),
        })
    }

    pub fn registers(&self) -> impl Iterator<Item = i64> {
        self.values().chain(self.frame.iter().copied())
    }

    /// Only the captures by reference: these keep the local shared.
    pub fn shared(&self) -> impl Iterator<Item = i64> {
        self.captures
            .iter()
            .filter_map(|capture| match capture {
                Capture::Box(reg) => Some(*reg),
                Capture::Table(regs) => regs.first().copied(),
                Capture::Value(_) => None,
            })
            .chain(self.frame.iter().copied())
    }

    pub fn opened(&self) -> impl Iterator<Item = i64> {
        self.captures
            .iter()
            .flat_map(|capture| match capture {
                Capture::Box(reg) => std::slice::from_ref(reg),
                Capture::Table(regs) => regs.as_slice(),
                Capture::Value(_) => &[],
            })
            .chain(&self.frame)
            .copied()
    }
}

/// The source of a lifted child function.
#[derive(Debug)]
pub struct Func {
    pub lines: Vec<String>,
    /// The variables around it that the source mentions.
    pub captures: Vec<Name>,
    words: OnceCell<HashSet<Name>>,
}

impl Func {
    pub fn new(lines: Vec<String>, captures: Vec<Name>) -> Self {
        let mut new = Self {
            lines,
            captures: Vec::new(),
            words: OnceCell::new(),
        };
        let words = new.words();
        let captures = captures.into_iter().filter(|name| words.contains(name));
        new.captures = captures.collect();
        new
    }

    /// Identifiers in the source that are not a field after a dot.
    pub fn words(&self) -> &HashSet<Name> {
        self.words.get_or_init(|| {
            let mut words = HashSet::new();
            for line in &self.lines {
                let mut previous = ' ';
                let mut start = None;
                for (at, c) in line.char_indices() {
                    let word = c.is_alphanumeric() || c == '_';
                    if word && start.is_none() {
                        let head = c.is_ascii_alphabetic() || c == '_';
                        let free =
                            previous != '.' && !previous.is_alphanumeric() && previous != '_';
                        if head && free {
                            start = Some(at);
                        }
                    } else if !word && let Some(from) = start.take() {
                        add(&mut words, &line[from..at]);
                    }
                    previous = c;
                }
                if let Some(from) = start {
                    add(&mut words, &line[from..]);
                }
            }
            words
        })
    }
}

fn add(words: &mut HashSet<Name>, word: &str) {
    if !words.contains(word) {
        words.insert(word.into());
    }
}

#[derive(Clone, Debug)]
pub enum Tail {
    Temp(Name, i64),
    Vararg(i64),
    /// A call in the last position: `f(a, g())`.
    Call(E),
}

#[derive(Clone, Debug, Default)]
pub struct Multi {
    pub items: Vec<E>,
    pub tail: Option<Tail>,
}

impl Multi {
    pub fn one(value: E) -> Self {
        Self {
            items: vec![value],
            tail: None,
        }
    }

    pub fn only(&self) -> Option<&E> {
        match (&self.items[..], &self.tail) {
            ([value], None) => Some(value),
            _ => None,
        }
    }

    pub fn is_empty(&self) -> bool {
        self.items.is_empty() && self.tail.is_none()
    }
}

pub type Items = Vec<(Option<E>, E)>;

#[derive(Debug)]
pub enum Expr {
    Const(Val),
    Reg(i64),
    Pseudo(Name, i64),
    Global(Name),
    Upval(Up),
    Index(E, E),
    Bin(Op, E, E),
    Un(UnOp, E),
    TempVal(Name, i64),
    Vararg(i64),
    Count(Tail),
    /// A list of values whose length may be unknown.
    Pack(Multi),
    Closure(Rc<Closure>),
    /// Front end forms, replaced by `Table` and `Iterator`.
    NewTable(Items),
    GenIter(Option<Multi>),
    Call(E, Multi),
    Table(Items, Option<Tail>),
    Iterator(Vec<E>),
    /// A for loop as a resumable stepper: generic or not, variables, header.
    Stepper(bool, usize, Vec<E>),
    Func(Rc<Func>),
    Local(Name),
    Tail(Tail),
    /// An engine constant: its identity, then its source.
    Other(Name, Name),
}

pub fn nil() -> E {
    Rc::new(Expr::Const(Val::Nil))
}

pub fn int(value: i64) -> E {
    Rc::new(Expr::Const(Val::Int(value)))
}

pub fn global(name: &str) -> E {
    Rc::new(Expr::Global(name.into()))
}

pub fn local(name: &str) -> E {
    Rc::new(Expr::Local(name.into()))
}

pub fn bin(op: Op, a: E, b: E) -> E {
    Rc::new(Expr::Bin(op, a, b))
}

impl Expr {
    pub fn constant(&self) -> Option<&Val> {
        match self {
            Self::Const(value) => Some(value),
            _ => None,
        }
    }

    pub fn bytes(&self) -> Option<&[u8]> {
        match self {
            Self::Const(Val::Bytes(bytes)) => Some(bytes),
            _ => None,
        }
    }

    pub fn number(&self) -> Option<f64> {
        self.constant()?.number()
    }

    pub fn reg(&self) -> Option<i64> {
        match self {
            Self::Reg(reg) => Some(*reg),
            _ => None,
        }
    }

    pub fn local(&self) -> Option<&Name> {
        match self {
            Self::Local(name) => Some(name),
            _ => None,
        }
    }

    pub fn is_pseudo(&self, name: &str, depth: i64) -> bool {
        matches!(self, Self::Pseudo(n, d) if **n == *name && *d == depth)
    }

    pub fn is_global(&self, name: &str) -> bool {
        matches!(self, Self::Global(n) if **n == *name)
    }

    pub fn is_slot(&self) -> bool {
        matches!(self, Self::Reg(_) | Self::Pseudo(..))
    }
}

#[derive(Clone, Debug)]
pub struct Assign {
    pub targets: Vec<E>,
    pub values: Multi,
    /// A result list kept in a register: usually nothing reads it.
    pub pack: bool,
    pub local: bool,
}

impl Assign {
    pub fn new(targets: Vec<E>, values: Multi) -> Self {
        Self {
            targets,
            values,
            pack: false,
            local: false,
        }
    }

    /// `target = value`
    pub fn single(&self) -> Option<(&E, &E)> {
        match &self.targets[..] {
            [target] => Some((target, self.values.only()?)),
            _ => None,
        }
    }
}

#[derive(Clone, Debug)]
pub enum LoopKind {
    Forever,
    While(E),
    Repeat(E),
    For(E, Id),
    ForIn(Vec<E>, Id),
}

#[derive(Clone, Debug)]
pub enum Stmt {
    /// Front end forms of `Assign` and `Temp`.
    Set(E, E),
    Invoke(Name, E, Multi),
    Assign(Assign),
    /// Keeps all results of a call.
    Temp(Name, E),
    Call(E),
    SetList(E, i64, Multi),
    /// Evaluates the header of a loop: an index into `Function::loops`.
    ForPrep(Id),
    /// End of a captured local's scope; every close is distinct.
    Close(i64, usize),
    Local(Vec<Name>),
    Comment(String),
    If(E, Vec<Stmt>, Vec<Stmt>),
    Loop(LoopKind, Vec<Stmt>),
    Do(Vec<Stmt>),
    Break,
    Continue,
    Return(Option<Multi>),
    Error(String),
    Crash,
    Goto(Id),
}

impl Stmt {
    pub fn assign(target: E, value: E) -> Self {
        Self::Assign(Assign::new(vec![target], Multi::one(value)))
    }

    pub fn as_assign(&self) -> Option<&Assign> {
        match self {
            Self::Assign(assign) => Some(assign),
            _ => None,
        }
    }

    /// Marks a statement that was dropped.
    pub fn is_blank(&self) -> bool {
        matches!(self, Self::Comment(text) if text.is_empty())
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Kind {
    Goto,
    Cond,
    Return,
    Error,
    Crash,
    End,
    For,
    ForIn,
}

#[derive(Clone, Debug)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    pub kind: Kind,
    pub cond: Option<E>,
    pub succ: Vec<Id>,
    pub values: Option<Multi>,
    /// Variables and header of a `for` block.
    pub vars: Vec<E>,
    pub header: Id,
    pub error: String,
    pub preds: Vec<Id>,
    pub origin: Name,
    pub path: String,
}

impl Block {
    pub fn new(origin: Name) -> Self {
        Self {
            stmts: Vec::new(),
            kind: Kind::Goto,
            cond: None,
            succ: Vec::new(),
            values: None,
            vars: Vec::new(),
            header: 0,
            error: String::new(),
            preds: Vec::new(),
            origin,
            path: String::new(),
        }
    }

    pub fn is_loop(&self) -> bool {
        matches!(self.kind, Kind::For | Kind::ForIn)
    }

    /// The values this block returns.
    pub fn returned(&self) -> Option<&Multi> {
        self.values.as_ref().filter(|_| self.kind == Kind::Return)
    }
}

/// Blocks by id, from 1. A new id is the highest in use plus one, so id order
/// is creation order.
#[derive(Clone, Debug, Default)]
pub struct Blocks(Vec<Option<Block>>);

impl Blocks {
    pub fn add(&mut self, block: Block) -> Id {
        while self.0.last().is_some_and(Option::is_none) {
            self.0.pop();
        }
        if self.0.is_empty() {
            self.0.push(None);
        }
        self.0.push(Some(block));
        self.0.len() - 1
    }

    pub fn remove(&mut self, id: Id) -> Option<Block> {
        self.0.get_mut(id)?.take()
    }

    pub fn get(&self, id: Id) -> Option<&Block> {
        self.0.get(id)?.as_ref()
    }

    pub fn get_mut(&mut self, id: Id) -> Option<&mut Block> {
        self.0.get_mut(id)?.as_mut()
    }

    pub fn ids(&self) -> Vec<Id> {
        self.iter().map(|(id, _)| id).collect()
    }

    pub fn iter(&self) -> impl Iterator<Item = (Id, &Block)> {
        self.0
            .iter()
            .enumerate()
            .filter_map(|(id, block)| Some((id, block.as_ref()?)))
    }

    pub fn iter_mut(&mut self) -> impl Iterator<Item = (Id, &mut Block)> {
        self.0
            .iter_mut()
            .enumerate()
            .filter_map(|(id, block)| Some((id, block.as_mut()?)))
    }

    /// One more than the highest id that was ever in use.
    pub fn bound(&self) -> usize {
        self.0.len().max(1)
    }

    pub fn recompute_preds(&mut self) {
        let mut preds = vec![Vec::new(); self.bound()];
        for (id, block) in self.iter() {
            for &next in &block.succ {
                if self.get(next).is_some() {
                    preds[next].push(id);
                }
            }
        }
        for (id, block) in self.iter_mut() {
            block.preds = std::mem::take(&mut preds[id]);
        }
    }
}

impl std::ops::Index<Id> for Blocks {
    type Output = Block;

    fn index(&self, id: Id) -> &Block {
        self.0[id].as_ref().expect("removed block")
    }
}

impl std::ops::IndexMut<Id> for Blocks {
    fn index_mut(&mut self, id: Id) -> &mut Block {
        self.0[id].as_mut().expect("removed block")
    }
}

/// Header expressions of the function's loops, shared by the statement that
/// evaluates them and the loop that shows them.
pub type Loops = Vec<Vec<E>>;

pub struct Function {
    pub entry: Id,
    pub blocks: Blocks,
    pub loops: Loops,
    /// Upvalues that are copies: nothing changes them.
    pub fixed: HashSet<Up>,
}

// ---- what the symbolic walk gives

/// One instruction: statements, then how it ends.
pub struct Tree {
    pub stmts: Vec<Stmt>,
    pub end: End,
}

pub enum End {
    None,
    Error(String),
    /// The sides for a true and a false condition.
    Branch(E, Box<[Tree; 2]>),
    /// Goes on with another instruction.
    Next(usize),
    Return(Multi),
    Crash,
}

/// The instructions of a function, with where each comes from.
pub struct Code {
    pub entry: usize,
    pub nodes: Vec<(Name, Tree)>,
}

// ---- text that identifies equal code

/// C's `%.{precision}g`.
fn general(value: f64, precision: usize) -> String {
    let text = format!("{value:.*e}", precision - 1);
    let (mantissa, exponent) = text.split_once('e').unwrap();
    let exponent: i32 = exponent.parse().unwrap();
    let strip = |text: &str| {
        if text.contains('.') {
            text.trim_end_matches('0').trim_end_matches('.').to_owned()
        } else {
            text.to_owned()
        }
    };
    if exponent < -4 || exponent >= precision as i32 {
        let sign = if exponent < 0 { '-' } else { '+' };
        return format!("{}e{sign}{:02}", strip(mantissa), exponent.abs());
    }
    strip(&format!(
        "{value:.*}",
        (precision as i32 - 1 - exponent) as usize
    ))
}

pub fn number_text(value: &Val) -> String {
    match *value {
        Val::Int(value) => value.to_string(),
        Val::Float(value) if value.is_nan() => "nan".to_owned(),
        Val::Float(value) if value.is_infinite() => {
            if value > 0.0 { "inf" } else { "-inf" }.to_owned()
        }
        Val::Float(value) if value.fract() == 0.0 && value.abs() < 1e15 => {
            (value as i64).to_string()
        }
        Val::Float(value) => {
            let text = general(value, 14);
            if text.parse() == Ok(value) {
                text
            } else {
                general(value, 17)
            }
        }
        _ => unreachable!("not a number"),
    }
}

/// Writes code so that equal text means equal code.
pub struct Text(pub String);

impl Text {
    fn put(&mut self, args: std::fmt::Arguments<'_>) {
        self.0.write_fmt(args).unwrap();
    }

    fn constant(&mut self, value: &Val) {
        match value {
            Val::Nil => self.0.push_str("nil"),
            Val::Bool(value) => self.put(format_args!("{value}")),
            Val::Bytes(bytes) => {
                self.0.push('"');
                for &byte in &**bytes {
                    if (32..127).contains(&byte) && byte != b'"' && byte != b'\\' {
                        self.0.push(char::from(byte));
                    } else {
                        self.put(format_args!("\\{byte}"));
                    }
                }
                self.0.push('"');
            }
            number => self.0.push_str(&number_text(number)),
        }
    }

    fn tail(&mut self, tail: &Tail) {
        match tail {
            Tail::Temp(temp, start) => self.put(format_args!("T{temp}[{start}...]")),
            Tail::Vararg(start) => self.put(format_args!("vararg[{start}...]")),
            Tail::Call(call) => self.expr(call),
        }
    }

    pub fn multi(&mut self, multi: &Multi) {
        for (i, item) in multi.items.iter().enumerate() {
            if i != 0 {
                self.0.push_str(", ");
            }
            self.expr(item);
        }
        if let Some(tail) = &multi.tail {
            if !multi.items.is_empty() {
                self.0.push_str(", ");
            }
            self.tail(tail);
        }
    }

    pub fn expr(&mut self, expr: &Expr) {
        match expr {
            Expr::Const(value) => self.constant(value),
            Expr::Reg(reg) => self.put(format_args!("r{reg}")),
            Expr::Pseudo(name, depth) => self.put(format_args!("{name}_{depth}")),
            Expr::Global(name) | Expr::Local(name) => self.0.push_str(name),
            Expr::Upval(Up(index, None)) => self.put(format_args!("up{index}")),
            Expr::Upval(Up(index, Some(reg))) => self.put(format_args!("up{index}_{reg}")),
            Expr::Index(object, key) => {
                self.expr(object);
                self.0.push('[');
                self.expr(key);
                self.0.push(']');
            }
            Expr::Bin(op, a, b) => {
                self.0.push('(');
                self.expr(a);
                self.put(format_args!(" {op:?} "));
                self.expr(b);
                self.0.push(')');
            }
            Expr::Un(op, a) => {
                self.put(format_args!("({op:?} "));
                self.expr(a);
                self.0.push(')');
            }
            Expr::TempVal(temp, index) => self.put(format_args!("T{temp}[{index}]")),
            Expr::Vararg(index) => self.put(format_args!("vararg[{index}]")),
            Expr::Count(tail) => {
                self.0.push_str("#(");
                self.tail(tail);
                self.0.push(')');
            }
            Expr::Pack(multi) => {
                self.0.push_str("pack(");
                self.multi(multi);
                self.0.push(')');
            }
            Expr::Closure(closure) => self.0.push_str(&closure.text.borrow()),
            Expr::NewTable(_) => self.0.push_str("{}"),
            Expr::GenIter(args) => {
                self.0.push_str("geniter(");
                if let Some(args) = args {
                    self.multi(args);
                }
                self.0.push(')');
            }
            Expr::Other(text, _) => self.0.push_str(text),
            Expr::Tail(tail) => self.tail(tail),
            Expr::Call(..)
            | Expr::Table(..)
            | Expr::Iterator(_)
            | Expr::Stepper(..)
            | Expr::Func(_) => unreachable!("only front end forms are compared"),
        }
    }

    pub fn stmt(&mut self, stmt: &Stmt) {
        match stmt {
            Stmt::Set(target, value) => {
                self.expr(target);
                self.0.push_str(" = ");
                self.expr(value);
            }
            Stmt::Invoke(temp, function, args) => {
                self.put(format_args!("T{temp} = "));
                self.expr(function);
                self.0.push('(');
                self.multi(args);
                self.0.push(')');
            }
            Stmt::SetList(table, start, values) => {
                self.expr(table);
                self.put(format_args!("[{start}...] = "));
                self.multi(values);
            }
            Stmt::Close(_, id) => self.put(format_args!("close {id}")),
            _ => unreachable!("only front end forms are compared"),
        }
    }
}

pub fn expr_text(expr: &Expr) -> String {
    let mut text = Text(String::new());
    text.expr(expr);
    text.0
}

/// Calls `visit` with the span of each temp name written as `T<name>[` or
/// `T<name> =`.
pub fn temp_names(text: &str, mut visit: impl FnMut(usize, usize)) {
    let mut from = 0;
    while let Some(at) = text[from..].find('T') {
        let start = from + at + 1;
        let bound = text[..start - 1]
            .chars()
            .next_back()
            .is_none_or(|c| !(c.is_alphanumeric() || c == '_'));
        from = start;
        if !bound {
            continue;
        }
        let rest = &text[start..];
        let length = rest
            .find(|c: char| c.is_whitespace() || "[]=(),".contains(c))
            .unwrap_or(rest.len());
        let after = &rest[length..];
        if length != 0 && (after.starts_with('[') || after.starts_with(" =")) {
            visit(start, start + length);
            from = start + length;
        }
    }
}

/// Renames temps in front end code.
pub struct TempNames<'a> {
    pub names: &'a HashMap<Name, Name>,
    pub closures: HashSet<usize>,
}

impl TempNames<'_> {
    fn name(&self, name: &Name) -> Name {
        Rc::clone(self.names.get(name).unwrap_or(name))
    }

    fn tail(&self, tail: &Tail) -> Tail {
        match tail {
            Tail::Temp(temp, start) => Tail::Temp(self.name(temp), *start),
            other => other.clone(),
        }
    }

    pub fn multi(&mut self, multi: &Multi) -> Multi {
        Multi {
            items: multi.items.iter().map(|item| self.expr(item)).collect(),
            tail: multi.tail.as_ref().map(|tail| self.tail(tail)),
        }
    }

    pub fn expr(&mut self, expr: &E) -> E {
        Rc::new(match &**expr {
            Expr::TempVal(temp, index) => Expr::TempVal(self.name(temp), *index),
            Expr::Index(a, b) => Expr::Index(self.expr(a), self.expr(b)),
            Expr::Bin(op, a, b) => Expr::Bin(*op, self.expr(a), self.expr(b)),
            Expr::Un(op, a) => Expr::Un(*op, self.expr(a)),
            Expr::Count(tail) => Expr::Count(self.tail(tail)),
            Expr::Pack(multi) => Expr::Pack(self.multi(multi)),
            Expr::GenIter(Some(args)) => Expr::GenIter(Some(self.multi(args))),
            Expr::NewTable(items) => Expr::NewTable(
                items
                    .iter()
                    .map(|(key, value)| {
                        let key = key.as_ref().map(|key| self.expr(key));
                        (key, self.expr(value))
                    })
                    .collect(),
            ),
            Expr::Closure(closure) => {
                // Shared by every copy of the statement: rename it once.
                if self.closures.insert(closure.id) {
                    let old = Rc::clone(&closure.text.borrow());
                    let mut new = String::with_capacity(old.len());
                    let mut done = 0;
                    temp_names(&old, |start, end| {
                        new.push_str(&old[done..start]);
                        let name = &old[start..end];
                        new.push_str(self.names.get(name).map_or(name, |name| name));
                        done = end;
                    });
                    new.push_str(&old[done..]);
                    *closure.text.borrow_mut() = new.into();
                }
                return Rc::clone(expr);
            }
            _ => return Rc::clone(expr),
        })
    }

    pub fn stmt(&mut self, stmt: &mut Stmt) {
        match stmt {
            Stmt::Set(target, value) => {
                *target = self.expr(target);
                *value = self.expr(value);
            }
            Stmt::Invoke(temp, function, args) => {
                *temp = self.name(temp);
                *function = self.expr(function);
                *args = self.multi(args);
            }
            Stmt::SetList(table, _, values) => {
                *table = self.expr(table);
                *values = self.multi(values);
            }
            _ => {}
        }
    }
}

/// Every hidden VM variable inside front end code.
pub fn pseudos(expr: &Expr, found: &mut HashSet<(Name, i64)>) {
    let mut multi = |multi: &Multi| {
        for item in &multi.items {
            pseudos(item, found);
        }
    };
    match expr {
        Expr::Pack(values) | Expr::GenIter(Some(values)) => multi(values),
        Expr::Pseudo(name, depth) => {
            found.insert((Rc::clone(name), *depth));
        }
        Expr::Closure(closure) => found.extend(closure.pseudos.iter().cloned()),
        Expr::Index(a, b) | Expr::Bin(_, a, b) => {
            pseudos(a, found);
            pseudos(b, found);
        }
        Expr::Un(_, a) => pseudos(a, found),
        Expr::NewTable(items) => {
            for (key, value) in items {
                if let Some(key) = key {
                    pseudos(key, found);
                }
                pseudos(value, found);
            }
        }
        _ => {}
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn writes_numbers_like_the_front_end() {
        for (value, expected) in [
            (0.1, "0.1"),
            (1.0 / 3.0, "0.33333333333333331"),
            (1e15, "1e+15"),
            (-0.0, "0"),
            (123456789012.0, "123456789012"),
            (1.5e-7, "1.5e-07"),
            (1e100, "1e+100"),
            (0.00001, "1e-05"),
            (2.5, "2.5"),
        ] {
            assert_eq!(number_text(&Val::Float(value)), expected);
        }
    }

    #[test]
    fn finds_temp_names() {
        let mut found = Vec::new();
        let text = "T3_1_2 = f(T7[1], xT8[1], \"T\", T9[2...]) T = 1";
        temp_names(text, |start, end| found.push(&text[start..end]));
        assert_eq!(found, ["3_1_2", "7", "9"]);
    }
}
