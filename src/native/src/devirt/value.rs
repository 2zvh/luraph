//! Values of the symbolic walk: what the VM's own code computes with, and
//! expressions for everything only the running script knows.

use super::ast::{self, Decl};
use super::model::Model;
use super::shared::{Effects, Id, Known};
use crate::lower::{Name, Op, UnOp, Up};
use indexmap::IndexMap;
use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};
use std::fmt::Write;
use std::hash::{BuildHasherDefault, Hasher};
use std::rc::Rc;
use std::sync::atomic::{AtomicU32, Ordering};

// ---- hashing

/// A fast hash for small keys that nobody chooses to collide.
#[derive(Clone, Copy, Default)]
pub struct Fast(u64);

impl Fast {
    fn add(&mut self, word: u64) {
        self.0 = (self.0.rotate_left(5) ^ word).wrapping_mul(0x517c_c1b7_2722_0a95);
    }
}

impl Hasher for Fast {
    fn write(&mut self, bytes: &[u8]) {
        for chunk in bytes.chunks(8) {
            let mut word = [0; 8];
            word[..chunk.len()].copy_from_slice(chunk);
            self.add(u64::from_le_bytes(word));
        }
    }

    fn write_u8(&mut self, value: u8) {
        self.add(value.into());
    }

    fn write_u32(&mut self, value: u32) {
        self.add(value.into());
    }

    fn write_u64(&mut self, value: u64) {
        self.add(value);
    }

    fn write_i64(&mut self, value: i64) {
        self.add(value as u64);
    }

    fn write_usize(&mut self, value: usize) {
        self.add(value as u64);
    }

    fn write_isize(&mut self, value: isize) {
        self.add(value as u64);
    }

    fn finish(&self) -> u64 {
        self.0.rotate_left(26)
    }
}

type Build = BuildHasherDefault<Fast>;
pub type Map<K, V> = HashMap<K, V, Build>;
pub type Set<K> = HashSet<K, Build>;

// ---- control flow

/// Why the evaluation of VM code stopped.
#[derive(Debug)]
pub enum Stop {
    Break,
    Continue,
    Return(Multi),
    /// Reached a dispatch loop: an instruction boundary.
    Yield,
    /// The script ends here for good: LPH_CRASH().
    Crash,
    /// The walk cannot tell what this instruction does.
    Unsupported(String),
    /// Nothing can go on: the session ended.
    Fatal(anyhow::Error),
}

pub type Run<T> = Result<T, Stop>;

pub fn unsupported<T>(reason: impl Into<String>) -> Run<T> {
    Err(Stop::Unsupported(reason.into()))
}

// ---- concrete values

pub type Bytes = Rc<[u8]>;
pub type E = Rc<Expr>;

#[derive(Clone, Debug)]
pub enum Val {
    Nil,
    Bool(bool),
    Num(f64),
    Str(Bytes),
    Table(Rc<Table>),
    Buf(Rc<Buf>),
    Builtin(Name),
    /// A function of the VM source.
    Func(Rc<Func>),
    /// A function of the dump.
    Native(Rc<Native>),
    /// The register file: `R[n]` reads a register, writes assign it.
    Regs,
    /// getfenv(): its fields are globals.
    Env,
    /// The upvalue list of the function being lifted.
    Ups(Rc<HashSet<i64>>),
    /// An upvalue that holds the parent's whole register file.
    Frame(i64),
    /// An upvalue: shared ones are read as `box[a][box[b]]`.
    Boxed(i64),
    /// Luraph's table of open upvalue boxes, by register.
    OpenUps,
    /// A capture by reference of a register.
    RegBox(i64),
    /// The closure maker looked up for a prototype that exists only at run
    /// time: calling it gives the prototype.
    RuntimeMaker,
    /// `coroutine.wrap(helper)` of a generic for: its arguments once called.
    Iterator(Rc<RefCell<Option<Multi>>>),
    List(Rc<List>),
    Expr(E),
}

#[derive(Debug)]
pub struct Func {
    pub node: &'static ast::Function,
    pub env: Rc<Scope>,
}

#[derive(Debug)]
pub struct Native {
    pub id: i64,
    pub node: Cell<Option<&'static ast::Function>>,
    /// The prototype this closure runs, if it is one of the VM's.
    pub proto: Cell<Option<i64>>,
}

#[derive(Debug)]
pub struct Buf {
    pub id: u32,
    pub data: RefCell<Vec<u8>>,
}

static NEXT_ID: AtomicU32 = AtomicU32::new(1);

fn next_id() -> u32 {
    NEXT_ID.fetch_add(1, Ordering::Relaxed)
}

impl Buf {
    pub fn new(data: Vec<u8>) -> Rc<Self> {
        Rc::new(Self {
            id: next_id(),
            data: RefCell::new(data),
        })
    }
}

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum Key {
    Int(i64),
    Num(u64),
    Bool(bool),
    Str(Bytes),
    /// Any object, by identity.
    Ref(usize),
}

pub fn text_key(name: &str) -> Key {
    Key::Str(name.as_bytes().into())
}

/// The integer a number holds exactly.
pub fn whole(value: f64) -> Option<i64> {
    let int = value as i64;
    (int as f64 == value && value.abs() < 9.2e18).then_some(int)
}

impl Key {
    pub fn number(value: f64) -> Self {
        match whole(value) {
            Some(int) => Self::Int(int),
            None => Self::Num(value.to_bits()),
        }
    }

    /// No key for nil.
    pub fn of(value: &Val) -> Run<Option<Self>> {
        Ok(Some(match value {
            Val::Nil => return Ok(None),
            Val::Bool(value) => Self::Bool(*value),
            Val::Num(value) => Self::number(*value),
            Val::Str(text) => Self::Str(Rc::clone(text)),
            Val::Expr(expr) => {
                return unsupported(format!(
                    "symbolic table key on a concrete table: {}",
                    expr_text(expr)
                ));
            }
            other => Self::Ref(other.address()),
        }))
    }

    pub fn int(&self) -> Option<i64> {
        match self {
            Self::Int(value) => Some(*value),
            _ => None,
        }
    }

    pub fn val(&self) -> Option<Val> {
        Some(match self {
            Self::Int(value) => Val::Num(*value as f64),
            Self::Num(bits) => Val::Num(f64::from_bits(*bits)),
            Self::Bool(value) => Val::Bool(*value),
            Self::Str(text) => Val::Str(Rc::clone(text)),
            Self::Ref(_) => return None,
        })
    }
}

impl Val {
    pub fn str(text: &str) -> Self {
        Self::Str(text.as_bytes().into())
    }

    pub fn int(value: i64) -> Self {
        Self::Num(value as f64)
    }

    pub fn expr(expr: Expr) -> Self {
        Self::Expr(Rc::new(expr))
    }

    pub fn is_nil(&self) -> bool {
        matches!(self, Self::Nil)
    }

    pub fn sym(&self) -> Option<&E> {
        match self {
            Self::Expr(expr) => Some(expr),
            _ => None,
        }
    }

    pub fn is_sym(&self) -> bool {
        matches!(self, Self::Expr(_))
    }

    pub fn table(&self) -> Option<&Rc<Table>> {
        match self {
            Self::Table(table) => Some(table),
            _ => None,
        }
    }

    pub fn num(&self) -> Option<f64> {
        match self {
            Self::Num(value) => Some(*value),
            _ => None,
        }
    }

    /// The value of an integral number.
    pub fn as_int(&self) -> Option<i64> {
        self.num().and_then(whole)
    }

    /// nil, a boolean, a number or a string.
    pub fn is_plain(&self) -> bool {
        matches!(
            self,
            Self::Nil | Self::Bool(_) | Self::Num(_) | Self::Str(_)
        )
    }

    pub fn truthy(&self) -> bool {
        !matches!(self, Self::Nil | Self::Bool(false))
    }

    /// Identity of an object; values and tokens without one give zero.
    fn address(&self) -> usize {
        match self {
            Self::Table(table) => table.id as usize,
            Self::Buf(buf) => buf.id as usize,
            Self::Func(func) => Rc::as_ptr(func) as usize,
            Self::Native(native) => Rc::as_ptr(native) as usize,
            Self::List(list) => Rc::as_ptr(list) as usize,
            Self::Iterator(args) => Rc::as_ptr(args) as usize,
            Self::Expr(expr) => Rc::as_ptr(expr) as usize,
            Self::Frame(index) | Self::Boxed(index) | Self::RegBox(index) => *index as usize,
            Self::Builtin(_)
            | Self::Regs
            | Self::Env
            | Self::Ups(_)
            | Self::OpenUps
            | Self::RuntimeMaker
            | Self::Nil
            | Self::Bool(_)
            | Self::Num(_)
            | Self::Str(_) => 0,
        }
    }

    /// Raw equality, as `==` without metamethods.
    pub fn same(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Num(a), Self::Num(b)) => a == b,
            (Self::Str(a), Self::Str(b)) => a == b,
            (Self::Bool(a), Self::Bool(b)) => a == b,
            (Self::Builtin(a), Self::Builtin(b)) => a == b,
            _ => {
                std::mem::discriminant(self) == std::mem::discriminant(other)
                    && self.address() == other.address()
            }
        }
    }

    /// Equal, where a NaN equals itself.
    pub fn identical(&self, other: &Self) -> bool {
        matches!((self, other), (Self::Num(a), Self::Num(b)) if a.is_nan() && b.is_nan())
            || self.same(other)
    }

    /// A value the dump itself holds: fixed while the script runs.
    pub fn is_captured(&self) -> bool {
        match self {
            Self::Table(_) | Self::Builtin(_) | Self::Native(_) => true,
            Self::Expr(expr) => matches!(**expr, Expr::Opaque(..)),
            _ => self.is_plain(),
        }
    }
}

// ---- tables

#[derive(Debug)]
pub enum Jit {
    /// An entry of an LPH_JIT function's loop stack (`N = {..., N, ...}`);
    /// the link slot varies per loop. Its other slots are hidden variables of
    /// that depth. Depth 0 is the empty stack.
    Frame { link: Option<Key>, depth: i64 },
    /// The "prototype" of a function an LPH_JIT function defines: where it
    /// was made, and which outer locals it uses as upvalues.
    Proto {
        env: Rc<Scope>,
        upvalues: Vec<(Decl, i64)>,
    },
}

#[derive(Debug, Default)]
struct Items {
    /// The values of 1, 2, ...; nil where a key is absent.
    list: Vec<Val>,
    rest: IndexMap<Key, Val, Build>,
}

#[derive(Debug)]
pub struct Table {
    pub id: u32,
    /// Its number in the dump.
    pub tid: Option<i64>,
    pub jit: Option<Jit>,
    items: RefCell<Items>,
    /// Values from an index on, any number of them.
    open: RefCell<Option<(i64, Tail)>>,
}

impl Table {
    pub fn new(tid: Option<i64>, jit: Option<Jit>) -> Rc<Self> {
        Rc::new(Self {
            id: next_id(),
            tid,
            jit,
            items: RefCell::default(),
            open: RefCell::default(),
        })
    }

    pub fn empty() -> Rc<Self> {
        Self::new(None, None)
    }

    pub fn depth(&self) -> Option<i64> {
        match self.jit {
            Some(Jit::Frame { depth, .. }) => Some(depth),
            _ => None,
        }
    }

    pub fn int(&self, index: i64) -> Val {
        let items = self.items.borrow();
        if index >= 1
            && let Some(value) = items.list.get(index as usize - 1)
        {
            return value.clone();
        }
        if let Some(value) = items.rest.get(&Key::Int(index)) {
            return value.clone();
        }
        match &*self.open.borrow() {
            Some((start, tail)) if index >= *start => tail.at(index - start + 1),
            _ => Val::Nil,
        }
    }

    /// Puts the values of a list at `start`, whose length may be unknown.
    pub fn append(&self, start: i64, values: &List) {
        for (index, value) in (start..).zip(values.items.borrow().iter()) {
            self.set(Key::Int(index), value.clone());
        }
        let next = start + values.items.borrow().len() as i64;
        let tail = values.tail.clone();
        self.open.replace(tail.map(|tail| (next, tail)));
    }

    /// Whether it may have more values than the ones it lists.
    pub fn is_open(&self) -> bool {
        self.open.borrow().is_some()
    }

    pub fn get(&self, key: &Key) -> Val {
        match key {
            Key::Int(index) => self.int(*index),
            _ => self
                .items
                .borrow()
                .rest
                .get(key)
                .cloned()
                .unwrap_or(Val::Nil),
        }
    }

    pub fn set(&self, key: Key, value: Val) {
        if let Key::Int(index) = key
            && let Some((start, tail)) = self.open.take()
        {
            // The values before it stay what they were.
            let skipped = (index + 1 - start).max(0);
            for at in 1..skipped {
                self.set(Key::Int(start + at - 1), tail.at(at));
            }
            let next = (start + skipped, tail.skip(skipped));
            self.open.replace(Some(next));
        }
        let mut items = self.items.borrow_mut();
        let Items { list, rest } = &mut *items;
        if let Key::Int(index) = key
            && index >= 1
        {
            let at = index as usize - 1;
            if let Some(slot) = list.get_mut(at) {
                *slot = value;
                return;
            }
            if at == list.len() && !value.is_nil() {
                rest.shift_remove(&key);
                list.push(value);
                while !rest.is_empty()
                    && let Some(next) = rest.shift_remove(&Key::Int(list.len() as i64 + 1))
                {
                    list.push(next);
                }
                return;
            }
        }
        if value.is_nil() {
            rest.shift_remove(&key);
        } else {
            rest.insert(key, value);
        }
    }

    /// The array of a dump, with its holes.
    pub fn fill(&self, list: Vec<Val>) {
        self.items.borrow_mut().list = list;
    }

    /// `#t`
    pub fn length(&self) -> i64 {
        let items = self.items.borrow();
        let end = items.list.iter().position(Val::is_nil);
        end.unwrap_or(items.list.len()) as i64
    }

    pub fn entries(&self) -> Vec<(Key, Val)> {
        let items = self.items.borrow();
        let list = items
            .list
            .iter()
            .enumerate()
            .filter(|(_, value)| !value.is_nil())
            .map(|(at, value)| (Key::Int(at as i64 + 1), value.clone()));
        let rest = items.rest.iter();
        list.chain(rest.map(|(key, value)| (key.clone(), value.clone())))
            .collect()
    }

    pub fn values(&self) -> Vec<Val> {
        self.entries().into_iter().map(|(_, value)| value).collect()
    }

    /// The tables it holds, by key.
    pub fn tables(&self) -> Vec<(Key, Rc<Self>)> {
        let items = self.items.borrow();
        let mut found = Vec::new();
        for (at, value) in items.list.iter().enumerate() {
            if let Val::Table(table) = value {
                found.push((Key::Int(at as i64 + 1), Rc::clone(table)));
            }
        }
        for (key, value) in &items.rest {
            if let Val::Table(table) = value {
                found.push((key.clone(), Rc::clone(table)));
            }
        }
        found
    }

    pub fn is_empty(&self) -> bool {
        let items = self.items.borrow();
        !self.is_open() && items.rest.is_empty() && items.list.iter().all(Val::is_nil)
    }

    pub fn clear(&self) {
        let items = (self.items.take(), self.open.take());
        drop(items);
    }
}

/// Integers in a table that also holds the register file: a box
/// `{[4]=registers, [7]=index}` made in place.
pub fn register_box(value: &Val) -> Option<Vec<i64>> {
    let values = value.table()?.values();
    values
        .iter()
        .any(|value| matches!(value, Val::Regs))
        .then(|| values.iter().filter_map(Val::as_int).collect())
}

// ---- lists of values

#[derive(Clone, Debug)]
pub enum Tail {
    /// The results of a call, from a position on.
    Temp(Name, i64),
    Vararg(i64),
}

impl Tail {
    /// Its value at a position, from 1.
    pub fn at(&self, index: i64) -> Val {
        Val::expr(match self {
            Self::Temp(name, start) => Expr::TempVal(Rc::clone(name), start + index - 1),
            Self::Vararg(start) => Expr::Vararg(start + index - 1),
        })
    }

    pub fn skip(&self, count: i64) -> Self {
        match self {
            Self::Temp(name, start) => Self::Temp(Rc::clone(name), start + count),
            Self::Vararg(start) => Self::Vararg(start + count),
        }
    }
}

/// Values of a call or of `...`: known ones, then perhaps any number more.
#[derive(Clone, Debug, Default)]
pub struct Multi {
    pub items: Vec<Val>,
    pub tail: Option<Tail>,
}

impl Multi {
    pub fn new(items: Vec<Val>) -> Self {
        Self { items, tail: None }
    }

    pub fn tail(tail: Tail) -> Self {
        Self {
            items: Vec::new(),
            tail: Some(tail),
        }
    }

    pub fn first(&self) -> Val {
        self.at(1)
    }

    /// The value at a position, from 1.
    pub fn at(&self, index: i64) -> Val {
        if let Some(value) = self.items.get(index as usize - 1) {
            return value.clone();
        }
        self.tail
            .as_ref()
            .map_or(Val::Nil, |tail| tail.at(index - self.items.len() as i64))
    }

    /// Exactly `count` values.
    pub fn adjust(mut self, count: usize) -> Vec<Val> {
        self.items.truncate(count);
        let known = self.items.len();
        for index in known..count {
            let value = match &self.tail {
                Some(tail) => tail.at((index - known) as i64 + 1),
                None => Val::Nil,
            };
            self.items.push(value);
        }
        self.items
    }
}

/// A list packed by `table.pack` or `{...}`, whose length may be unknown:
/// `tail` follows `items`.
#[derive(Debug)]
pub struct List {
    pub items: RefCell<Vec<Val>>,
    pub tail: Option<Tail>,
    /// The field with the length: "n", or a register after the last value.
    pub count: Option<Key>,
    pub extra: RefCell<Vec<(Key, Val)>>,
}

impl List {
    pub fn new(items: Vec<Val>, tail: Option<Tail>, count: Option<Key>) -> Rc<Self> {
        Rc::new(Self {
            items: RefCell::new(items),
            tail,
            count,
            extra: RefCell::default(),
        })
    }

    pub fn length(&self) -> Val {
        let known = self.items.borrow().len() as f64;
        let Some(tail) = &self.tail else {
            return Val::Num(known);
        };
        let rest = Rc::new(Expr::Count(tail.clone()));
        if known == 0.0 {
            return Val::Expr(rest);
        }
        Val::expr(Expr::Bin(Op::Add, rest, constant(Val::Num(known))))
    }
}

// ---- expressions

/// Not a value read before: whatever the register holds.
pub const LATEST: u32 = u32::MAX;

#[derive(Debug)]
pub struct Reg {
    pub n: i64,
    /// How many writes of the register this instruction had made before.
    pub version: u32,
    /// Reads the register as an unsigned 32-bit integer.
    pub unsigned: bool,
}

#[derive(Debug)]
pub enum Expr {
    Const(Val),
    Reg(Reg),
    /// Hidden VM state: the variables of for loops, per loop depth.
    Pseudo(Name, i64),
    Global(Name),
    /// The caller's register file as an argument: decryptors store into it.
    FrameArg,
    Upval(Up),
    Index(E, E),
    Bin(Op, E, E),
    Un(UnOp, E),
    TempVal(Name, i64),
    Vararg(i64),
    Count(Tail),
    List(Rc<List>),
    Closure(Rc<Closure>),
    NewTable(Vec<(Option<E>, E)>),
    GenIter(Option<Args>),
    /// A constant that is not decoded yet.
    Missing(Option<Key>),
    /// v14: a field, by its text, of a table that the dump does not have.
    Unresolved(Name),
    /// An engine value, with its source.
    Opaque(Name, Name),
    Vector([f64; 3]),
    /// `box[k]` of an upvalue: half of an access to a shared one, or a field
    /// of one captured by value.
    BoxPart(i64, Key),
}

/// Arguments and results in emitted code.
#[derive(Clone, Debug, Default)]
pub struct Args {
    pub items: Vec<E>,
    pub tail: Option<Tail>,
}

pub fn constant(value: Val) -> E {
    Rc::new(Expr::Const(value))
}

pub fn reg(n: i64) -> E {
    Rc::new(Expr::Reg(Reg {
        n,
        version: LATEST,
        unsigned: false,
    }))
}

pub fn global(name: &str) -> E {
    Rc::new(Expr::Global(name.into()))
}

pub fn bin(op: Op, a: E, b: E) -> E {
    Rc::new(Expr::Bin(op, a, b))
}

impl Expr {
    pub fn reg(&self) -> Option<i64> {
        match self {
            Self::Reg(reg) => Some(reg.n),
            _ => None,
        }
    }

    /// The register whose value this is, unchanged.
    pub fn copied_reg(&self) -> Option<i64> {
        match self {
            Self::Reg(reg) if !reg.unsigned => Some(reg.n),
            _ => None,
        }
    }

    pub fn constant(&self) -> Option<&Val> {
        match self {
            Self::Const(value) => Some(value),
            _ => None,
        }
    }

    /// The expressions directly inside. Closures keep theirs to themselves.
    pub fn parts(&self) -> Vec<&E> {
        match self {
            Self::Index(a, b) | Self::Bin(_, a, b) => vec![a, b],
            Self::Un(_, a) => vec![a],
            Self::NewTable(items) => items
                .iter()
                .flat_map(|(key, value)| key.iter().chain([value]))
                .collect(),
            _ => Vec::new(),
        }
    }

    pub fn any(&self, test: &mut impl FnMut(&Self) -> bool) -> bool {
        test(self) || self.parts().iter().any(|part| part.any(test))
    }

    pub fn is_missing(&self) -> bool {
        self.any(&mut |expr| matches!(expr, Self::Missing(_) | Self::Unresolved(_)))
    }

    /// The registers it reads.
    pub fn registers(&self) -> Vec<i64> {
        let mut found = Vec::new();
        self.any(&mut |expr| {
            found.extend(expr.reg());
            false
        });
        found
    }
}

// ---- closures

#[derive(Clone, Debug)]
pub enum Proto {
    Table(Rc<Table>),
    /// Plain Luau text, made by a function that Luraph left as it is.
    Source(Rc<Source>),
}

impl Proto {
    pub fn table(&self) -> Option<&Rc<Table>> {
        match self {
            Self::Table(table) => Some(table),
            Self::Source(_) => None,
        }
    }
}

/// A plain function that uses locals of the function that made it.
#[derive(Debug)]
pub struct Source {
    pub text: String,
    /// Parts of the text, as byte offsets, and what they stand for.
    pub parts: Vec<(usize, usize, Part)>,
}

#[derive(Debug)]
pub enum Part {
    Reg(i64),
    Global(Name),
}

/// A function the lifted code creates.
#[derive(Debug)]
pub struct Closure {
    pub proto: Proto,
    pub upvalues: Vec<Val>,
    /// The interpreter that runs it, when it is not its parent's.
    pub model: Option<&'static Model>,
    /// The table its interpreter keeps its state in, if not the parent's.
    pub state: Option<Rc<Table>>,
    /// Its number among the closures of its parent.
    pub id: Cell<usize>,
    pub key: RefCell<Option<Id>>,
    /// What it did in the last lift.
    pub effects: RefCell<Option<Rc<Effects>>>,
    /// What its upvalues and arguments hold whenever it runs.
    pub known: RefCell<Known>,
    /// Registers used through captured frames, by upvalue.
    pub frame: RefCell<Rc<HashMap<i64, HashSet<i64>>>>,
    /// Its call was evaluated, so the closure itself is not needed.
    pub evaluated: Cell<bool>,
}

impl Closure {
    pub fn new(
        proto: Proto,
        upvalues: Vec<Val>,
        model: Option<&'static Model>,
        state: Option<Rc<Table>>,
    ) -> Rc<Self> {
        Rc::new(Self {
            proto,
            upvalues,
            model,
            state,
            id: Cell::default(),
            key: RefCell::default(),
            effects: RefCell::default(),
            known: RefCell::default(),
            frame: RefCell::default(),
            evaluated: Cell::new(false),
        })
    }

    /// The upvalues, numbered from 1.
    pub fn numbered(&self) -> impl Iterator<Item = (i64, &Val)> {
        (1..).zip(&self.upvalues)
    }

    /// The upvalues that hold a whole register file.
    pub fn frames(&self) -> Vec<i64> {
        self.numbered()
            .filter(|(_, value)| matches!(value, Val::Regs | Val::Frame(_)))
            .map(|(index, _)| index)
            .collect()
    }

    /// Whether it uses the registers of its parent themselves: others get boxes
    /// for those that change, and copies.
    pub fn by_reference(&self) -> bool {
        self.proto.table().is_none_or(|table| table.jit.is_some())
    }
}

// ---- scopes

#[derive(Debug, Default)]
pub struct Log {
    /// Read before this run of the scope wrote them.
    pub read_first: HashSet<Decl>,
    pub written: HashSet<Decl>,
}

/// Local variables, by declaration.
#[derive(Debug, Default)]
pub struct Scope {
    pub vars: RefCell<Map<Decl, Val>>,
    pub varargs: RefCell<Option<Multi>>,
    pub parent: Option<Rc<Self>>,
    /// Records the uses of its variables, when there is one.
    pub log: RefCell<Option<Log>>,
}

impl Scope {
    pub fn new(parent: Option<&Rc<Self>>) -> Rc<Self> {
        Rc::new(Self {
            parent: parent.cloned(),
            ..Self::default()
        })
    }

    /// A scope beside this one, with its variables.
    pub fn duplicate(&self) -> Rc<Self> {
        Rc::new(Self {
            vars: self.vars.clone(),
            varargs: self.varargs.clone(),
            parent: self.parent.clone(),
            log: RefCell::default(),
        })
    }

    fn chain(&self) -> impl Iterator<Item = &Self> {
        std::iter::successors(Some(self), |scope| scope.parent.as_deref())
    }

    pub fn holder(&self, decl: Decl) -> Option<&Self> {
        self.chain()
            .find(|scope| scope.vars.borrow().contains_key(&decl))
    }

    /// The variable in this very scope.
    pub fn own(&self, decl: Decl) -> Option<Val> {
        let value = self.vars.borrow().get(&decl).cloned()?;
        if let Some(log) = &mut *self.log.borrow_mut()
            && !log.written.contains(&decl)
        {
            log.read_first.insert(decl);
        }
        Some(value)
    }

    pub fn get(&self, decl: Decl) -> Option<Val> {
        self.chain().find_map(|scope| scope.own(decl))
    }

    /// Declares a variable here.
    pub fn declare(&self, decl: Decl, value: Val) {
        if let Some(log) = &mut *self.log.borrow_mut() {
            log.written.insert(decl);
        }
        self.vars.borrow_mut().insert(decl, value);
    }

    /// Assigns a variable where it is declared, or declares it here.
    pub fn set(&self, decl: Decl, value: Val) {
        self.holder(decl).unwrap_or(self).declare(decl, value);
    }

    pub fn varargs(&self) -> Option<Multi> {
        self.chain()
            .find_map(|scope| scope.varargs.borrow().clone())
    }
}

// ---- text, for messages and to compare expressions

pub fn number_text(value: f64) -> String {
    use crate::lower::{Constant, number_text};
    match whole(value) {
        Some(int) => int.to_string(),
        None if value.is_nan() => "nan".to_owned(),
        None if value.is_infinite() => if value > 0.0 { "inf" } else { "-inf" }.to_owned(),
        None => number_text(&Constant::Float(value)),
    }
}

/// The name luau-ast gives an operator.
fn operator(op: Op) -> &'static str {
    match op {
        Op::Add => "Add",
        Op::Sub => "Sub",
        Op::Mul => "Mul",
        Op::Div => "Div",
        Op::FloorDiv => "FloorDiv",
        Op::Mod => "Mod",
        Op::Pow => "Pow",
        Op::Concat => "Concat",
        Op::Eq => "CompareEq",
        Op::Ne => "CompareNe",
        Op::Lt => "CompareLt",
        Op::Le => "CompareLe",
        Op::Gt => "CompareGt",
        Op::Ge => "CompareGe",
        Op::And => "And",
        Op::Or => "Or",
    }
}

struct Printer {
    out: String,
    /// Writes the temps of every instruction alike.
    anonymous: bool,
}

impl Printer {
    fn put(&mut self, args: std::fmt::Arguments<'_>) {
        self.out.write_fmt(args).unwrap();
    }

    fn temp(&mut self, name: &str) {
        let name = if self.anonymous {
            name.rsplit('_').next().unwrap_or(name)
        } else {
            name
        };
        self.put(format_args!("T{name}"));
    }

    fn tail(&mut self, tail: &Tail) {
        match tail {
            Tail::Temp(name, start) => {
                self.temp(name);
                self.put(format_args!("[{start}...]"));
            }
            Tail::Vararg(start) => self.put(format_args!("vararg[{start}...]")),
        }
    }

    fn multi(&mut self, items: &[Val], tail: Option<&Tail>) {
        for (at, item) in items.iter().enumerate() {
            if at > 0 {
                self.out.push_str(", ");
            }
            self.val(item);
        }
        if let Some(tail) = tail {
            if !items.is_empty() {
                self.out.push_str(", ");
            }
            self.tail(tail);
        }
    }

    fn val(&mut self, value: &Val) {
        match value {
            Val::Nil => self.out.push_str("nil"),
            Val::Bool(value) => self.put(format_args!("{value}")),
            Val::Num(value) => self.out.push_str(&number_text(*value)),
            Val::Str(text) => {
                self.out.push('"');
                for &byte in text.iter() {
                    match byte {
                        b'"' | b'\\' => self.put(format_args!("\\{byte}")),
                        b' '..=b'~' => self.out.push(char::from(byte)),
                        _ => self.put(format_args!("\\{byte}")),
                    }
                }
                self.out.push('"');
            }
            Val::Table(table) => {
                self.out.push('{');
                for (at, (key, value)) in table.entries().iter().enumerate() {
                    if at > 0 {
                        self.out.push_str(", ");
                    }
                    if self.out.len() > 2000 {
                        self.out.push_str("...");
                        break;
                    }
                    self.key(key);
                    self.out.push('=');
                    if let Val::Table(inner) = value {
                        self.put(format_args!("table {:?}", inner.tid));
                    } else {
                        self.val(value);
                    }
                }
                self.out.push('}');
            }
            Val::Buf(_) => self.out.push_str("<buffer>"),
            Val::Builtin(name) => self.out.push_str(name),
            Val::Func(_) => self.out.push_str("<function>"),
            Val::Native(native) => self.put(format_args!("<function #{}>", native.id)),
            Val::Regs => self.out.push_str("REGS"),
            Val::Env => self.out.push_str("ENV"),
            Val::Ups(_) => self.out.push_str("<upvalues>"),
            Val::Frame(index) => self.put(format_args!("frame({index})")),
            Val::Boxed(index) => self.put(format_args!("upvalue({index})")),
            Val::OpenUps => self.out.push_str("<open upvalues>"),
            Val::RegBox(reg) => self.put(format_args!("box(r{reg})")),
            Val::RuntimeMaker => self.out.push_str("<closure maker>"),
            Val::Iterator(_) => self.out.push_str("<iterator>"),
            Val::List(list) => self.list(list),
            Val::Expr(expr) => self.expr(expr),
        }
    }

    fn key(&mut self, key: &Key) {
        match key.val() {
            Some(value) => self.val(&value),
            None => self.out.push_str("<object>"),
        }
    }

    fn list(&mut self, list: &List) {
        self.out.push_str("pack(");
        self.multi(&list.items.borrow(), list.tail.as_ref());
        self.out.push(')');
    }

    fn expr(&mut self, expr: &Expr) {
        match expr {
            Expr::Const(value) => self.val(value),
            Expr::Reg(reg) => self.put(format_args!("r{}", reg.n)),
            Expr::Pseudo(name, depth) => self.put(format_args!("{name}_{depth}")),
            Expr::Global(name) => self.out.push_str(name),
            Expr::FrameArg => self.out.push_str(FRAME_ARG),
            Expr::Upval(Up(index, None)) => self.put(format_args!("up{index}")),
            Expr::Upval(Up(index, Some(reg))) => self.put(format_args!("up{index}.{reg}")),
            Expr::Index(object, key) => {
                self.expr(object);
                self.out.push('[');
                self.expr(key);
                self.out.push(']');
            }
            Expr::Bin(op, a, b) => {
                self.out.push('(');
                self.expr(a);
                self.put(format_args!(" {} ", operator(*op)));
                self.expr(b);
                self.out.push(')');
            }
            Expr::Un(op, a) => {
                self.put(format_args!("({op:?} "));
                self.expr(a);
                self.out.push(')');
            }
            Expr::TempVal(name, index) => {
                self.temp(name);
                self.put(format_args!("[{index}]"));
            }
            Expr::Vararg(index) => self.put(format_args!("vararg[{index}]")),
            Expr::Count(tail) => {
                self.out.push_str("#(");
                self.tail(tail);
                self.out.push(')');
            }
            Expr::List(list) => self.list(list),
            Expr::Closure(closure) => {
                let tid = closure.proto.table().and_then(|table| table.tid);
                self.put(format_args!("closure(#{}, ups=[", tid.unwrap_or(-1)));
                self.multi(&closure.upvalues, None);
                self.out.push_str("])");
            }
            Expr::NewTable(_) => self.out.push_str("{}"),
            Expr::GenIter(args) => {
                self.out.push_str("geniter(");
                for arg in args.iter().flat_map(|args| &args.items) {
                    self.expr(arg);
                    self.out.push_str(", ");
                }
                self.out.push(')');
            }
            Expr::Missing(slot) => {
                self.out.push_str("MISSING[");
                match slot {
                    Some(slot) => self.key(slot),
                    None => self.out.push_str("None"),
                }
                self.out.push(']');
            }
            Expr::Unresolved(slot) => self.put(format_args!("MISSING[{slot}]")),
            Expr::Opaque(kind, source) if source.is_empty() => self.put(format_args!("<{kind}>")),
            Expr::Opaque(_, source) => self.out.push_str(source),
            Expr::Vector([x, y, z]) => {
                let [x, y, z] = [x, y, z].map(|part| number_text(*part));
                self.put(format_args!("vector({x}, {y}, {z})"));
            }
            Expr::BoxPart(index, key) => {
                self.put(format_args!("upvalue({index})["));
                self.key(key);
                self.out.push(']');
            }
        }
    }
}

pub const FRAME_ARG: &str = "nil --[[ the caller's registers ]]";

pub fn val_text(value: &Val) -> String {
    let mut printer = Printer {
        out: String::new(),
        anonymous: false,
    };
    printer.val(value);
    printer.out
}

pub fn expr_text(expr: &Expr) -> String {
    let mut printer = Printer {
        out: String::new(),
        anonymous: false,
    };
    printer.expr(expr);
    printer.out
}

/// The same text for lists that only differ in the names of temps.
pub fn list_shape(list: &List) -> Name {
    let mut printer = Printer {
        out: String::new(),
        anonymous: true,
    };
    printer.list(list);
    if let Some(Key::Int(count)) = list.count {
        printer.put(format_args!("@{count}"));
    }
    printer.out.into()
}
