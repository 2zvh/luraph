//! Rebuilds expressions from the walk's one-operation-per-statement code:
//! copies, single uses, call results, constants and table constructors.

use super::fold;
use super::ir::*;
use super::render::same_path;
use crate::dataflow;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

// ---- visiting

#[derive(Clone, Copy)]
pub enum Node<'a> {
    Expr(&'a E),
    Tail(&'a Tail),
    /// A register a child function reads.
    Captured(i64),
}

impl<'a> Node<'a> {
    pub fn expr(self) -> Option<&'a E> {
        match self {
            Self::Expr(expr) => Some(expr),
            _ => None,
        }
    }

    pub fn is_reg(self, reg: i64) -> bool {
        match self {
            Self::Expr(expr) => expr.reg() == Some(reg),
            Self::Captured(captured) => captured == reg,
            Self::Tail(_) => false,
        }
    }

    pub fn is_call(self) -> bool {
        matches!(self, Self::Expr(expr) if matches!(**expr, Expr::Call(..)))
    }

    pub fn is_closure(self) -> bool {
        matches!(self, Self::Expr(expr) if matches!(**expr, Expr::Closure(_)))
    }
}

type Test<'t, 'a> = &'t mut dyn FnMut(Node<'a>) -> bool;

/// Whether `test` holds for a node of `expr`: parents first, last child first.
pub fn any<'a>(expr: &'a E, test: Test<'_, 'a>) -> bool {
    if let Expr::Tail(tail) = &**expr {
        return any_tail(tail, test);
    }
    if test(Node::Expr(expr)) {
        return true;
    }
    match &**expr {
        Expr::Index(a, b) | Expr::Bin(_, a, b) => any(b, test) || any(a, test),
        Expr::Un(_, a) => any(a, test),
        Expr::Call(function, args) => any_multi(args, test) || any(function, test),
        Expr::Pack(values) | Expr::GenIter(Some(values)) => any_multi(values, test),
        Expr::Count(tail) => any_tail(tail, test),
        Expr::NewTable(items) => any_item(items, test),
        Expr::Table(items, tail) => {
            tail.as_ref().is_some_and(|tail| any_tail(tail, test)) || any_item(items, test)
        }
        Expr::Iterator(args) | Expr::Stepper(_, _, args) => {
            args.iter().rev().any(|arg| any(arg, test))
        }
        Expr::Closure(closure) => closure.values().rev().any(|reg| test(Node::Captured(reg))),
        _ => false,
    }
}

pub fn any_tail<'a>(tail: &'a Tail, test: Test<'_, 'a>) -> bool {
    test(Node::Tail(tail))
        || match tail {
            Tail::Call(call) => any(call, test),
            _ => false,
        }
}

fn any_item<'a>(items: &'a Items, test: Test<'_, 'a>) -> bool {
    items
        .iter()
        .rev()
        .any(|(key, value)| any(value, test) || key.as_ref().is_some_and(|key| any(key, test)))
}

fn any_multi<'a>(values: &'a Multi, test: Test<'_, 'a>) -> bool {
    values
        .tail
        .as_ref()
        .is_some_and(|tail| any_tail(tail, test))
        || values.items.iter().rev().any(|item| any(item, test))
}

pub fn walk<'a>(expr: &'a E, visit: &mut dyn FnMut(Node<'a>)) {
    any(expr, &mut |node| {
        visit(node);
        false
    });
}

/// The expressions and tails of a value list, in order.
pub fn parts(values: &Multi) -> impl Iterator<Item = Part<'_>> {
    values
        .items
        .iter()
        .map(Part::Expr)
        .chain(values.tail.as_ref().map(Part::Tail))
}

#[derive(Clone, Copy)]
pub enum Part<'a> {
    Expr(&'a E),
    Tail(&'a Tail),
}

impl<'a> Part<'a> {
    pub fn any(self, test: Test<'_, 'a>) -> bool {
        match self {
            Self::Expr(expr) => any(expr, test),
            Self::Tail(tail) => any_tail(tail, test),
        }
    }

    pub fn walk(self, visit: &mut dyn FnMut(Node<'a>)) {
        self.any(&mut |node| {
            visit(node);
            false
        });
    }
}

pub fn calls(expr: &E) -> bool {
    any(expr, &mut |node| node.is_call())
}

/// Assigned as a whole, without reading anything.
pub fn plain_target(target: &E) -> bool {
    target.is_slot() || target.local().is_some()
}

/// What a statement evaluates itself, without its nested blocks.
pub fn stmt_parts<'a>(stmt: &'a Stmt, loops: &'a Loops) -> Vec<Part<'a>> {
    match stmt {
        Stmt::Assign(assign) => assign
            .targets
            .iter()
            .filter(|target| !plain_target(target))
            .map(Part::Expr)
            .chain(parts(&assign.values))
            .collect(),
        Stmt::Set(target, value) => [target, value]
            .into_iter()
            .skip(usize::from(plain_target(target)))
            .map(Part::Expr)
            .collect(),
        Stmt::Invoke(_, function, args) => std::iter::once(Part::Expr(function))
            .chain(parts(args))
            .collect(),
        Stmt::Temp(_, call) | Stmt::Call(call) => vec![Part::Expr(call)],
        Stmt::SetList(table, _, values) => std::iter::once(Part::Expr(table))
            .chain(parts(values))
            .collect(),
        Stmt::ForPrep(header) => loops[*header].iter().map(Part::Expr).collect(),
        Stmt::If(cond, ..) => vec![Part::Expr(cond)],
        Stmt::Loop(kind, _) => match kind {
            LoopKind::Forever => Vec::new(),
            LoopKind::While(cond) | LoopKind::Repeat(cond) => vec![Part::Expr(cond)],
            LoopKind::For(_, header) | LoopKind::ForIn(_, header) => {
                loops[*header].iter().map(Part::Expr).collect()
            }
        },
        Stmt::Return(Some(values)) => parts(values).collect(),
        _ => Vec::new(),
    }
}

pub fn block_parts(block: &Block) -> impl Iterator<Item = Part<'_>> {
    block
        .cond
        .iter()
        .map(Part::Expr)
        .chain(block.returned().into_iter().flat_map(parts))
}

// ---- rebuilding

/// A replacement for some nodes; None keeps the node and visits its children.
pub trait Map {
    fn expr(&mut self, expr: &E) -> Option<E>;

    fn tail(&mut self, _tail: &Tail) -> Option<Tail> {
        None
    }
}

impl<F: FnMut(&E) -> Option<E>> Map for F {
    fn expr(&mut self, expr: &E) -> Option<E> {
        self(expr)
    }
}

/// Rebuilds an expression. Composite nodes are always new; leaves are shared.
pub fn map_expr(expr: &E, map: &mut impl Map) -> E {
    map.expr(expr).unwrap_or_else(|| map_children(expr, map))
}

pub fn map_children(expr: &E, map: &mut impl Map) -> E {
    Rc::new(match &**expr {
        Expr::Index(a, b) => Expr::Index(map_expr(a, map), map_expr(b, map)),
        Expr::Bin(op, a, b) => Expr::Bin(*op, map_expr(a, map), map_expr(b, map)),
        Expr::Un(op, a) => Expr::Un(*op, map_expr(a, map)),
        Expr::Call(function, args) => {
            let function = map_expr(function, map);
            Expr::Call(function, map_multi(args, map))
        }
        Expr::Table(items, tail) => {
            let items = items
                .iter()
                .map(|(key, value)| {
                    let key = key.as_ref().map(|key| map_expr(key, map));
                    (key, map_expr(value, map))
                })
                .collect();
            Expr::Table(items, tail.as_ref().map(|tail| map_tail(tail, map)))
        }
        Expr::Iterator(args) => Expr::Iterator(map_list(args, map)),
        Expr::Stepper(generic, count, args) => Expr::Stepper(*generic, *count, map_list(args, map)),
        Expr::Tail(tail) => Expr::Tail(map_tail(tail, map)),
        Expr::Count(tail) => Expr::Count(map_tail(tail, map)),
        _ => return Rc::clone(expr),
    })
}

pub fn map_list(exprs: &[E], map: &mut impl Map) -> Vec<E> {
    exprs.iter().map(|expr| map_expr(expr, map)).collect()
}

pub fn map_multi(values: &Multi, map: &mut impl Map) -> Multi {
    Multi {
        items: map_list(&values.items, map),
        tail: values.tail.as_ref().map(|tail| map_tail(tail, map)),
    }
}

fn map_tail(tail: &Tail, map: &mut impl Map) -> Tail {
    if let Some(new) = map.tail(tail) {
        return new;
    }
    match tail {
        Tail::Call(call) => Tail::Call(map_expr(call, map)),
        _ => tail.clone(),
    }
}

/// Rebuilds a statement's own expressions; plain targets stay.
pub fn map_stmt(stmt: &mut Stmt, loops: &mut Loops, map: &mut impl Map) {
    match stmt {
        Stmt::Assign(assign) => {
            for target in &mut assign.targets {
                if !plain_target(target) {
                    *target = map_expr(target, map);
                }
            }
            assign.values = map_multi(&assign.values, map);
            assign.pack = false;
        }
        Stmt::Temp(_, call) | Stmt::Call(call) => *call = map_expr(call, map),
        Stmt::SetList(table, _, values) => {
            *table = map_expr(table, map);
            *values = map_multi(values, map);
        }
        Stmt::ForPrep(header) => loops[*header] = map_list(&loops[*header], map),
        _ => {}
    }
}

/// Rebuilds the condition or the returned values of a block.
pub fn map_end(block: &mut Block, map: &mut impl Map) {
    if let Some(cond) = &block.cond {
        block.cond = Some(map_expr(cond, map));
    }
    if block.kind == Kind::Return
        && let Some(values) = &block.values
    {
        block.values = Some(map_multi(values, map));
    }
}

struct ReplaceReg<'a>(i64, &'a E);

impl Map for ReplaceReg<'_> {
    fn expr(&mut self, expr: &E) -> Option<E> {
        (expr.reg() == Some(self.0)).then(|| Rc::clone(self.1))
    }
}

/// Puts a call in place of its result.
struct ReplaceTemp<'a>(&'a Name, &'a E);

impl ReplaceTemp<'_> {
    fn all(&self) -> Option<Tail> {
        Some(Tail::Call(Rc::clone(self.1)))
    }
}

fn library(function: &str, items: Vec<E>, tail: Option<Tail>) -> E {
    Rc::new(Expr::Call(global(function), Multi { items, tail }))
}

impl Map for ReplaceTemp<'_> {
    fn expr(&mut self, expr: &E) -> Option<E> {
        match &**expr {
            Expr::TempVal(temp, 1) if temp == self.0 => Some(Rc::clone(self.1)),
            Expr::TempVal(temp, index) if temp == self.0 => Some(Rc::new(Expr::Index(
                library("table.pack", Vec::new(), self.all()),
                int(*index),
            ))),
            _ => None,
        }
    }

    fn tail(&mut self, tail: &Tail) -> Option<Tail> {
        match tail {
            Tail::Temp(temp, 1) if temp == self.0 => self.all(),
            Tail::Temp(temp, start) if temp == self.0 => {
                Some(Tail::Call(library("select", vec![int(*start)], self.all())))
            }
            _ => None,
        }
    }
}

// ---- front end forms

fn convert(expr: &E) -> E {
    Rc::new(match &**expr {
        Expr::GenIter(args) => Expr::Iterator(
            args.iter()
                .flat_map(|args| args.items.iter().skip(1))
                .map(convert)
                .collect(),
        ),
        Expr::NewTable(items) => Expr::Table(
            items
                .iter()
                .map(|(key, value)| (key.as_ref().map(convert), convert(value)))
                .collect(),
            None,
        ),
        Expr::Index(a, b) => Expr::Index(convert(a), convert(b)),
        Expr::Bin(op, a, b) => Expr::Bin(*op, convert(a), convert(b)),
        Expr::Un(op, a) => Expr::Un(*op, convert(a)),
        _ => return Rc::clone(expr),
    })
}

fn convert_multi(values: &Multi) -> Multi {
    Multi {
        items: values.items.iter().map(convert).collect(),
        tail: values.tail.clone(),
    }
}

fn convert_stmt(stmt: Stmt, loops: &mut Loops) -> Stmt {
    match stmt {
        Stmt::Invoke(temp, function, args) => Stmt::Temp(
            temp,
            Rc::new(Expr::Call(convert(&function), convert_multi(&args))),
        ),
        Stmt::SetList(table, start, values) => {
            Stmt::SetList(convert(&table), start, convert_multi(&values))
        }
        Stmt::ForPrep(header) => {
            loops[header] = loops[header].iter().map(convert).collect();
            stmt
        }
        Stmt::Set(target, value) => {
            if let Expr::Const(slot) = &*target
                && !matches!(slot, Val::Bytes(_))
            {
                // Recognising a numeric `for` writes its raw counter: there is
                // no register behind it.
                return Stmt::Comment(format!(
                    "dropped write to raw counter slot {}",
                    raw_text(slot)
                ));
            }
            let value = match &*value {
                Expr::Pack(values) => {
                    let values = convert_multi(values);
                    if target.reg().is_some() {
                        let call = library("table.pack", values.items, values.tail);
                        let mut assign = Assign::new(vec![target], Multi::one(call));
                        assign.pack = true;
                        return Stmt::Assign(assign);
                    }
                    let items = values.items.into_iter().map(|item| (None, item)).collect();
                    Rc::new(Expr::Table(items, values.tail))
                }
                _ => convert(&value),
            };
            Stmt::assign(convert(&target), value)
        }
        other => other,
    }
}

fn raw_text(value: &Val) -> String {
    match value {
        Val::Nil => "None".to_owned(),
        Val::Bool(true) => "True".to_owned(),
        Val::Bool(false) => "False".to_owned(),
        number => number_text(number),
    }
}

// ---- uses

#[derive(Default)]
pub struct Uses {
    pub regs: Vec<i64>,
    pub temps: Vec<Name>,
    pub defs: Vec<i64>,
}

impl Uses {
    fn note(&mut self, node: Node<'_>) {
        match node {
            Node::Captured(reg) => self.regs.push(reg),
            Node::Tail(Tail::Temp(temp, _)) => self.temps.push(Rc::clone(temp)),
            Node::Tail(_) => {}
            Node::Expr(expr) => match &**expr {
                Expr::Reg(reg) => self.regs.push(*reg),
                Expr::TempVal(temp, _) => self.temps.push(Rc::clone(temp)),
                _ => {}
            },
        }
    }

    pub fn of_stmt(stmt: &Stmt, loops: &Loops) -> Self {
        let mut uses = Self::default();
        for part in stmt_parts(stmt, loops) {
            part.walk(&mut |node| uses.note(node));
        }
        match stmt {
            Stmt::Assign(assign) => {
                let targets = assign.targets.iter();
                uses.defs.extend(targets.filter_map(|target| target.reg()));
            }
            Stmt::Set(target, _) => uses.defs.extend(target.reg()),
            _ => {}
        }
        uses
    }

    pub fn of_end(block: &Block) -> Self {
        let mut uses = Self::default();
        for part in block_parts(block) {
            part.walk(&mut |node| uses.note(node));
        }
        uses
    }

    fn reads(&self, reg: i64) -> bool {
        self.regs.contains(&reg)
    }

    fn writes(&self, reg: i64) -> bool {
        self.defs.contains(&reg)
    }

    fn writes_any(&self, regs: &[i64]) -> bool {
        self.defs.iter().any(|reg| regs.contains(reg))
    }
}

pub fn regs_read(expr: &E) -> Vec<i64> {
    let mut uses = Uses::default();
    walk(expr, &mut |node| uses.note(node));
    uses.regs
}

/// Sets of registers, one per block.
pub struct RegSets {
    index: HashMap<i64, usize>,
    regs: Vec<i64>,
    stride: usize,
    words: Vec<u32>,
}

impl RegSets {
    fn new(index: HashMap<i64, usize>, rows: usize) -> Self {
        let stride = index.len().div_ceil(32).max(1);
        let mut regs = vec![0; index.len()];
        for (&reg, &at) in &index {
            regs[at] = reg;
        }
        Self {
            index,
            regs,
            stride,
            words: vec![0; rows * stride],
        }
    }

    fn slot(&self, row: Id, reg: i64) -> Option<(usize, u32)> {
        let index = *self.index.get(&reg)?;
        Some((row * self.stride + index / 32, 1 << (index % 32)))
    }

    fn insert(&mut self, row: Id, reg: i64) {
        let (word, bit) = self.slot(row, reg).expect("numbered register");
        self.words[word] |= bit;
    }

    fn has(&self, row: Id, reg: i64) -> bool {
        self.slot(row, reg)
            .is_some_and(|(word, bit)| self.words[word] & bit != 0)
    }

    pub fn row(&self, row: Id) -> HashSet<i64> {
        let words = &self.words[row * self.stride..(row + 1) * self.stride];
        self.regs
            .iter()
            .enumerate()
            .filter(|(at, _)| words[at / 32] & 1 << (at % 32) != 0)
            .map(|(_, &reg)| reg)
            .collect()
    }

    /// Solves the flow equations: what each block generates and kills.
    fn flow(blocks: &Blocks, forward: bool, effects: &[(Id, Vec<i64>, Vec<i64>)]) -> Self {
        let mut index = HashMap::new();
        for (_, generated, killed) in effects {
            for &reg in generated.iter().chain(killed) {
                let next = index.len();
                index.entry(reg).or_insert(next);
            }
        }
        let rows = blocks.bound();
        let mut result = Self::new(index.clone(), rows);
        let mut generated = Self::new(index.clone(), rows);
        let mut killed = Self::new(index, rows);
        for (id, gens, kills) in effects {
            for &reg in gens {
                generated.insert(*id, reg);
            }
            for &reg in kills {
                killed.insert(*id, reg);
            }
        }
        let edges = super::cfg::successors(blocks);
        dataflow::solve(
            forward,
            (&edges.offsets, &edges.targets),
            &generated.words,
            &killed.words,
            &mut result.words,
        );
        result
    }
}

/// Registers read after each block.
fn liveness(blocks: &Blocks, loops: &Loops) -> RegSets {
    let effects: Vec<_> = blocks
        .iter()
        .map(|(id, block)| {
            let (mut reads, mut writes) = (Vec::new(), Vec::new());
            let stmts = block.stmts.iter().map(|stmt| Uses::of_stmt(stmt, loops));
            for uses in stmts.chain(std::iter::once(Uses::of_end(block))) {
                for reg in uses.regs {
                    if !writes.contains(&reg) && !reads.contains(&reg) {
                        reads.push(reg);
                    }
                }
                for reg in uses.defs {
                    if !writes.contains(&reg) {
                        writes.push(reg);
                    }
                }
            }
            writes.extend(block.vars.iter().filter_map(|variable| variable.reg()));
            (id, reads, writes)
        })
        .collect();
    RegSets::flow(blocks, false, &effects)
}

/// Registers captured by reference and not closed yet, at each block's start.
/// Closures read them whenever they run, so every assignment matters.
pub fn open_registers(blocks: &Blocks, loops: &Loops) -> RegSets {
    let effects: Vec<_> = blocks
        .iter()
        .map(|(id, block)| {
            let (mut opened, mut closed) = (HashSet::new(), Vec::new());
            for stmt in &block.stmts {
                if let Stmt::Close(reg, _) = stmt {
                    closed.push(*reg);
                }
                open_step(stmt, loops, &mut opened);
            }
            for part in block_parts(block) {
                evaluate(part, &mut |node| opens(node, &mut opened));
            }
            (id, opened.into_iter().collect(), closed)
        })
        .collect();
    RegSets::flow(blocks, true, &effects)
}

/// Adds the registers a closure captures by reference. Never stops a visit.
fn opens(node: Node<'_>, opened: &mut HashSet<i64>) -> bool {
    if let Node::Expr(expr) = node
        && let Expr::Closure(closure) = &**expr
    {
        opened.extend(closure.opened());
    }
    false
}

pub fn open_step(stmt: &Stmt, loops: &Loops, opened: &mut HashSet<i64>) {
    if let Stmt::Close(reg, _) = stmt {
        opened.remove(reg);
    } else {
        evaluate_stmt(stmt, loops, &mut |node| opens(node, opened));
    }
}

// ---- evaluation order

/// Visits nodes in the order Luau evaluates them, until `stop` returns true.
fn evaluate<'a>(part: Part<'a>, stop: Test<'_, 'a>) -> bool {
    let expr = match part {
        Part::Tail(tail) => return evaluate_tail(tail, stop),
        Part::Expr(expr) => expr,
    };
    if let Expr::Tail(tail) = &**expr {
        return evaluate_tail(tail, stop);
    }
    let mut all = |exprs: &[&'a E]| exprs.iter().any(|expr| evaluate(Part::Expr(expr), stop));
    let stopped = match &**expr {
        Expr::Index(a, b) | Expr::Bin(_, a, b) => all(&[a, b]),
        Expr::Un(_, a) => all(&[a]),
        Expr::Call(function, args) => {
            all(&[function]) || parts(args).any(|part| evaluate(part, stop))
        }
        Expr::Table(items, tail) => {
            items.iter().any(|(key, value)| {
                key.as_ref()
                    .is_some_and(|key| evaluate(Part::Expr(key), stop))
                    || evaluate(Part::Expr(value), stop)
            }) || tail
                .as_ref()
                .is_some_and(|tail| evaluate(Part::Tail(tail), stop))
        }
        Expr::Pack(values) => values
            .items
            .iter()
            .any(|item| evaluate(Part::Expr(item), stop)),
        _ => false,
    };
    stopped || stop(Node::Expr(expr))
}

fn evaluate_tail<'a>(tail: &'a Tail, stop: Test<'_, 'a>) -> bool {
    matches!(tail, Tail::Call(call) if evaluate(Part::Expr(call), stop)) || stop(Node::Tail(tail))
}

fn evaluate_stmt<'a>(stmt: &'a Stmt, loops: &'a Loops, stop: Test<'_, 'a>) -> bool {
    match stmt {
        Stmt::Assign(assign) => {
            assign.targets.iter().any(|target| match &**target {
                Expr::Index(object, key) => {
                    evaluate(Part::Expr(object), stop) || evaluate(Part::Expr(key), stop)
                }
                _ => false,
            }) || parts(&assign.values).any(|part| evaluate(part, stop))
        }
        _ => stmt_parts(stmt, loops)
            .into_iter()
            .any(|part| evaluate(part, stop)),
    }
}

/// Can stand before `.x`, `[k]` or `(...)` at the start of a statement?
fn is_prefix(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Reg(_)
            | Expr::Global(_)
            | Expr::Upval(_)
            | Expr::Index(..)
            | Expr::Call(..)
            | Expr::Local(_)
    )
}

/// Can be evaluated later than written: it reads nothing that may change.
/// `fixed` upvalues do not.
fn movable(expr: &E, fixed: &HashSet<Up>) -> bool {
    !any(expr, &mut |node| match node {
        Node::Tail(_) => true,
        Node::Captured(_) => false,
        Node::Expr(expr) => match &**expr {
            Expr::Upval(up) => !fixed.contains(up),
            expr => matches!(
                expr,
                Expr::Call(..)
                    | Expr::Index(..)
                    | Expr::Global(_)
                    | Expr::Vararg(_)
                    | Expr::TempVal(..)
                    | Expr::Iterator(_)
                    | Expr::Stepper(..)
            ),
        },
    })
}

/// Gives several values in the last place of a list.
pub fn expands(expr: &Expr) -> bool {
    matches!(expr, Expr::Call(..) | Expr::Vararg(_))
}

/// Changes only registers: no global, table or upvalue.
/// `r = constant` into one of `regs`.
fn is_constant_store(stmt: &Stmt, regs: &[i64]) -> bool {
    stmt.as_assign()
        .and_then(Assign::single)
        .is_some_and(|(target, value)| {
            target.reg().is_some_and(|reg| regs.contains(&reg)) && matches!(**value, Expr::Const(_))
        })
}

fn is_pure(stmt: &Stmt) -> bool {
    match stmt {
        Stmt::Close(..) | Stmt::Comment(_) => true,
        Stmt::Assign(assign) => {
            assign.targets.iter().all(|target| target.is_slot())
                && !assign.values.items.iter().any(calls)
                && !matches!(assign.values.tail, Some(Tail::Call(_)))
        }
        _ => false,
    }
}

/// The table that a statement puts something into.
fn filled_table(stmt: &Stmt) -> Option<i64> {
    match stmt {
        Stmt::Assign(assign) => match &**assign.single()?.0 {
            Expr::Index(table, _) => table.reg(),
            _ => None,
        },
        Stmt::SetList(table, ..) => table.reg(),
        _ => None,
    }
}

/// Registers read to find where a statement stores or what it calls.
fn target_reads(stmt: &Stmt, reg: i64) -> bool {
    let reads = |expr: &E| any(expr, &mut |node| node.is_reg(reg));
    match stmt {
        Stmt::Assign(assign) => assign
            .targets
            .iter()
            .any(|target| !target.is_slot() && reads(target)),
        Stmt::SetList(table, ..) => reads(table),
        Stmt::Call(call) => matches!(&**call, Expr::Call(function, _) if reads(function)),
        _ => false,
    }
}

/// `r:name(...)` or `r.x:name(...)`: the object is the first argument too,
/// and reads the register once.
fn is_method_self(stmt: &Stmt, loops: &Loops, reg: i64) -> bool {
    evaluate_stmt(stmt, loops, &mut |node| {
        let Some(Expr::Call(function, args)) = node.expr().map(|expr| &**expr) else {
            return false;
        };
        matches!(&**function, Expr::Index(object, key) if key.bytes().is_some()
            && regs_read(object) == [reg]
            && args.items.first().is_some_and(|arg| same_path(object, arg)))
    })
}

pub fn array_len(items: &Items) -> i64 {
    items.iter().filter(|(key, _)| key.is_none()).count() as i64
}

// ---- one block

#[derive(Clone, Copy, PartialEq)]
enum At {
    Stmt(usize),
    End,
}

struct Code<'a> {
    stmts: Vec<Stmt>,
    uses: Vec<Option<Rc<Uses>>>,
    block: &'a mut Block,
    loops: &'a mut Loops,
    /// Values may move past stores into a new table. Not before tables were
    /// put together: `f({ x = y })` gets its table before f is in place.
    tables: bool,
    fixed: &'a HashSet<Up>,
}

impl<'a> Code<'a> {
    fn new(block: &'a mut Block, loops: &'a mut Loops, fixed: &'a HashSet<Up>) -> Self {
        let stmts = std::mem::take(&mut block.stmts);
        Self {
            uses: vec![None; stmts.len()],
            stmts,
            block,
            loops,
            tables: false,
            fixed,
        }
    }

    fn finish(self) {
        self.block.stmts = self.stmts;
    }

    fn uses(&mut self, at: usize) -> Rc<Uses> {
        let (stmt, loops) = (&self.stmts[at], &*self.loops);
        Rc::clone(self.uses[at].get_or_insert_with(|| Rc::new(Uses::of_stmt(stmt, loops))))
    }

    fn remove(&mut self, at: usize) {
        self.stmts.remove(at);
        self.uses.remove(at);
    }

    fn replace(&mut self, at: At, map: &mut impl Map) {
        match at {
            At::Stmt(at) => {
                map_stmt(&mut self.stmts[at], self.loops, map);
                self.uses[at] = None;
            }
            At::End => map_end(self.block, map),
        }
    }

    fn evaluate<'b>(&'b self, at: At, stop: Test<'_, 'b>) -> bool {
        match at {
            At::Stmt(at) => evaluate_stmt(&self.stmts[at], self.loops, stop),
            At::End => block_parts(self.block).any(|part| evaluate(part, stop)),
        }
    }

    /// Does a call finish, or a closure get created, before `hit` is read?
    fn call_before(&self, at: At, hit: impl Fn(Node<'_>) -> bool) -> bool {
        let mut found = false;
        self.evaluate(at, &mut |node| {
            if hit(node) {
                return true;
            }
            found = node.is_call() || node.is_closure();
            found
        });
        found
    }

    /// Is `hit` the last value of a list, where a call would give all its
    /// results? Returns do not count: `return (s:gsub(...))` is idiomatic.
    fn is_truncated(&self, at: At, hit: impl Fn(Node<'_>) -> bool) -> bool {
        let last = |values: &Multi| {
            values.tail.is_none()
                && values
                    .items
                    .last()
                    .is_some_and(|item| hit(Node::Expr(item)))
        };
        self.evaluate(at, &mut |node| match node.expr().map(|expr| &**expr) {
            Some(Expr::Call(_, args)) => last(args),
            Some(Expr::Table(items, None)) => {
                matches!(items.last(), Some((None, value)) if hit(Node::Expr(value)))
            }
            _ => false,
        }) || matches!(at, At::Stmt(at)
            if matches!(&self.stmts[at], Stmt::SetList(_, _, values) if last(values)))
    }

    /// Does a closure here read the register?
    fn captures(&self, at: At, reg: i64) -> bool {
        let mut test = |node: Node<'_>| matches!(node, Node::Captured(captured) if captured == reg);
        match at {
            At::Stmt(at) => match &self.stmts[at] {
                Stmt::ForPrep(_) => false,
                stmt => stmt_parts(stmt, self.loops)
                    .into_iter()
                    .any(|part| part.any(&mut test)),
            },
            At::End => block_parts(self.block).any(|part| part.any(&mut test)),
        }
    }

    /// `t[constant] = pure` into a table built in this block that nothing
    /// else has seen yet: no other code can observe it, so that may move
    /// across it.
    fn is_fresh_store(&mut self, at: usize) -> bool {
        let Some((target, value)) = self.stmts[at].as_assign().and_then(Assign::single) else {
            return false;
        };
        let Expr::Index(object, key) = &**target else {
            return false;
        };
        let (Some(reg), Some(_)) = (object.reg(), key.constant()) else {
            return false;
        };
        if !movable(value, self.fixed) {
            return false;
        }
        for before in (0..at).rev() {
            let uses = self.uses(before);
            let assign = self.stmts[before].as_assign();
            if uses.writes(reg) {
                return assign.is_some_and(|assign| {
                    assign.targets.len() == 1
                        && matches!(&assign.values.items[..], [value] if matches!(**value, Expr::Table(..)))
                });
            }
            if uses.reads(reg) {
                let builds = assign.is_some_and(|assign| {
                    matches!(&assign.targets[..], [target]
                        if matches!(&**target, Expr::Index(object, key)
                            if object.reg() == Some(reg) && !regs_read(key).contains(&reg)))
                        && !assign
                            .values
                            .items
                            .iter()
                            .any(|value| regs_read(value).contains(&reg))
                });
                if !builds {
                    return false;
                }
            }
        }
        false
    }

    /// `rX = rY` or `rX = constant` (values move through scratch registers):
    /// uses the source directly while neither is assigned again.
    fn propagate_copies(&mut self, live: &dyn Fn(i64) -> bool, open: &HashSet<i64>) {
        let mut opened = open.clone();
        let mut i = 0;
        while i < self.stmts.len() {
            match self.copy_uses(i, live, &opened) {
                Copy::Drop => self.remove(i),
                Copy::Keep => {
                    open_step(&self.stmts[i], self.loops, &mut opened);
                    i += 1;
                }
                Copy::Use(reg, value, uses) => {
                    for at in uses {
                        self.replace(at, &mut ReplaceReg(reg, &value));
                    }
                    self.remove(i);
                }
            }
        }
    }

    fn copy_uses(&mut self, i: usize, live: &dyn Fn(i64) -> bool, opened: &HashSet<i64>) -> Copy {
        let Some((target, value)) = self.stmts[i].as_assign().and_then(Assign::single) else {
            return Copy::Keep;
        };
        let (Some(reg), Expr::Reg(_) | Expr::Const(_) | Expr::Upval(_)) = (target.reg(), &**value)
        else {
            return Copy::Keep;
        };
        let value = Rc::clone(value);
        let source = value.reg();
        if opened.contains(&reg) || source.is_some_and(|source| opened.contains(&source)) {
            return Copy::Keep;
        }
        if source == Some(reg) {
            return Copy::Drop;
        }
        let is_const = value.constant().is_some();
        let count = self.stmts.len();
        let mut found = Vec::new();
        let mut ends = false;
        for k in i + 1..count {
            let uses = self.uses(k);
            if uses.reads(reg) {
                if self.captures(At::Stmt(k), reg) || is_const && target_reads(&self.stmts[k], reg)
                {
                    return Copy::Keep;
                }
                found.push(At::Stmt(k));
            }
            if uses.writes(reg) {
                ends = true;
                break;
            }
            if source.is_some_and(|source| uses.writes(source)) {
                // The source changes here: the copy must not be read later.
                let mut rewritten = false;
                for later in k + 1..count {
                    let uses = self.uses(later);
                    if uses.reads(reg) {
                        return Copy::Keep;
                    }
                    if uses.writes(reg) {
                        rewritten = true;
                        break;
                    }
                }
                if !rewritten && (live(reg) || Uses::of_end(self.block).reads(reg)) {
                    return Copy::Keep;
                }
                ends = true;
                break;
            }
        }
        if !ends {
            if live(reg) {
                return Copy::Keep;
            }
            if Uses::of_end(self.block).reads(reg) {
                if self.captures(At::End, reg) {
                    return Copy::Keep;
                }
                found.push(At::End);
            }
        }
        if found.is_empty() {
            return Copy::Keep;
        }
        if matches!(&*value, Expr::Upval(up) if !self.fixed.contains(up)) {
            let last = match found.last() {
                Some(At::Stmt(last)) => *last,
                _ => count - 1,
            };
            let blocked = (i + 1..last)
                .any(|k| !is_pure(&self.stmts[k]) && !self.is_fresh_store(k))
                || found
                    .iter()
                    .any(|&at| at != At::End && self.call_before(at, |node| node.is_reg(reg)));
            if blocked {
                return Copy::Keep;
            }
        }
        Copy::Use(reg, value, found)
    }

    /// Puts call results where they are used, then single-use values.
    fn inline(&mut self, live: &dyn Fn(i64) -> bool, temps: &Temps, open: &HashSet<i64>) {
        let mut i = 0;
        while i < self.stmts.len() {
            if self.inline_call(i, temps) {
                self.remove(i);
            } else {
                i += 1;
            }
        }
        // From the last one on: in `f(g(x), h(y))`, h and y have to be in
        // their places before the call of g is, as they come after it.
        let mut changed = true;
        while changed {
            changed = false;
            let opened = self.open_before(open);
            for (i, opened) in opened.iter().enumerate().rev() {
                if self.inline_value(i, live, opened) {
                    self.remove(i);
                    changed = true;
                }
            }
        }
    }

    /// The open registers before each statement.
    fn open_before(&self, open: &HashSet<i64>) -> Vec<Rc<HashSet<i64>>> {
        let mut now = Rc::new(open.clone());
        let mut rows = Vec::with_capacity(self.stmts.len());
        for stmt in &self.stmts {
            rows.push(Rc::clone(&now));
            let mut next = (*now).clone();
            open_step(stmt, self.loops, &mut next);
            if next != *now {
                now = Rc::new(next);
            }
        }
        rows
    }

    /// Resolves `temp = call(...)`; true if the statement is to be removed.
    fn inline_call(&mut self, i: usize, temps: &Temps) -> bool {
        let Stmt::Temp(temp, call) = &self.stmts[i] else {
            return false;
        };
        let (temp, call) = (Rc::clone(temp), Rc::clone(call));
        let uses = temps.get(&temp).copied().unwrap_or(0);
        if uses == 0 {
            self.stmts[i] = Stmt::Call(call);
            self.uses[i] = None;
            return false;
        }
        // a, b = temp[1], temp[2]
        let targets: Vec<_> = self.stmts[i + 1..]
            .iter()
            .enumerate()
            .map_while(|(n, stmt)| {
                let (target, value) = stmt.as_assign()?.single()?;
                matches!(&**value, Expr::TempVal(t, index) if *t == temp && *index == n as i64 + 1)
                    .then(|| Rc::clone(target))
            })
            .collect();
        if !targets.is_empty() && targets.len() as i64 == uses {
            let count = targets.len();
            let values = if count == 1 {
                Multi::one(call)
            } else {
                Multi {
                    items: Vec::new(),
                    tail: Some(Tail::Call(call)),
                }
            };
            self.stmts[i] = Stmt::Assign(Assign::new(targets, values));
            self.uses[i] = None;
            self.stmts.drain(i + 1..=i + count);
            self.uses.drain(i + 1..=i + count);
            return false;
        }
        if uses != 1 {
            return false;
        }
        let inputs = regs_read(&call);
        let mut at = At::End;
        for k in i + 1..self.stmts.len() {
            let uses = self.uses(k);
            if uses.temps.contains(&temp) {
                at = At::Stmt(k);
                break;
            }
            if uses.writes_any(&inputs) {
                return false;
            }
            if matches!(self.stmts[k], Stmt::Close(..) | Stmt::Comment(_)) || self.is_fresh_store(k)
            {
                continue;
            }
            let moves = self.stmts[k].as_assign().is_some_and(|assign| {
                assign.targets.iter().all(|target| target.is_slot())
                    && !assign.values.items.iter().any(calls)
            });
            if !moves {
                return false;
            }
        }
        let is_result = |node: Node<'_>| matches!(node.expr().map(|expr| &**expr), Some(Expr::TempVal(t, _)) if *t == temp);
        let is_temp = |node: Node<'_>| {
            is_result(node) || matches!(node, Node::Tail(Tail::Temp(t, _)) if *t == temp)
        };
        if at == At::End && !Uses::of_end(self.block).temps.contains(&temp)
            || self.call_before(at, is_temp)
            || at != At::End && self.is_truncated(at, is_result)
        {
            return false;
        }
        self.replace(at, &mut ReplaceTemp(&temp, &call));
        true
    }

    /// Moves `r = value` into its single use if that is safe.
    fn inline_value(
        &mut self,
        i: usize,
        live: &dyn Fn(i64) -> bool,
        opened: &HashSet<i64>,
    ) -> bool {
        let Some((target, value)) = self.stmts[i].as_assign().and_then(Assign::single) else {
            return false;
        };
        let Some(reg) = target.reg() else {
            return false;
        };
        if matches!(**value, Expr::Func(_)) || opened.contains(&reg) {
            return false;
        }
        let value = Rc::clone(value);
        let count = self.stmts.len();
        let inputs = regs_read(&value);
        if let Expr::Closure(closure) = &*value {
            if inputs.contains(&reg) {
                return false;
            }
            // Constants put into what the closure shares may come before
            // its use: they reach it wherever it is made.
            let shared: Vec<i64> = closure.opened().collect();
            let mut next = i + 1;
            while next < count && is_constant_store(&self.stmts[next], &shared) {
                next += 1;
            }
            if next < count {
                if !self.uses(next).reads(reg) {
                    return false;
                }
                let called = self.evaluate(At::Stmt(next), &mut |node| {
                    matches!(node.expr().map(|expr| &**expr), Some(Expr::Call(function, _))
                        if function.reg() == Some(reg))
                });
                if called {
                    return false;
                }
            }
        }

        let mut uses = 0;
        let mut at = None;
        let mut redefined = false;
        for k in i + 1..count {
            let here = self.uses(k);
            let reads = here.regs.iter().filter(|&&read| read == reg).count();
            if reads != 0 {
                uses += reads;
                if uses > 2 || at.replace(At::Stmt(k)).is_some() {
                    return false;
                }
            }
            if here.writes(reg) {
                redefined = true;
                break;
            }
        }
        if !redefined {
            let end = Uses::of_end(self.block);
            let reads = end.regs.iter().filter(|&&read| read == reg).count();
            if reads != 0 {
                uses += reads;
                if at.replace(At::End).is_some() {
                    return false;
                }
            }
        }
        let Some(at) = at else {
            return false;
        };
        if uses == 2
            && let At::Stmt(at) = at
            && is_method_self(&self.stmts[at], self.loops, reg)
        {
            uses = 1;
        }
        if uses != 1 || self.captures(at, reg) || !redefined && live(reg) {
            return false;
        }
        let stop = match at {
            At::Stmt(at) => at,
            At::End => count,
        };
        let movable = movable(&value, self.fixed);
        // An item of a table may go past the items before it.
        let filled = match at {
            At::Stmt(at) => filled_table(&self.stmts[at]),
            At::End => None,
        };
        let is_item = |stmt: &Stmt| filled.is_some() && filled_table(stmt) == filled;
        // A closure shares what it captures by reference: writes to those
        // registers reach it wherever it is made, until their scope ends.
        let shared: Vec<i64> = match &*value {
            Expr::Closure(closure) => closure.opened().collect(),
            _ => Vec::new(),
        };
        let copied: Vec<i64> = inputs
            .iter()
            .copied()
            .filter(|input| !shared.contains(input))
            .collect();
        for k in i + 1..stop {
            if matches!(self.stmts[k], Stmt::Close(closed, _) if shared.contains(&closed)) {
                return false;
            }
            if self.uses(k).writes_any(&copied)
                || !movable
                    && !is_pure(&self.stmts[k])
                    && !((self.tables || is_item(&self.stmts[k])) && self.is_fresh_store(k))
            {
                return false;
            }
        }
        if let At::Stmt(at) = at
            && !is_prefix(&value)
            && target_reads(&self.stmts[at], reg)
        {
            return false;
        }
        let hit = |node: Node<'_>| node.is_reg(reg);
        if expands(&value) && self.is_truncated(at, hit) || !movable && self.call_before(at, hit) {
            return false;
        }
        self.replace(at, &mut ReplaceReg(reg, &value));
        true
    }

    /// `f, s, c = pairs(t)` before a generic loop over f, s, c: the call goes
    /// into the loop's header. So does `s, c = t:GetChildren()`, after `next`.
    fn fold_iterator_call(&mut self, live: &dyn Fn(i64) -> bool, open: &HashSet<i64>) {
        let mut opened = open.clone();
        let mut i = 0;
        while i < self.stmts.len() {
            if self.iterator_call(i, live, &opened) {
                self.remove(i);
            } else {
                open_step(&self.stmts[i], self.loops, &mut opened);
                i += 1;
            }
        }
    }

    fn iterator_call(
        &mut self,
        i: usize,
        live: &dyn Fn(i64) -> bool,
        opened: &HashSet<i64>,
    ) -> bool {
        let Stmt::Assign(Assign {
            targets,
            values:
                Multi {
                    items,
                    tail: Some(Tail::Call(call)),
                },
            ..
        }) = &self.stmts[i]
        else {
            return false;
        };
        let regs: Vec<_> = targets.iter().map_while(|target| target.reg()).collect();
        if !items.is_empty() || regs.len() < 2 || regs.len() != targets.len() {
            return false;
        }
        let call = Rc::clone(call);
        let reads = regs_read(&call);
        let mut k = i + 1;
        while k < self.stmts.len()
            && !matches!(self.stmts[k], Stmt::ForPrep(_))
            && is_pure(&self.stmts[k])
        {
            let uses = self.uses(k);
            if uses.writes_any(&reads)
                || uses.writes_any(&regs)
                || uses.regs.iter().any(|reg| regs.contains(reg))
            {
                break;
            }
            k += 1;
        }
        let Some(&Stmt::ForPrep(header)) = self.stmts.get(k) else {
            return false;
        };
        let args = &self.loops[header];
        let Some(first) = args.len().checked_sub(regs.len()) else {
            return false;
        };
        // What comes before the call is evaluated before it from now on.
        let (before, from_call) = args.split_at(first);
        let is_stable = |arg: &E| match &**arg {
            Expr::Reg(reg) => !opened.contains(reg) && !regs.contains(reg),
            arg => matches!(arg, Expr::Global(_) | Expr::Const(_)),
        };
        if from_call
            .iter()
            .zip(&regs)
            .any(|(arg, reg)| arg.reg() != Some(*reg))
            || !before.iter().all(is_stable)
        {
            return false;
        }
        let mut args = before.to_vec();
        let mut later: Vec<_> = (k + 1..self.stmts.len()).map(|at| self.uses(at)).collect();
        later.push(Rc::new(Uses::of_end(self.block)));
        if regs
            .iter()
            .any(|&reg| live(reg) || later.iter().any(|uses| uses.reads(reg)))
        {
            return false;
        }
        args.push(Rc::new(Expr::Tail(Tail::Call(call))));
        self.loops[header] = args;
        true
    }
}

enum Copy {
    Keep,
    Drop,
    Use(i64, E, Vec<At>),
}

/// Luraph keeps every result list in a register, though its readers use the
/// values directly: most lists are never read. Also drops closures of
/// decryptor calls that were evaluated.
fn drop_dead_packs(block: &mut Block, loops: &Loops, mut live: HashSet<i64>) {
    live.extend(Uses::of_end(block).regs);
    let mut kept = Vec::with_capacity(block.stmts.len());
    for stmt in std::mem::take(&mut block.stmts).into_iter().rev() {
        if let Stmt::Assign(assign) = &stmt
            && let Some(reg) = assign.targets[0].reg()
            && !live.contains(&reg)
        {
            let evaluated = assign.targets.len() == 1
                && matches!(&assign.values.items[..], [value]
                    if matches!(&**value, Expr::Closure(closure) if closure.evaluated));
            if assign.pack || evaluated {
                continue;
            }
        }
        let uses = Uses::of_stmt(&stmt, loops);
        for reg in uses.defs {
            live.remove(&reg);
        }
        live.extend(uses.regs);
        kept.push(stmt);
    }
    kept.reverse();
    block.stmts = kept;
}

// ---- constants

/// `temp = <constant call>` whose uses are all single values: the constant.
fn fold_const_temps(blocks: &mut Blocks, loops: &mut Loops) -> bool {
    let mut consts: HashMap<Name, E> = HashMap::new();
    for (_, block) in blocks.iter() {
        for stmt in &block.stmts {
            if let Stmt::Temp(temp, call) = stmt {
                let value = match call.constant() {
                    Some(_) => Some(Rc::clone(call)),
                    None => fold::node(call),
                };
                if let Some(value) = value {
                    consts.insert(Rc::clone(temp), value);
                }
            }
        }
    }
    if consts.is_empty() {
        return false;
    }
    for (_, block) in blocks.iter() {
        let stmts = block.stmts.iter().flat_map(|stmt| stmt_parts(stmt, loops));
        for part in stmts.chain(block_parts(block)) {
            part.walk(&mut |node| {
                if let Node::Tail(Tail::Temp(temp, _)) = node {
                    consts.remove(temp);
                }
            });
        }
    }
    if consts.is_empty() {
        return false;
    }
    let mut replace = |expr: &E| match &**expr {
        Expr::TempVal(temp, index) => {
            let value = consts.get(temp)?;
            Some(if *index == 1 { Rc::clone(value) } else { nil() })
        }
        _ => None,
    };
    for (_, block) in blocks.iter_mut() {
        block
            .stmts
            .retain(|stmt| !matches!(stmt, Stmt::Temp(temp, _) if consts.contains_key(temp)));
        for stmt in &mut block.stmts {
            map_stmt(stmt, loops, &mut replace);
        }
        map_end(block, &mut replace);
    }
    true
}

/// Folds the constants in a block; true if there were any.
fn fold_constants(block: &mut Block, loops: &mut Loops) -> bool {
    fn list(exprs: &mut [E]) {
        for expr in exprs {
            *expr = fold::expr(expr);
        }
    }
    let mut changed = false;
    for stmt in &mut block.stmts {
        let foldable = match stmt {
            Stmt::Assign(assign) => assign
                .targets
                .iter()
                .chain(&assign.values.items)
                .any(fold::any),
            Stmt::Temp(_, call) | Stmt::Call(call) => fold::any(call),
            Stmt::SetList(table, _, values) => {
                fold::any(table) || values.items.iter().any(fold::any)
            }
            Stmt::ForPrep(header) => loops[*header].iter().any(fold::any),
            _ => false,
        };
        if !foldable {
            continue;
        }
        changed = true;
        match stmt {
            Stmt::Assign(assign) => {
                list(&mut assign.targets);
                list(&mut assign.values.items);
                assign.pack = false;
            }
            Stmt::Temp(_, call) => *call = fold::expr(call),
            Stmt::Call(call) => {
                let new = fold::expr(call);
                *call = match (&*new, &**call) {
                    // A statement must stay a call.
                    (Expr::Const(_), Expr::Call(function, args)) => {
                        let mut args = args.clone();
                        list(&mut args.items);
                        Rc::new(Expr::Call(fold::expr(function), args))
                    }
                    _ => new,
                };
            }
            Stmt::SetList(table, _, values) => {
                *table = fold::expr(table);
                list(&mut values.items);
            }
            Stmt::ForPrep(header) => list(&mut loops[*header]),
            _ => {}
        }
    }
    if let Some(cond) = &mut block.cond
        && fold::any(cond)
    {
        *cond = fold::expr(cond);
        changed = true;
    }
    if block.kind == Kind::Return
        && let Some(values) = &mut block.values
        && values.items.iter().any(fold::any)
    {
        list(&mut values.items);
        changed = true;
    }
    changed
}

/// Drops `r = K` where r holds the constant K already on every path (Luraph
/// repeats a flag store inside the branch after it). A closure may change the
/// registers it captures while these are open.
fn drop_redundant_stores(blocks: &mut Blocks, loops: &Loops) {
    type Facts = HashMap<i64, Val>;
    fn store(stmt: &Stmt) -> Option<(i64, &Val)> {
        let (target, value) = stmt.as_assign()?.single()?;
        Some((target.reg()?, value.constant()?))
    }
    let step = |stmt: &Stmt, facts: &mut Facts, opened: &mut HashSet<i64>| {
        if let Stmt::Assign(assign) = stmt {
            for target in &assign.targets {
                if let Some(reg) = target.reg() {
                    facts.remove(&reg);
                }
            }
        }
        open_step(stmt, loops, opened);
        facts.retain(|reg, _| !opened.contains(reg));
        if let Some((reg, value)) = store(stmt)
            && !opened.contains(&reg)
        {
            facts.insert(reg, value.clone());
        }
    };
    fn holds(facts: &Facts, reg: i64, value: &Val) -> bool {
        facts.get(&reg).is_some_and(|known| known.identical(value))
    }
    fn equal(a: &Facts, b: &Facts) -> bool {
        a.len() == b.len() && a.iter().all(|(&reg, value)| holds(b, reg, value))
    }

    let open = open_registers(blocks, loops);
    let mut preds = vec![Vec::new(); blocks.bound()];
    for (id, block) in blocks.iter() {
        for &next in &block.succ {
            preds[next].push(id);
        }
    }
    let mut before: Vec<Option<Facts>> = vec![None; blocks.bound()];
    let mut after: Vec<Option<Facts>> = vec![None; blocks.bound()];
    let mut changed = true;
    while changed {
        changed = false;
        for (id, block) in blocks.iter() {
            let mut known = preds[id].iter().filter_map(|&pred| after[pred].as_ref());
            let mut facts = match known.next() {
                Some(first) => first.clone(),
                None if preds[id].is_empty() => Facts::new(),
                None => continue,
            };
            for other in known {
                facts.retain(|&reg, value| holds(other, reg, value));
            }
            let mut opened = open.row(id);
            facts.retain(|reg, _| !opened.contains(reg));
            before[id] = Some(facts.clone());
            for stmt in &block.stmts {
                step(stmt, &mut facts, &mut opened);
            }
            for variable in &block.vars {
                if let Some(reg) = variable.reg() {
                    facts.remove(&reg);
                }
            }
            if !after[id].as_ref().is_some_and(|old| equal(old, &facts)) {
                after[id] = Some(facts);
                changed = true;
            }
        }
    }
    for (id, block) in blocks.iter_mut() {
        let Some(mut facts) = before[id].take() else {
            continue;
        };
        let mut opened = open.row(id);
        block.stmts.retain(|stmt| {
            if let Some((reg, value)) = store(stmt)
                && holds(&facts, reg, value)
            {
                return false;
            }
            step(stmt, &mut facts, &mut opened);
            true
        });
    }
}

// ---- tables

/// `t = {}` followed by stores into it: one constructor. Pure register moves
/// may stand in between if they touch neither the table nor what its items
/// read; the constructor then takes the place of the last store.
fn fold_tables(block: &mut Block, loops: &Loops) -> bool {
    let stmts = &mut block.stmts;
    let mut changed = false;
    let mut i = 0;
    while i < stmts.len() {
        if let Some((items, tail, consumed)) = table_stores(stmts, i, loops)
            && let Some(&last) = consumed.last()
        {
            let table = Rc::new(Expr::Table(items, tail));
            let Stmt::Assign(assign) = &mut stmts[i] else {
                unreachable!("a table assignment")
            };
            assign.values.items[0] = table;
            let mut at = 0;
            let mut kept: Vec<_> = stmts
                .drain(i..=last)
                .filter(|_| {
                    at += 1;
                    !consumed.contains(&(i + at - 1))
                })
                .collect();
            kept.rotate_left(1);
            let count = kept.len();
            stmts.splice(i..i, kept);
            i += count - 1;
            changed = true;
        }
        i += 1;
    }
    changed
}

type Stores = (Items, Option<Tail>, Vec<usize>);

fn table_stores(stmts: &[Stmt], i: usize, loops: &Loops) -> Option<Stores> {
    let assign = stmts[i].as_assign()?;
    let ([target], [value]) = (&assign.targets[..], &assign.values.items[..]) else {
        return None;
    };
    let reg = target.reg()?;
    let Expr::Table(items, tail) = &**value else {
        return None;
    };
    // A call or a list at the end has to stay there, and where it is.
    if tail.is_some() {
        return None;
    }
    let (mut items, mut tail) = (items.clone(), None);
    let mut consumed = Vec::new();
    let mut reads: HashSet<i64> = regs_read(value).into_iter().collect();
    for (j, stmt) in stmts.iter().enumerate().skip(i + 1) {
        if let Some((target, value)) = stmt.as_assign().and_then(Assign::single)
            && let Expr::Index(object, key) = &**target
            && object.reg() == Some(reg)
        {
            let (value_reads, key_reads) = (regs_read(value), regs_read(key));
            if value_reads.contains(&reg) || key_reads.contains(&reg) {
                break;
            }
            let next = array_len(&items) + 1;
            let appends = key.constant().is_some_and(|key| key.is(next))
                && !items.iter().any(|(key, _)| {
                    key.as_ref()
                        .and_then(|key| key.constant())
                        .is_some_and(|key| {
                            key.is(next) || matches!(key, Val::Bool(true)) && next == 1
                        })
                });
            items.push(((!appends).then(|| Rc::clone(key)), Rc::clone(value)));
            reads.extend(value_reads);
            reads.extend(key_reads);
            consumed.push(j);
            continue;
        }
        if let Stmt::SetList(table, start, values) = stmt
            && table.reg() == Some(reg)
            && *start == array_len(&items) + 1
        {
            for value in &values.items {
                reads.extend(regs_read(value));
                items.push((None, Rc::clone(value)));
            }
            tail = values.tail.clone();
            consumed.push(j);
            if tail.is_some() {
                break;
            }
            continue;
        }
        let uses = Uses::of_stmt(stmt, loops);
        if stmt.as_assign().is_none()
            || !is_pure(stmt)
            || uses.reads(reg)
            || uses.writes(reg)
            || uses.defs.iter().any(|reg| reads.contains(reg))
        {
            break;
        }
    }
    Some((items, tail, consumed))
}

// ---- the whole function

type Temps = HashMap<Name, i64>;

/// Call results read in a block, once per read.
fn temps_of(block: &Block, loops: &Loops) -> Vec<Name> {
    let mut temps = Uses::of_end(block).temps;
    for stmt in &block.stmts {
        temps.append(&mut Uses::of_stmt(stmt, loops).temps);
    }
    temps
}

fn add_temps(total: &mut Temps, temps: Vec<Name>, sign: i64) {
    for temp in temps {
        *total.entry(temp).or_insert(0) += sign;
    }
}

fn count_temps(blocks: &Blocks, loops: &Loops) -> Temps {
    let mut total = Temps::new();
    for (_, block) in blocks.iter() {
        add_temps(&mut total, temps_of(block, loops), 1);
    }
    total
}

/// Replaces the forms that only the front end uses.
pub fn prepare(function: &mut Function) {
    let Function { blocks, loops, .. } = function;
    for (_, block) in blocks.iter_mut() {
        block.stmts = std::mem::take(&mut block.stmts)
            .into_iter()
            .map(|stmt| convert_stmt(stmt, loops))
            .collect();
        block.cond = block.cond.as_ref().map(convert);
        block.values = block.values.as_ref().map(convert_multi);
    }
}

pub fn run(function: &mut Function) {
    let Function {
        blocks,
        loops,
        fixed,
        ..
    } = function;
    for round in 0..12 {
        if round >= 3 {
            let mut changed = fold_const_temps(blocks, loops);
            for (_, block) in blocks.iter_mut() {
                changed |= fold_constants(block, loops);
            }
            if !changed {
                break;
            }
        }
        let live = liveness(blocks, loops);
        for (id, block) in blocks.iter_mut() {
            drop_dead_packs(block, loops, live.row(id));
        }
        let temps = count_temps(blocks, loops);
        let open = open_registers(blocks, loops);
        for (id, block) in blocks.iter_mut() {
            let live = |reg| live.has(id, reg);
            let open = open.row(id);
            let mut code = Code::new(block, loops, fixed);
            code.propagate_copies(&live, &open);
            code.inline(&live, &temps, &open);
            code.fold_iterator_call(&live, &open);
            code.finish();
        }
    }
    drop_redundant_stores(blocks, loops);
    // Values in their places make room for a table, and the other way round.
    for _ in 0..16 {
        let mut changed = false;
        for (_, block) in blocks.iter_mut() {
            changed |= fold_tables(block, loops);
        }
        let live = liveness(blocks, loops);
        let open = open_registers(blocks, loops);
        // Temp counts of the whole function, updated for the block at hand.
        let mut temps = count_temps(blocks, loops);
        for (id, block) in blocks.iter_mut() {
            let live = |reg| live.has(id, reg);
            let open = open.row(id);
            add_temps(&mut temps, temps_of(block, loops), -1);
            let mut code = Code::new(block, loops, fixed);
            code.propagate_copies(&live, &open);
            code.finish();
            let before = temps_of(block, loops);
            add_temps(&mut temps, before.clone(), 1);
            let mut code = Code::new(block, loops, fixed);
            code.tables = true;
            let count = code.stmts.len();
            code.inline(&live, &temps, &open);
            changed |= code.stmts.len() != count;
            code.finish();
            add_temps(&mut temps, before, -1);
            add_temps(&mut temps, temps_of(block, loops), 1);
        }
        if !changed {
            break;
        }
    }
}
