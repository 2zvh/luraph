//! Drops what Luraph computes for nobody: arithmetic on its own keys whose
//! results only go into more of the same. Values that the script computes and
//! never reads stay.

use super::cfg;
use super::ir::*;
use super::simplify::{Node, Part, Uses, any, block_parts, open_registers, open_step, stmt_parts};
use std::collections::{HashMap, HashSet, VecDeque};
use std::rc::Rc;

/// Numbers from here on may be Luraph's.
const LARGE: f64 = 65_536.0;

/// Whether a number looks like one of Luraph's: large, and neither round nor
/// a power of two or the mask below it.
pub fn is_random(value: f64) -> bool {
    let value = value.abs();
    let bits = value as u64;
    let is_power = |bits: u64| bits & bits.wrapping_sub(1) == 0;
    value >= LARGE && value % 1000.0 != 0.0 && !is_power(bits) && !is_power(bits + 1)
}

/// Whether a value has a trace of Luraph's arithmetic.
fn is_marked(part: Part<'_>) -> bool {
    part.any(&mut |node| match node.expr().map(|expr| &**expr) {
        Some(Expr::Const(value)) => value.number().is_some_and(is_random),
        Some(Expr::Global(name)) => name.starts_with("bit32."),
        Some(Expr::Call(function, args)) => {
            function.is_global("type") && args.items.iter().all(|arg| arg.number().is_some())
        }
        _ => false,
    })
}

#[derive(Clone, Eq, Hash, PartialEq)]
enum Var {
    Reg(i64),
    /// The results of a call, or a variable that has a name already.
    Temp(Name),
    /// The results of a call that nothing reads.
    Dropped(usize),
}

/// A statement as the analysis sees it.
#[derive(Default)]
struct Step {
    reads: Vec<usize>,
    writes: Vec<usize>,
    /// It may go if nothing needs what it writes.
    optional: bool,
    marked: bool,
}

/// The variables of a function by number, and the calls that only compute.
#[derive(Default)]
struct Survey {
    index: HashMap<Var, usize>,
    computed: HashSet<Name>,
}

impl Survey {
    fn number(&mut self, var: Var) -> usize {
        let next = self.index.len();
        *self.index.entry(var).or_insert(next)
    }

    /// Whether evaluating an expression does nothing but give its value.
    fn is_quiet(&self, expr: &E) -> bool {
        matches!(&**expr, Expr::Const(_) | Expr::Global(_) | Expr::Vararg(_))
            || self.is_computed(expr)
    }

    /// Whether an expression is arithmetic, a number or a copy.
    fn is_computed(&self, expr: &E) -> bool {
        match &**expr {
            Expr::Const(value) => value.number().is_some(),
            Expr::Reg(_) | Expr::Upval(_) | Expr::Local(_) => true,
            Expr::TempVal(temp, _) => self.computed.contains(temp),
            Expr::Global(name) => name.split('.').next() == Some("bit32"),
            Expr::Index(object, key) => key.number().is_some() && self.is_quiet(object),
            Expr::Bin(op, a, b) => *op != Op::Concat && self.is_quiet(a) && self.is_quiet(b),
            Expr::Un(_, value) => self.is_quiet(value),
            Expr::Call(function, args) => self.only_computes(function, args),
            _ => false,
        }
    }

    fn only_computes(&self, function: &E, args: &Multi) -> bool {
        let is_library = matches!(&**function, Expr::Global(name)
            if name.starts_with("bit32.") || matches!(&**name, "table.pack" | "type"));
        is_library && self.are_quiet(args)
    }

    fn are_quiet(&self, values: &Multi) -> bool {
        values.items.iter().all(|value| self.is_quiet(value))
            && match &values.tail {
                None | Some(Tail::Vararg(_)) => true,
                Some(Tail::Temp(temp, _)) => self.computed.contains(temp),
                Some(Tail::Call(call)) => self.is_computed(call),
            }
    }

    /// Calls may take results of calls in other blocks.
    fn find_computed(&mut self, blocks: &Blocks) {
        loop {
            let before = self.computed.len();
            for (_, block) in blocks.iter() {
                for stmt in &block.stmts {
                    let computed = match stmt {
                        Stmt::Invoke(temp, function, args)
                            if self.only_computes(function, args) =>
                        {
                            temp
                        }
                        Stmt::Temp(temp, call) if self.is_computed(call) => temp,
                        _ => continue,
                    };
                    self.computed.insert(Rc::clone(computed));
                }
            }
            if self.computed.len() == before {
                break;
            }
        }
    }

    /// What code reads once variables have names.
    fn named<'a>(&mut self, parts: impl Iterator<Item = Part<'a>>) -> Step {
        let mut step = Step::default();
        let mut read = Vec::new();
        for part in parts {
            step.marked |= is_marked(part);
            part.walk(&mut |node| match node {
                Node::Tail(Tail::Temp(temp, _)) => read.push(Rc::clone(temp)),
                node => match node.expr().map(|expr| &**expr) {
                    Some(Expr::Local(name) | Expr::TempVal(name, _)) => read.push(Rc::clone(name)),
                    Some(Expr::Func(child)) => read.extend(child.words().iter().cloned()),
                    _ => {}
                },
            });
        }
        step.reads = read
            .into_iter()
            .map(|name| self.number(Var::Temp(name)))
            .collect();
        step
    }

    /// Closures read the registers in `opened` at any time.
    fn step(&mut self, stmt: &Stmt, loops: &Loops, opened: &HashSet<i64>) -> Step {
        let mut step = self.reads(Uses::of_stmt(stmt, loops));
        let is_own = |target: &E| target.reg().is_some_and(|reg| !opened.contains(&reg));
        step.optional = match stmt {
            Stmt::Set(target, value) => is_own(target) && self.is_computed(value),
            Stmt::Assign(assign) => assign
                .single()
                .is_some_and(|(target, value)| is_own(target) && self.is_computed(value)),
            Stmt::Invoke(_, function, args) => self.only_computes(function, args),
            Stmt::Temp(_, call) | Stmt::Call(call) => self.is_computed(call),
            _ => false,
        };
        step.marked = stmt_parts(stmt, loops).into_iter().any(is_marked);
        match stmt {
            Stmt::Invoke(temp, ..) | Stmt::Temp(temp, _) => {
                step.writes.push(self.number(Var::Temp(Rc::clone(temp))));
            }
            Stmt::Call(_) => {
                let next = self.index.len();
                step.writes.push(self.number(Var::Dropped(next)));
            }
            _ => {}
        }
        step
    }

    fn reads(&mut self, uses: Uses) -> Step {
        let regs = uses.regs.into_iter().map(Var::Reg);
        let temps = uses.temps.into_iter().map(Var::Temp);
        let writes = uses.defs.into_iter().map(Var::Reg);
        Step {
            reads: regs.chain(temps).map(|var| self.number(var)).collect(),
            writes: writes.map(|var| self.number(var)).collect(),
            ..Step::default()
        }
    }
}

/// Variables that occur together in what could go, as a forest.
struct Groups(Vec<usize>);

impl Groups {
    fn root(&mut self, mut var: usize) -> usize {
        while self.0[var] != var {
            self.0[var] = self.0[self.0[var]];
            var = self.0[var];
        }
        var
    }

    fn join(&mut self, step: &Step) {
        let root = self.root(step.writes[0]);
        for &var in step.writes.iter().chain(&step.reads) {
            let other = self.root(var);
            self.0[other] = root;
        }
    }
}

/// The variables that are needed somewhere, as bits.
#[derive(Clone, Default, PartialEq)]
struct Needed(Vec<u64>);

impl Needed {
    fn has(&self, var: usize) -> bool {
        self.0
            .get(var / 64)
            .is_some_and(|word| word & 1 << (var % 64) != 0)
    }

    fn set(&mut self, var: usize, needed: bool) {
        if self.0.len() <= var / 64 {
            self.0.resize(var / 64 + 1, 0);
        }
        let bit = 1 << (var % 64);
        match needed {
            true => self.0[var / 64] |= bit,
            false => self.0[var / 64] &= !bit,
        }
    }

    fn add(&mut self, other: &Self) {
        if self.0.len() < other.0.len() {
            self.0.resize(other.0.len(), 0);
        }
        for (word, other) in self.0.iter_mut().zip(&other.0) {
            *word |= other;
        }
    }

    /// What the blocks that follow a block need.
    fn after(block: &Block, needed: &HashMap<Id, Self>) -> Self {
        let mut all = Self::default();
        for next in block.succ.iter().filter_map(|next| needed.get(next)) {
            all.add(next);
        }
        all
    }

    /// Goes back over a statement. False if nothing needs it.
    fn before(&mut self, step: &Step) -> bool {
        if step.optional && !step.writes.iter().any(|&var| self.has(var)) {
            return false;
        }
        for &var in &step.writes {
            self.set(var, false);
        }
        for &var in &step.reads {
            self.set(var, true);
        }
        true
    }
}

/// Drops the statements that nothing needs. Whether there were any.
pub fn sweep(function: &mut Function) -> bool {
    let Function { blocks, loops, .. } = function;
    let mut survey = Survey::default();
    survey.find_computed(blocks);
    let open = open_registers(blocks, loops);

    let mut steps: HashMap<Id, Vec<Step>> = HashMap::new();
    for (id, block) in blocks.iter() {
        let mut opened = open.row(id);
        let stmts = block.stmts.iter().map(|stmt| {
            let step = survey.step(stmt, loops, &opened);
            open_step(stmt, loops, &mut opened);
            step
        });
        let mut list: Vec<Step> = stmts.collect();
        let mut end = survey.reads(Uses::of_end(block));
        for reg in block.vars.iter().filter_map(|variable| variable.reg()) {
            end.writes.push(survey.number(Var::Reg(reg)));
        }
        list.push(end);
        steps.insert(id, list);
    }
    let mut needed: HashMap<Id, Needed> = HashMap::new();
    let mut queue: VecDeque<Id> = blocks.ids().into_iter().rev().collect();
    let mut queued: HashSet<Id> = queue.iter().copied().collect();
    while let Some(id) = queue.pop_front() {
        queued.remove(&id);
        let mut now = Needed::after(&blocks[id], &needed);
        for step in steps[&id].iter().rev() {
            now.before(step);
        }
        let known = needed.entry(id).or_default();
        let mut all = known.clone();
        all.add(&now);
        if all != *known {
            *known = all;
            for &pred in &blocks[id].preds {
                if queued.insert(pred) {
                    queue.push_back(pred);
                }
            }
        }
    }

    let mut unneeded = Vec::new();
    let mut groups = Groups((0..survey.index.len()).collect());
    for id in blocks.ids() {
        let mut now = Needed::after(&blocks[id], &needed);
        for (at, step) in steps[&id].iter().enumerate().rev() {
            if !now.before(step) {
                groups.join(step);
                unneeded.push((id, at));
            }
        }
    }
    let of = |groups: &mut Groups, (id, at): (Id, usize)| groups.root(steps[&id][at].writes[0]);
    let marked = unneeded.iter().filter(|(id, at)| steps[id][*at].marked);
    let luraph: HashSet<_> = marked.map(|&place| of(&mut groups, place)).collect();
    unneeded.retain(|&place| luraph.contains(&of(&mut groups, place)));
    // From the last statement of each block to its first.
    for &(id, at) in &unneeded {
        blocks[id].stmts.remove(at);
    }
    !unneeded.is_empty()
}

/// The headers of numeric loops without a body.
fn empty_loops(blocks: &Blocks) -> HashSet<Id> {
    let is_empty = |(id, block): &(Id, &Block)| block.kind == Kind::For && block.succ[0] == *id;
    blocks
        .iter()
        .filter(is_empty)
        .map(|(_, block)| block.header)
        .collect()
}

/// Drops numeric loops that have nothing left to do, but not those that had
/// nothing to do from the start.
fn drop_loops(function: &mut Function, idle: &HashSet<Id>) -> bool {
    let Function { blocks, loops, .. } = function;
    let plain = |expr: &E| {
        !any(expr, &mut |node| {
            let expr = node.expr().map(|expr| &**expr);
            !matches!(
                expr,
                Some(Expr::Const(_) | Expr::Reg(_) | Expr::Bin(..) | Expr::Un(..))
            )
        })
    };
    let mut gone = empty_loops(blocks);
    gone.retain(|header| !idle.contains(header) && loops[*header].iter().all(plain));
    for (_, block) in blocks.iter_mut() {
        if block.kind == Kind::For && gone.contains(&block.header) {
            block.kind = Kind::Goto;
            block.succ.remove(0);
            block.vars.clear();
        }
        let is_gone = |stmt: &Stmt| matches!(stmt, Stmt::ForPrep(header) if gone.contains(header));
        block.stmts.retain(|stmt| !is_gone(stmt));
    }
    !gone.is_empty()
}

/// The same once variables have names and the functions that captured them are
/// known. Values that nothing needs anywhere go, wherever they are assigned.
pub fn drop_unread(function: &mut Function) {
    let Function { blocks, loops, .. } = &mut *function;
    let mut survey = Survey::default();
    survey.find_computed(blocks);
    let mut places = Vec::new();
    let mut steps = Vec::new();
    for (id, block) in blocks.iter() {
        for (at, stmt) in block.stmts.iter().enumerate() {
            let mut step = survey.named(stmt_parts(stmt, loops).into_iter());
            step.optional = match stmt {
                Stmt::Assign(assign) => assign.single().is_some_and(|(target, value)| {
                    target.local().is_some() && survey.is_computed(value)
                }),
                Stmt::Temp(_, call) => survey.is_computed(call),
                _ => false,
            };
            let written = match stmt {
                Stmt::Assign(assign) => assign.targets.iter().filter_map(|to| to.local()).collect(),
                Stmt::Temp(temp, _) => vec![temp],
                _ => Vec::new(),
            };
            let written = written.into_iter().map(|name| Var::Temp(Rc::clone(name)));
            step.writes = written.map(|var| survey.number(var)).collect();
            places.push((id, at));
            steps.push(step);
        }
        places.push((id, block.stmts.len()));
        steps.push(survey.named(block_parts(block)));
    }
    let mut needed = Needed::default();
    let mut waiting: Vec<usize> = (0..steps.len()).collect();
    loop {
        let before = waiting.len();
        waiting.retain(|&at| {
            let step: &Step = &steps[at];
            let is_needed = !step.optional || step.writes.iter().any(|&var| needed.has(var));
            if is_needed {
                step.reads.iter().for_each(|&var| needed.set(var, true));
            }
            !is_needed
        });
        if waiting.len() == before {
            break;
        }
    }
    let mut groups = Groups((0..survey.index.len()).collect());
    waiting.iter().for_each(|&at| groups.join(&steps[at]));
    let marked = waiting.iter().filter(|&&at| steps[at].marked);
    let luraph: HashSet<_> = marked.map(|&at| groups.root(steps[at].writes[0])).collect();
    waiting.retain(|&at| luraph.contains(&groups.root(steps[at].writes[0])));
    for &at in waiting.iter().rev() {
        let (id, place) = places[at];
        blocks[id].stmts.remove(place);
    }
    if !waiting.is_empty() {
        cfg::thread_empty(function);
    }
}

/// Drops all that nothing needs. Whether there was any.
pub fn run(function: &mut Function) -> bool {
    let idle = empty_loops(&function.blocks);
    let mut changed = false;
    while sweep(function) {
        changed = true;
        cfg::thread_empty(function);
        if drop_loops(function, &idle) {
            function.blocks.recompute_preds();
            cfg::thread_empty(function);
        }
    }
    changed
}
