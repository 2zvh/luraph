//! The control flow graph of one function, as the walk left it.

use super::ir::*;
use super::structure::negate;
use crate::{dominators, graph};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

const MISSING: u32 = u32::MAX;

/// Rows of a graph: offsets into one list of targets.
pub struct Rows {
    pub offsets: Vec<u32>,
    pub targets: Vec<u32>,
}

impl Rows {
    pub fn new<'a>(rows: impl Iterator<Item = &'a [Id]>) -> Self {
        let (mut offsets, mut targets) = (vec![0], Vec::new());
        for row in rows {
            targets.extend(row.iter().map(|&id| id as u32));
            offsets.push(targets.len() as u32);
        }
        Self { offsets, targets }
    }
}

/// Edges by block id; ids without a block have none.
pub fn successors(blocks: &Blocks) -> Rows {
    Rows::new((0..blocks.bound()).map(|id| blocks.get(id).map_or(&[][..], |block| &block.succ)))
}

pub fn predecessors(blocks: &Blocks) -> Rows {
    Rows::new((0..blocks.bound()).map(|id| blocks.get(id).map_or(&[][..], |block| &block.preds)))
}

struct Builder {
    blocks: Blocks,
    heads: Vec<Option<Id>>,
    origins: Vec<Name>,
}

impl Builder {
    fn head(&mut self, index: usize) -> Id {
        if let Some(id) = self.heads[index] {
            return id;
        }
        let id = self.blocks.add(Block::new(Rc::clone(&self.origins[index])));
        self.heads[index] = Some(id);
        id
    }

    fn fill(&mut self, id: Id, Tree { stmts, end }: Tree) {
        let block = &mut self.blocks[id];
        block.stmts = stmts;
        match end {
            End::None => block.kind = Kind::End,
            End::Error(error) => {
                block.kind = Kind::Error;
                block.error = error;
            }
            End::Branch(condition, trees) => {
                block.kind = Kind::Cond;
                block.cond = Some(condition);
                let origin = Rc::clone(&block.origin);
                let path = block.path.clone();
                let sides = ['t', 'e'].map(|side| {
                    let mut block = Block::new(Rc::clone(&origin));
                    block.path = format!("{path}{side}");
                    self.blocks.add(block)
                });
                self.blocks[id].succ = sides.to_vec();
                for (side, tree) in sides.into_iter().zip(*trees) {
                    self.fill(side, tree);
                }
            }
            End::Next(next) => {
                let next = self.head(next);
                self.blocks[id].succ = vec![next];
            }
            End::Return(values) => {
                block.kind = Kind::Return;
                block.values = Some(values);
            }
            End::Crash => block.kind = Kind::Crash,
        }
    }
}

pub fn build(Code { entry, nodes }: Code) -> Function {
    let (origins, trees): (Vec<_>, Vec<_>) = nodes.into_iter().unzip();
    let mut builder = Builder {
        blocks: Blocks::default(),
        heads: vec![None; origins.len()],
        origins,
    };
    for (index, tree) in trees.into_iter().enumerate() {
        let id = builder.head(index);
        builder.fill(id, tree);
    }
    let entry = builder.head(entry);
    let mut blocks = builder.blocks;
    blocks.recompute_preds();
    Function {
        entry,
        blocks,
        loops: Vec::new(),
        fixed: HashSet::new(),
    }
}

/// Splits `classes` until blocks of one class have successors of one class.
fn refine(blocks: &Blocks, ids: &[Id], classes: &mut [u32]) {
    let mut index = vec![MISSING; blocks.bound()];
    for (i, &id) in ids.iter().enumerate() {
        index[id] = i as u32;
    }
    let mut rows = Rows::new(ids.iter().map(|&id| blocks[id].succ.as_slice()));
    for target in &mut rows.targets {
        *target = index[*target as usize];
    }
    graph::refine(classes, &rows.offsets, &rows.targets);
}

/// The instructions that step a for loop. One loop may have several: at the
/// start, at the end of the body and for each `continue`.
fn loop_steps(blocks: &Blocks) -> HashSet<Name> {
    let steps = blocks.iter().filter(|(_, block)| {
        let last = block
            .stmts
            .last()
            .filter(|_| block.path.is_empty() && block.kind == Kind::Cond);
        match last {
            Some(Stmt::Invoke(_, callee, args)) => {
                args.is_empty() && matches!(**callee, Expr::Pseudo(..))
            }
            Some(Stmt::Set(target, value)) => match (&**target, &**value) {
                (Expr::Pseudo(counter, depth), Expr::Bin(Op::Add, a, step)) => {
                    a.is_pseudo(counter, *depth) && matches!(**step, Expr::Pseudo(..))
                }
                _ => false,
            },
            _ => false,
        }
    });
    steps.map(|(_, block)| Rc::clone(&block.origin)).collect()
}

/// Merges blocks that behave identically: the same statements up to the names
/// of call temps, then equivalent successors. The walk keeps a state apart by
/// its decryption overlay, so two paths can reach copies of the same code;
/// left alone, such copies make loops irreducible.
pub fn merge_equivalent(entry: Id, blocks: &mut Blocks) {
    type Shape = (u32, Vec<Name>);
    let steps = loop_steps(blocks);
    let mut texts: HashMap<String, u32> = HashMap::new();
    let mut cache: HashMap<Id, Shape> = HashMap::new();
    loop {
        let ids = blocks.ids();
        let mut defined: HashMap<Name, Id> = HashMap::new();
        for (id, block) in blocks.iter() {
            cache.entry(id).or_insert_with(|| {
                let (text, temps) = shape(block, steps.contains(&block.origin));
                let next = texts.len() as u32;
                (*texts.entry(text).or_insert(next), temps)
            });
            for stmt in &block.stmts {
                if let Stmt::Invoke(temp, ..) = stmt {
                    defined.insert(Rc::clone(temp), id);
                }
            }
        }
        let mut forced: HashSet<Id> = HashSet::new();
        let (same, renamed) = loop {
            let mut classes = Vec::with_capacity(ids.len());
            let mut seen: HashMap<(bool, usize), u32> = HashMap::new();
            for &id in &ids {
                let key = if forced.contains(&id) {
                    (true, id)
                } else {
                    (false, cache[&id].0 as usize)
                };
                let next = seen.len() as u32;
                classes.push(*seen.entry(key).or_insert(next));
            }
            refine(blocks, &ids, &mut classes);
            let mut first: HashMap<u32, Id> = HashMap::new();
            for (&id, &class) in ids.iter().zip(&classes) {
                let kept = first.entry(class).or_insert(id);
                if id == entry {
                    *kept = entry;
                }
            }
            let mut same = vec![0; blocks.bound()];
            for (&id, class) in ids.iter().zip(&classes) {
                same[id] = first[class];
            }
            let pairs = |id: Id| cache[&id].1.iter().zip(&cache[&same[id]].1);
            let mut renamed: HashMap<Name, Name> = HashMap::new();
            for &id in ids.iter().filter(|&&id| same[id] != id) {
                for (a, b) in pairs(id) {
                    if a != b && defined.get(a) == Some(&id) {
                        renamed.insert(Rc::clone(a), Rc::clone(b));
                    }
                }
            }
            let bad: Vec<_> = ids
                .iter()
                .copied()
                .filter(|&id| {
                    same[id] != id
                        && pairs(id).any(|(a, b)| {
                            renamed.get(a).unwrap_or(a) != renamed.get(b).unwrap_or(b)
                        })
                })
                .collect();
            if bad.is_empty() {
                break (same, renamed);
            }
            forced.extend(bad);
        };
        if ids.iter().all(|&id| same[id] == id) {
            return;
        }
        for &id in ids.iter().filter(|&&id| same[id] != id) {
            blocks.remove(id);
        }
        let mut names = TempNames {
            names: &renamed,
            closures: HashSet::new(),
        };
        for (_, block) in blocks.iter_mut() {
            for next in &mut block.succ {
                *next = same[*next];
            }
            if !renamed.is_empty() {
                for stmt in &mut block.stmts {
                    names.stmt(stmt);
                }
                block.cond = block.cond.as_ref().map(|cond| names.expr(cond));
                block.values = block.values.as_ref().map(|values| names.multi(values));
            }
        }
        if !renamed.is_empty() {
            // Statements were rewritten.
            cache.clear();
        }
        blocks.recompute_preds();
    }
}

/// A block's text with its temps numbered by first use, and their names.
/// Copies of a loop step count as one wherever they are.
fn shape(block: &Block, step: bool) -> (String, Vec<Name>) {
    let origin = if step { "step" } else { &*block.origin };
    let mut text = Text(format!("{origin}\n{}\n{:?}", block.path, block.kind));
    for stmt in &block.stmts {
        text.0.push('\n');
        text.stmt(stmt);
    }
    if let Some(cond) = &block.cond {
        text.0.push_str("\n? ");
        text.expr(cond);
    }
    if let Some(values) = &block.values {
        text.0.push_str("\nret ");
        text.multi(values);
    }
    if !block.error.is_empty() {
        text.0.push_str("\nerr ");
        text.0.push_str(&block.error);
    }
    let text = text.0;
    let mut temps: Vec<Name> = Vec::new();
    let mut output = String::with_capacity(text.len());
    let mut done = 0;
    temp_names(&text, |start, end| {
        let name = &text[start..end];
        let index = temps
            .iter()
            .position(|temp| **temp == *name)
            .unwrap_or_else(|| {
                temps.push(name.into());
                temps.len() - 1
            });
        output.push_str(&text[done..start]);
        output.push_str(&format!("#{index}"));
        done = end;
    });
    output.push_str(&text[done..]);
    (output, temps)
}

/// Skips empty blocks (dispatcher hops).
pub fn skip_empty(function: &mut Function) {
    let blocks = &mut function.blocks;
    fn target(blocks: &Blocks, mut id: Id) -> Id {
        let mut seen = Vec::new();
        loop {
            let block = &blocks[id];
            if block.kind != Kind::Goto || !block.stmts.is_empty() {
                return id;
            }
            let next = block.succ[0];
            if next == id || seen.contains(&next) {
                return id;
            }
            seen.push(id);
            id = next;
        }
    }
    let entry = target(blocks, function.entry);
    function.entry = entry;
    for id in blocks.ids() {
        let succ = blocks[id]
            .succ
            .iter()
            .map(|&next| target(blocks, next))
            .collect();
        let block = &mut blocks[id];
        block.succ = succ;
        if block.kind == Kind::Cond && block.succ[0] == block.succ[1] {
            block.kind = Kind::Goto;
            block.succ.truncate(1);
            block.cond = None;
        }
    }
    let reached = reachable(entry, blocks);
    for id in blocks.ids() {
        if !reached[id] {
            blocks.remove(id);
        }
    }
    blocks.recompute_preds();
}

/// Skips empty blocks and joins straight-line chains.
pub fn thread_empty(function: &mut Function) {
    skip_empty(function);
    let entry = function.entry;
    let blocks = &mut function.blocks;
    let mut changed = true;
    while changed {
        changed = false;
        for id in blocks.ids() {
            let Some(block) = blocks.get(id).filter(|block| block.kind == Kind::Goto) else {
                continue;
            };
            let next = block.succ[0];
            if next == id || next == entry || blocks[next].preds.len() != 1 {
                continue;
            }
            let next_block = blocks.remove(next).expect("successor exists");
            for &after in &next_block.succ {
                if after != next
                    && let Some(after) = blocks.get_mut(after)
                {
                    for pred in &mut after.preds {
                        if *pred == next {
                            *pred = id;
                        }
                    }
                }
            }
            let block = &mut blocks[id];
            block.stmts.extend(next_block.stmts);
            block.kind = next_block.kind;
            block.cond = next_block.cond;
            block.succ = next_block.succ;
            block.values = next_block.values;
            block.error = next_block.error;
            block.vars = next_block.vars;
            block.header = next_block.header;
            changed = true;
        }
    }
    blocks.recompute_preds();
}

/// Makes one condition of tests that share a target: `a and b`, `a or b`.
/// Nested statements could only reach such a target with copies of its code.
pub fn join_conditions(blocks: &mut Blocks) {
    for id in blocks.ids().into_iter().rev() {
        while join_condition(blocks, id) {}
    }
}

fn join_condition(blocks: &mut Blocks, id: Id) -> bool {
    let test = |id: Id| {
        let block = blocks.get(id).filter(|block| block.kind == Kind::Cond)?;
        Some((block, block.cond.as_ref()?))
    };
    let Some((first, cond)) = test(id) else {
        return false;
    };
    let (then, other) = (first.succ[0], first.succ[1]);
    for (next, shared, op) in [(then, other, Op::And), (other, then, Op::Or)] {
        let Some((second, more)) = test(next) else {
            continue;
        };
        if next == id || !second.stmts.is_empty() || second.preds != [id] {
            continue;
        }
        // The second test's side that leads elsewhere must be the one that
        // the joined condition stands for.
        let (yes, no) = (second.succ[0], second.succ[1]);
        let (rest, as_is) = match (yes == shared, no == shared) {
            (false, true) => (yes, op == Op::And),
            (true, false) => (no, op == Op::Or),
            _ => continue,
        };
        let more = if as_is { Rc::clone(more) } else { negate(more) };
        let cond = bin(op, Rc::clone(cond), more);
        let block = &mut blocks[id];
        block.cond = Some(cond);
        block.succ = match op {
            Op::And => vec![rest, shared],
            _ => vec![shared, rest],
        };
        blocks.remove(next);
        blocks[shared].preds.retain(|&pred| pred != next);
        for pred in &mut blocks[rest].preds {
            if *pred == next {
                *pred = id;
            }
        }
        return true;
    }
    false
}

fn reachable(entry: Id, blocks: &Blocks) -> Vec<bool> {
    let mut seen = vec![false; blocks.bound()];
    let mut stack = vec![entry];
    while let Some(id) = stack.pop() {
        if !seen[id]
            && let Some(block) = blocks.get(id)
        {
            seen[id] = true;
            stack.extend(&block.succ);
        }
    }
    seen
}

/// Reverse post-order from `entry`.
pub fn order(entry: Id, blocks: &Blocks) -> Vec<Id> {
    let mut order = Vec::new();
    let mut seen = vec![false; blocks.bound()];
    let mut stack = vec![(entry, 0)];
    seen[entry] = true;
    while let Some((id, next)) = stack.last_mut() {
        if let Some(&target) = blocks[*id].succ.get(*next) {
            *next += 1;
            if !std::mem::replace(&mut seen[target], true) {
                stack.push((target, 0));
            }
        } else {
            order.push(*id);
            stack.pop();
        }
    }
    order.reverse();
    order
}

/// Immediate dominators by id, and each block's place in reverse post-order.
pub struct Dominators {
    parents: Vec<u32>,
    ranks: Vec<u32>,
}

impl Dominators {
    pub fn new(entry: Id, succ: &Rows, preds: &Rows) -> Self {
        let count = succ.offsets.len() - 1;
        let mut parents = vec![MISSING; count];
        let mut ranks = vec![MISSING; count];
        dominators::solve(
            entry as u32,
            (&succ.offsets, &succ.targets),
            (&preds.offsets, &preds.targets),
            &mut parents,
            &mut ranks,
        );
        Self { parents, ranks }
    }

    /// The rank of a block; unreached blocks come last.
    pub fn rank(&self, id: Id) -> u32 {
        self.ranks.get(id).copied().unwrap_or(MISSING)
    }

    pub fn reached(&self, id: Id) -> bool {
        self.parent(id).is_some()
    }

    /// The immediate dominator: the entry's is itself.
    pub fn parent(&self, id: Id) -> Option<Id> {
        self.parents
            .get(id)
            .filter(|&&parent| parent != MISSING)
            .map(|&parent| parent as Id)
    }

    pub fn dominates(&self, a: Id, mut b: Id) -> bool {
        loop {
            if a == b {
                return true;
            }
            match self.parent(b) {
                Some(parent) if parent != b => b = parent,
                _ => return false,
            }
        }
    }
}
