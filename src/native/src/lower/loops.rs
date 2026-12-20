//! Recognises Luraph's loop instructions as `for` blocks.

use super::ir::*;
use super::simplify::map_expr;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

pub fn recognize(function: &mut Function) {
    for id in function.blocks.ids() {
        if function.blocks.get(id).is_some() && !numeric(function, id) {
            generic(function, id);
        }
    }

    // Hidden loop variables are gone now, except a compiled function's own.
    let mut read = HashSet::new();
    for (_, block) in function.blocks.iter() {
        if let Some(cond) = &block.cond {
            pseudos(cond, &mut read);
        }
        if let Some(values) = &block.values {
            pseudos_of(values, &mut read);
        }
        if block.is_loop() {
            for expr in &function.loops[block.header] {
                pseudos(expr, &mut read);
            }
        }
        for stmt in &block.stmts {
            let mut direct = |expr: &E| {
                if !matches!(**expr, Expr::Pseudo(..)) {
                    pseudos(expr, &mut read);
                }
            };
            match stmt {
                Stmt::Set(target, value) => {
                    direct(target);
                    direct(value);
                }
                Stmt::Invoke(_, callee, args) => {
                    direct(callee);
                    pseudos_of(args, &mut read);
                }
                Stmt::SetList(table, _, values) => {
                    direct(table);
                    pseudos_of(values, &mut read);
                }
                Stmt::ForPrep(header) => {
                    for expr in &function.loops[*header] {
                        pseudos(expr, &mut read);
                    }
                }
                _ => {}
            }
        }
    }
    for (_, block) in function.blocks.iter_mut() {
        block.stmts.retain(|stmt| match stmt {
            Stmt::Set(target, _) => match &**target {
                Expr::Pseudo(name, depth) => {
                    name.starts_with("JIT") && read.contains(&(Rc::clone(name), *depth))
                }
                _ => true,
            },
            _ => true,
        });
    }
}

fn pseudos_of(values: &Multi, found: &mut HashSet<(Name, i64)>) {
    for item in &values.items {
        pseudos(item, found);
    }
}

/// `pseudo = value` at this loop depth.
fn prep(stmt: &Stmt, depth: i64) -> Option<(&Name, &E)> {
    match stmt {
        Stmt::Set(target, value) => match &**target {
            Expr::Pseudo(name, d) if *d == depth => Some((name, value)),
            _ => None,
        },
        _ => None,
    }
}

fn sets(stmt: &Stmt, names: &[&Name], depth: i64) -> bool {
    prep(stmt, depth).is_some_and(|(name, _)| names.contains(&name))
}

type Values = HashMap<Name, E>;

/// Predecessors that set all of the loop's hidden variables.
fn preps(blocks: &Blocks, id: Id, names: &[&Name], depth: i64) -> Vec<(Id, Values)> {
    let mut found = Vec::new();
    for &pred in &blocks[id].preds {
        let values: Values = blocks[pred]
            .stmts
            .iter()
            .filter_map(|stmt| prep(stmt, depth))
            .map(|(name, value)| (Rc::clone(name), Rc::clone(value)))
            .collect();
        if names.iter().all(|&name| values.contains_key(name)) {
            found.push((pred, values));
        }
    }
    found
}

fn pure_moves(stmts: &[Stmt]) -> bool {
    stmts.iter().all(|stmt| match stmt {
        Stmt::Set(target, value) => {
            target.is_slot() && (value.is_slot() || matches!(**value, Expr::Const(_)))
        }
        _ => false,
    })
}

/// Register moves at the loop head run before every evaluation of the header:
/// once after the prep, and in a new block on every back edge.
fn moves_to_latches(blocks: &mut Blocks, id: Id, prep: Id, moves: &[Stmt]) {
    let latches: Vec<_> = blocks[id]
        .preds
        .iter()
        .copied()
        .filter(|&pred| pred != prep)
        .collect();
    for latch in latches {
        let mut block = Block::new(Rc::clone(&blocks[latch].origin));
        block.stmts = moves.to_vec();
        block.succ = vec![id];
        let new = blocks.add(block);
        redirect(blocks, latch, id, new);
    }
    blocks.recompute_preds();
}

fn redirect(blocks: &mut Blocks, id: Id, from: Id, to: Id) {
    for next in &mut blocks[id].succ {
        if *next == from {
            *next = to;
        }
    }
}

fn strip_zero(value: &E) -> E {
    match &**value {
        Expr::Bin(Op::Add, a, b) if b.constant().is_some_and(|value| value.is(0)) => Rc::clone(a),
        _ => Rc::clone(value),
    }
}

fn numeric(function: &mut Function, id: Id) -> bool {
    let Function { blocks, loops, .. } = function;
    let head = &blocks[id];
    if head.kind != Kind::Cond {
        return false;
    }
    // counter = counter + step
    let Some((Stmt::Set(target, value), before)) = head.stmts.split_last() else {
        return false;
    };
    let (Expr::Pseudo(counter, depth), Expr::Bin(Op::Add, a, step)) = (&**target, &**value) else {
        return false;
    };
    let depth = *depth;
    let Expr::Pseudo(step, _) = &**step else {
        return false;
    };
    if !a.is_pseudo(counter, depth) {
        return false;
    }
    let (counter, step) = (Rc::clone(counter), Rc::clone(step));
    if !pure_moves(before) {
        run_once(blocks, id, &counter, &step, depth);
        return false;
    }
    // if step <= 0
    match head.cond.as_deref() {
        Some(Expr::Bin(Op::Le, a, zero))
            if a.is_pseudo(&step, depth) && zero.constant().is_some_and(|value| value.is(0)) => {}
        _ => return false,
    }
    let sides = head.succ.clone();
    let mut found: Option<(i64, Id, Id)> = None;
    let mut limit = None;
    for &side in &sides {
        let block = &blocks[side];
        if block.kind != Kind::Cond || !block.stmts.is_empty() {
            return false;
        }
        let Some(Expr::Bin(Op::Ge | Op::Le, a, b)) = block.cond.as_deref() else {
            return false;
        };
        let Expr::Pseudo(name, _) = &**b else {
            return false;
        };
        if !a.is_pseudo(&counter, depth) {
            return false;
        }
        limit = Some(Rc::clone(name));
        let (enter, exit) = (&blocks[block.succ[0]], block.succ[1]);
        let [Stmt::Set(variable, value)] = &enter.stmts[..] else {
            return false;
        };
        let Some(variable) = variable.reg() else {
            return false;
        };
        if enter.kind != Kind::Goto || !value.is_pseudo(&counter, depth) {
            return false;
        }
        let this = (variable, enter.succ[0], exit);
        if found.is_some_and(|found| found != this) {
            return false;
        }
        found = Some(this);
    }
    let (Some((variable, body, exit)), Some(limit)) = (found, limit) else {
        return false;
    };
    let names = [&step, &limit, &counter];
    let mut before_loop = preps(blocks, id, &names, depth);
    if before_loop.len() > 1 {
        let ids: Vec<_> = before_loop.iter().map(|(pred, _)| *pred).collect();
        if join_preps(blocks, id, &ids, |stmt| sets(stmt, &names, depth)).is_some() {
            before_loop = preps(blocks, id, &names, depth);
        }
    }
    let [(prep_id, values)] = &before_loop[..] else {
        return false;
    };
    let prep_id = *prep_id;
    let step_value = strip_zero(&values[&step]);
    let limit_value = strip_zero(&values[&limit]);
    let start = match (&*values[&counter], &*step_value) {
        (Expr::Bin(Op::Sub, a, b), _)
            if b.is_pseudo(&step, depth) || expr_text(b) == expr_text(&step_value) =>
        {
            Rc::clone(a)
        }
        (Expr::Const(Val::Int(a)), Expr::Const(Val::Int(b))) => int(a + b),
        (Expr::Const(a), Expr::Const(b)) => match (a.number(), b.number()) {
            (Some(a), Some(b)) => Rc::new(Expr::Const(Val::Float(a + b))),
            _ => return false,
        },
        _ => return false,
    };
    let before = {
        let stmts = &blocks[id].stmts;
        stmts[..stmts.len() - 1].to_vec()
    };
    for &side in &sides {
        let Some(block) = blocks.remove(side) else {
            continue;
        };
        for next in block.succ {
            if blocks
                .get(next)
                .is_some_and(|next| next.kind == Kind::Goto && next.succ == [body])
            {
                blocks.remove(next);
            }
        }
    }
    let header = loops.len();
    loops.push(vec![start, limit_value, step_value]);
    let head = &mut blocks[id];
    head.stmts.clear();
    head.kind = Kind::For;
    head.cond = None;
    head.succ = vec![body, exit];
    head.vars = vec![Rc::new(Expr::Reg(variable))];
    head.header = header;
    place_prep(&mut blocks[prep_id], header, |stmt| {
        sets(stmt, &names, depth)
    });
    blocks.recompute_preds();
    if !before.is_empty() {
        moves_to_latches(blocks, id, prep_id, &before);
        blocks[prep_id].stmts.extend(before);
    }
    true
}

/// A header that holds its own prep runs at most once: put the prep values in
/// place of the hidden variables.
fn run_once(blocks: &mut Blocks, id: Id, counter: &Name, step: &Name, depth: i64) {
    let stmts = &blocks[id].stmts;
    let mut values: Values = stmts[..stmts.len() - 1]
        .iter()
        .filter_map(|stmt| prep(stmt, depth))
        .map(|(name, value)| (Rc::clone(name), strip_zero(value)))
        .collect();
    let raw = stmts[..stmts.len() - 1]
        .iter()
        .filter_map(|stmt| prep(stmt, depth))
        .filter(|(name, _)| *name == counter)
        .last()
        .map(|(_, value)| Rc::clone(value));
    let (Some(raw), Some(step_value)) = (raw, values.get(step).cloned()) else {
        return;
    };
    let Expr::Bin(Op::Sub, start, b) = &*raw else {
        return;
    };
    if !b.is_pseudo(step, depth) {
        return;
    }
    values.insert(Rc::clone(counter), Rc::clone(start));
    let mut replace = |expr: &E| match &**expr {
        Expr::Pseudo(name, d) if *d == depth => values.get(name).cloned(),
        _ => None,
    };
    let head = &mut blocks[id];
    head.stmts.pop();
    head.stmts.retain(|stmt| prep(stmt, depth).is_none());
    head.cond = head.cond.as_ref().map(|cond| map_expr(cond, &mut replace));
    for side in head.succ.clone() {
        let block = &mut blocks[side];
        block.cond = block.cond.as_ref().map(|cond| map_expr(cond, &mut replace));
        for next in block.succ.clone() {
            for stmt in &mut blocks[next].stmts {
                if let Stmt::Set(_, value) = stmt {
                    *value = map_expr(value, &mut replace);
                }
            }
        }
    }
    let number = |expr: &E| -> Option<f64> {
        match &**expr {
            Expr::Reg(reg) => blocks[id].stmts.iter().rev().find_map(|stmt| match stmt {
                Stmt::Set(target, value) if target.reg() == Some(*reg) => Some(value.number()),
                _ => None,
            })?,
            _ => expr.number(),
        }
    };
    let succ = blocks[id].succ.clone();
    let limit = match blocks[succ[0]].cond.as_deref() {
        Some(Expr::Bin(_, _, limit)) => number(limit),
        _ => None,
    };
    if let (Some(first), Some(step), Some(limit)) = (number(start), number(&step_value), limit) {
        let (side, runs) = if step <= 0.0 {
            (succ[0], first >= limit)
        } else {
            (succ[1], first <= limit)
        };
        let next = blocks[side].succ[usize::from(!runs)];
        let head = &mut blocks[id];
        head.kind = Kind::Goto;
        head.cond = None;
        head.succ = vec![next];
        blocks.recompute_preds();
    }
}

fn generic(function: &mut Function, id: Id) -> bool {
    let Function { blocks, loops, .. } = function;
    let head = &blocks[id];
    if head.kind != Kind::Cond {
        return false;
    }
    // more, variables... = iterator()
    let Some((Stmt::Invoke(temp, callee, args), before)) = head.stmts.split_last() else {
        return false;
    };
    let Expr::Pseudo(iterator, depth) = &**callee else {
        return false;
    };
    if !pure_moves(before) || !args.is_empty() {
        return false;
    }
    if !matches!(head.cond.as_deref(), Some(Expr::TempVal(t, 1)) if t == temp) {
        return false;
    }
    let body = head.succ[0];
    let vars: Vec<_> = blocks[body]
        .stmts
        .iter()
        .enumerate()
        .map_while(|(i, stmt)| match stmt {
            Stmt::Set(target, value) => {
                let next =
                    matches!(&**value, Expr::TempVal(t, n) if t == temp && *n == i as i64 + 2);
                target.reg().filter(|_| next)
            }
            _ => None,
        })
        .collect();
    if vars.is_empty() {
        return false;
    }
    let (iterator, depth, before) = (Rc::clone(iterator), *depth, before.to_vec());
    let is_prep = |stmt: &Stmt| {
        prep(stmt, depth)
            .is_some_and(|(name, value)| *name == iterator && matches!(**value, Expr::GenIter(_)))
    };
    let mut found = Vec::new();
    for &pred in &blocks[id].preds {
        for (at, stmt) in blocks[pred].stmts.iter().enumerate() {
            if is_prep(stmt) {
                found.push((pred, at));
            }
        }
    }
    if found.len() > 1 {
        let ids: Vec<_> = found.iter().map(|(pred, _)| *pred).collect();
        if let Some(joined) = join_preps(blocks, id, &ids, is_prep) {
            found = vec![(joined, blocks[joined].stmts.len() - 1)];
        }
    }
    let [(prep_id, at)] = found[..] else {
        return false;
    };
    let Some((_, value)) = prep(&blocks[prep_id].stmts[at], depth) else {
        return false;
    };
    let Expr::GenIter(args) = &**value else {
        return false;
    };
    let args = args.clone().unwrap_or_default();
    if !before.is_empty() {
        let written: HashSet<_> = before
            .iter()
            .filter_map(|stmt| match stmt {
                Stmt::Set(target, _) => target.reg(),
                _ => None,
            })
            .collect();
        if args.items.iter().any(|item| reads(item, &written)) {
            return false;
        }
    }
    blocks[body].stmts.drain(..vars.len());
    if !before.is_empty() {
        moves_to_latches(blocks, id, prep_id, &before);
    }
    let header = loops.len();
    let mut items: Vec<_> = args.items.into_iter().skip(1).collect();
    items.extend(args.tail.map(|tail| Rc::new(Expr::Tail(tail))));
    loops.push(items);
    let head = &mut blocks[id];
    head.stmts.clear();
    head.kind = Kind::ForIn;
    head.cond = None;
    head.vars = vars
        .into_iter()
        .map(|reg| Rc::new(Expr::Reg(reg)))
        .collect();
    head.header = header;
    let stmts = &mut blocks[prep_id].stmts;
    stmts.insert(at + 1, Stmt::ForPrep(header));
    stmts.extend(before);
    true
}

fn reads(expr: &Expr, registers: &HashSet<i64>) -> bool {
    match expr {
        Expr::Reg(reg) => registers.contains(reg),
        Expr::Index(a, b) | Expr::Bin(_, a, b) => reads(a, registers) || reads(b, registers),
        Expr::Un(_, a) => reads(a, registers),
        _ => false,
    }
}

/// Evaluates a header after the last statement that prepares its loop.
fn place_prep(block: &mut Block, header: Id, is_prep: impl Fn(&Stmt) -> bool) {
    let at = block
        .stmts
        .iter()
        .rposition(is_prep)
        .map_or(block.stmts.len(), |at| at + 1);
    block.stmts.insert(at, Stmt::ForPrep(header));
}

/// Several predecessors of a header end with the same prep (it was reached in
/// two states that merged later): moves it to one block they all go to. None
/// if the preps differ or are not the last statements before a plain jump.
fn join_preps(
    blocks: &mut Blocks,
    id: Id,
    preds: &[Id],
    is_prep: impl Fn(&Stmt) -> bool,
) -> Option<Id> {
    let mut cuts = Vec::new();
    let mut texts = HashSet::new();
    for &pred in preds {
        let block = &blocks[pred];
        if block.kind != Kind::Goto || block.succ != [id] {
            return None;
        }
        let cut = block
            .stmts
            .iter()
            .rposition(|stmt| !is_prep(stmt))
            .map_or(0, |at| at + 1);
        if cut == block.stmts.len() || block.stmts[..cut].iter().any(&is_prep) {
            return None;
        }
        let mut text = Text(String::new());
        for stmt in &block.stmts[cut..] {
            text.stmt(stmt);
            text.0.push('\n');
        }
        texts.insert(text.0);
        cuts.push(cut);
    }
    if texts.len() != 1 {
        return None;
    }
    let first = &blocks[preds[0]];
    let mut block = Block::new(Rc::clone(&first.origin));
    block.stmts = first.stmts[cuts[0]..].to_vec();
    block.succ = vec![id];
    let new = blocks.add(block);
    for (&pred, cut) in preds.iter().zip(cuts) {
        blocks[pred].stmts.truncate(cut);
        blocks[pred].succ = vec![new];
    }
    blocks.recompute_preds();
    Some(new)
}
