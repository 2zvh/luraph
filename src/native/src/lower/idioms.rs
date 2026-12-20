//! Rewrites structured code the way people write it: `a and b or c`, values
//! used in place, `while` conditions, unused loop variables.

use super::faint::is_random;
use super::ir::*;
use super::render::{Renderer, same_path};
use super::simplify::*;
use super::structure::negate;
use super::variables::{nested, nested_mut};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

/// `x = value`: name and value.
fn single(stmt: &Stmt) -> Option<(&Name, &E)> {
    let assign = stmt.as_assign().filter(|assign| !assign.local)?;
    let (target, value) = assign.single()?;
    Some((target.local()?, value))
}

/// The only statement of a block, if it is `x = value`.
fn only(stmts: &[Stmt]) -> Option<(&Name, &E)> {
    match stmts {
        [stmt] => single(stmt),
        _ => None,
    }
}

fn reads(expr: &E, name: &Name) -> bool {
    any(expr, &mut |node| {
        node.expr().and_then(|expr| expr.local()) == Some(name)
    })
}

fn set(name: &Name, op: Op, a: &E, b: &E) -> Stmt {
    let value = bin(op, Rc::clone(a), Rc::clone(b));
    Stmt::assign(Rc::new(Expr::Local(Rc::clone(name))), value)
}

/// What a condition tests, and whether it is negated.
fn test(cond: &E) -> (&E, bool) {
    match &**cond {
        Expr::Un(UnOp::Not, inner) => (inner, true),
        _ => (cond, false),
    }
}

// ---- and, or

/// Gives only true and false.
fn is_bool(expr: &E) -> bool {
    match &**expr {
        Expr::Const(Val::Bool(_)) | Expr::Un(UnOp::Not, _) => true,
        Expr::Bin(op, a, b) => match op {
            Op::Eq | Op::Ne | Op::Lt | Op::Le | Op::Gt | Op::Ge => true,
            Op::And | Op::Or => is_bool(a) && is_bool(b),
            _ => false,
        },
        _ => false,
    }
}

/// `if cond then value else other`, when true or false is one of them and
/// the condition gives nothing else.
fn bool_value(cond: &E, value: &E, other: &E) -> Option<E> {
    if !is_bool(cond) {
        return None;
    }
    let is = |expr: &E| match **expr {
        Expr::Const(Val::Bool(value)) => Some(value),
        _ => None,
    };
    Some(match (is(value), is(other)) {
        (Some(true), Some(false)) => Rc::clone(cond),
        (Some(false), Some(true)) => negate(cond),
        (Some(true), None) => bin(Op::Or, Rc::clone(cond), Rc::clone(other)),
        (Some(false), None) => bin(Op::And, negate(cond), Rc::clone(other)),
        (None, Some(false)) => bin(Op::And, Rc::clone(cond), Rc::clone(value)),
        (None, Some(true)) => bin(Op::Or, negate(cond), Rc::clone(value)),
        _ => return None,
    })
}

/// An `if` that only picks the value of one variable.
fn as_value(cond: &E, then: &[Stmt], other: &[Stmt]) -> Option<Stmt> {
    let (name, value) = only(then)?;
    let (base, negated) = test(cond);
    let (taken, skipped) = if negated {
        (Op::Or, Op::And)
    } else {
        (Op::And, Op::Or)
    };
    if other.is_empty() {
        if base.local() == Some(name) {
            return Some(set(name, taken, base, value));
        }
        let this = Rc::new(Expr::Local(Rc::clone(name)));
        return same_path(base, value).then(|| set(name, skipped, base, &this));
    }
    let (_, other) = only(other).filter(|(target, _)| *target == name)?;
    if same_path(base, other) {
        // if c then x = v else x = c end
        Some(set(name, taken, base, value))
    } else if same_path(base, value) {
        // if c then x = c else x = v end
        Some(set(name, skipped, base, other))
    } else {
        let value = bool_value(cond, value, other)?;
        Some(Stmt::assign(Rc::new(Expr::Local(Rc::clone(name))), value))
    }
}

/// `x = value` and the statement after it as one assignment. Functions read
/// the `captured` ones: no call may come before the assignment then.
fn joined(before: &Stmt, stmt: &Stmt, captured: &HashSet<Name>) -> Option<Stmt> {
    let (name, first) = single(before)?;
    let hidden = |expr: &E| !reads(expr, name) && !(captured.contains(name) && calls(expr));
    if let Stmt::If(cond, then, other) = stmt
        && other.is_empty()
    {
        // x = c; if c then x = v end
        let (target, value) = only(then)?;
        let (base, negated) = test(cond);
        if target != name || !hidden(cond) || !hidden(value) {
            return None;
        }
        if same_path(base, first) {
            let op = if negated { Op::Or } else { Op::And };
            return Some(set(name, op, first, value));
        }
        // x = false; if c then x = true end
        let value = bool_value(cond, value, first).filter(|_| is_bool(first))?;
        return Some(Stmt::assign(Rc::new(Expr::Local(Rc::clone(name))), value));
    }
    // x = a; x = x and b
    let (target, value) = single(stmt)?;
    match &**value {
        Expr::Bin(op @ (Op::And | Op::Or), a, b)
            if target == name && a.local() == Some(name) && hidden(b) =>
        {
            Some(set(name, *op, first, b))
        }
        _ => None,
    }
}

/// Where code that ends with `LPH_CRASH()` starts that, and the function it
/// calls: Luraph scrambles its interpreter with one that gets keys, and then
/// stays in an empty loop.
fn crash(stmts: &[Stmt]) -> Option<(usize, &E)> {
    let mut last = stmts
        .iter()
        .enumerate()
        .rev()
        .filter(|(_, stmt)| !stmt.is_blank());
    let (Some((_, Stmt::Loop(LoopKind::Forever, body))), Some((at, Stmt::Call(call)))) =
        (last.next(), last.next())
    else {
        return None;
    };
    let Expr::Call(function, args) = &**call else {
        return None;
    };
    let is_key = |arg: &&E| arg.number().is_some_and(is_random);
    let is_crash = body.iter().all(Stmt::is_blank)
        && matches!(**function, Expr::Local(_) | Expr::Func(_))
        && args.tail.is_none()
        && args.items.iter().all(|arg| arg.constant().is_some())
        && args.items.iter().filter(is_key).count() >= 3;
    is_crash.then_some((at, function))
}

/// Writes these as that, without the function if nothing else calls it.
pub fn crashes(body: &mut Vec<Stmt>, loops: &Loops) {
    fn replace(stmts: &mut Vec<Stmt>, called: &mut Vec<Name>) {
        for stmt in &mut *stmts {
            for inner in nested_mut(stmt) {
                replace(inner, called);
            }
        }
        if let Some((at, function)) = crash(stmts) {
            called.extend(function.local().cloned());
            stmts.truncate(at);
            stmts.push(Stmt::Crash);
        }
    }
    fn drop(stmts: &mut Vec<Stmt>, unused: &dyn Fn(&Name) -> bool) {
        stmts.retain(|stmt| {
            let function = single(stmt).filter(|(_, value)| matches!(***value, Expr::Func(_)));
            function.is_none_or(|(name, _)| !unused(name))
        });
        for stmt in stmts {
            for inner in nested_mut(stmt) {
                drop(inner, unused);
            }
        }
    }
    let mut called = Vec::new();
    replace(body, &mut called);
    if called.is_empty() {
        return;
    }
    let mut used = HashSet::new();
    mentioned(body, loops, &mut used);
    drop(body, &|name| called.contains(name) && !used.contains(name));
}

/// Variables that code reads, or that functions in it mention.
fn mentioned(stmts: &[Stmt], loops: &Loops, found: &mut HashSet<Name>) {
    words(stmts, loops, found);
    for stmt in stmts {
        locals(&stmt_parts(stmt, loops), &mut |name| {
            found.insert(Rc::clone(name));
        });
        for inner in nested(stmt) {
            mentioned(inner, loops, found);
        }
    }
}

pub fn and_or(body: Vec<Stmt>, loops: &Loops) -> Vec<Stmt> {
    let mut captured = HashSet::new();
    words(&body, loops, &mut captured);
    join_values(body, &captured)
}

fn join_values(stmts: Vec<Stmt>, captured: &HashSet<Name>) -> Vec<Stmt> {
    let mut out: Vec<Stmt> = Vec::with_capacity(stmts.len());
    for mut stmt in stmts {
        for inner in nested_mut(&mut stmt) {
            *inner = join_values(std::mem::take(inner), captured);
        }
        if let Stmt::If(cond, then, other) = &stmt
            && let Some(value) = as_value(cond, then, other)
        {
            stmt = value;
        }
        if let Some(before) = out.last_mut()
            && let Some(both) = joined(before, &stmt, captured)
        {
            *before = both;
            continue;
        }
        out.push(stmt);
    }
    out
}

// ---- tables of the arguments

/// `table.move` written as a global or as a field of the global table.
fn is_library(expr: &E, path: &str) -> bool {
    let Some((library, field)) = path.split_once('.') else {
        return expr.is_global(path);
    };
    match &**expr {
        Expr::Global(name) => **name == *path,
        Expr::Index(object, key) => {
            object.is_global(library)
                && matches!(&**key, Expr::Const(Val::Bytes(bytes)) if **bytes == *field.as_bytes())
        }
        _ => false,
    }
}

fn is_one(expr: &E) -> bool {
    matches!(&**expr, Expr::Const(Val::Int(1)))
        || matches!(&**expr, Expr::Const(Val::Float(value)) if *value == 1.0)
}

/// The arguments, from the given one on, that `p = table.pack(...)` keeps.
fn packed(stmt: &Stmt) -> Option<(&Name, i64)> {
    let (name, value) = single(stmt)?;
    let Expr::Call(function, args) = &**value else {
        return None;
    };
    match (&args.items[..], &args.tail) {
        ([], Some(Tail::Vararg(start))) if is_library(function, "table.pack") => {
            Some((name, *start))
        }
        _ => None,
    }
}

/// `table.move(p, 1, p.n, 1, t)`: the pack and the table it fills.
fn moved(stmt: &Stmt) -> Option<(&Name, &Name)> {
    let Stmt::Call(call) = stmt else {
        return None;
    };
    let Expr::Call(function, args) = &**call else {
        return None;
    };
    let ([pack, first, count, to, table], None) = (&args.items[..], &args.tail) else {
        return None;
    };
    let pack = pack.local()?;
    let counted = matches!(&**count, Expr::Index(object, key)
        if object.local() == Some(pack)
            && matches!(&**key, Expr::Const(Val::Bytes(bytes)) if &**bytes == b"n"));
    (is_library(function, "table.move") && is_one(first) && is_one(to) && counted).then_some(())?;
    Some((pack, table.local()?))
}

/// `t = {}; p = table.pack(...); table.move(p, 1, p.n, 1, t)` is `t = {...}`
/// when nothing else reads `p`.
pub fn vararg_tables(body: &mut Vec<Stmt>, loops: &Loops) {
    let mut counts = Counts::default();
    counts.add(body, loops);
    let mut captured = HashSet::new();
    words(body, loops, &mut captured);
    let unused = |name: &Name| {
        counts.reads.get(name) == Some(&2)
            && counts.writes.get(name) == Some(&1)
            && !captured.contains(name)
    };
    fill_tables(body, &unused);
}

fn fill_tables(stmts: &mut Vec<Stmt>, unused: &dyn Fn(&Name) -> bool) {
    for stmt in &mut *stmts {
        for inner in nested_mut(stmt) {
            fill_tables(inner, unused);
        }
    }
    let kept: Vec<usize> = (0..stmts.len())
        .filter(|&at| !stmts[at].is_blank())
        .collect();
    for window in kept.windows(3).rev() {
        let [new, pack, fill] = [window[0], window[1], window[2]];
        let Some((table, value)) = single(&stmts[new]) else {
            continue;
        };
        if !matches!(&**value, Expr::Table(items, None) if items.is_empty()) {
            continue;
        }
        let (Some((pack_name, start)), Some((from, into))) =
            (packed(&stmts[pack]), moved(&stmts[fill]))
        else {
            continue;
        };
        if from != pack_name || into != table || !unused(pack_name) {
            continue;
        }
        let filled = Rc::new(Expr::Table(Vec::new(), Some(Tail::Vararg(start))));
        stmts[new] = Stmt::assign(local(table), filled);
        stmts[pack] = Stmt::Comment(String::new());
        stmts[fill] = Stmt::Comment(String::new());
    }
}

// ---- values used once

/// How many statements there are, nested ones too.
pub fn size(stmts: &[Stmt]) -> usize {
    stmts
        .iter()
        .map(|stmt| {
            1 + nested(stmt)
                .into_iter()
                .map(|inner| size(inner))
                .sum::<usize>()
        })
        .sum()
}

/// Names that nested functions mention.
pub fn words(stmts: &[Stmt], loops: &Loops, found: &mut HashSet<Name>) {
    for stmt in stmts {
        for part in stmt_parts(stmt, loops) {
            part.walk(&mut |node| {
                if let Some(Expr::Func(function)) = node.expr().map(|expr| &**expr) {
                    found.extend(function.words().iter().cloned());
                }
            });
        }
        for inner in nested(stmt) {
            words(inner, loops, found);
        }
    }
}

fn locals(parts: &[Part<'_>], visit: &mut dyn FnMut(&Name)) {
    for part in parts {
        part.walk(&mut |node| {
            if let Some(name) = node.expr().and_then(|expr| expr.local()) {
                visit(name);
            }
        });
    }
}

/// Where a statement is. Statements are numbered in the order of the text.
struct Place {
    /// The last statement inside it.
    last: usize,
    block: usize,
    parent: Option<usize>,
    is_loop: bool,
}

struct Folder<'a> {
    loops: &'a mut Loops,
    words: HashSet<Name>,
    places: Vec<Place>,
    blocks: usize,
    /// Statements that read a name, once per read.
    reads: HashMap<Name, Vec<usize>>,
    /// Assignments to a name.
    writes: HashMap<Name, Vec<usize>>,
    /// Loop variables.
    bound: HashSet<Name>,
    /// Statements visited so far.
    count: usize,
}

type Numbered = (usize, Stmt);

impl Folder<'_> {
    fn survey(&mut self, stmts: &[Stmt], parent: Option<usize>) {
        let block = self.blocks;
        self.blocks += 1;
        for stmt in stmts {
            let at = self.places.len();
            self.places.push(Place {
                last: at,
                block,
                parent,
                is_loop: matches!(stmt, Stmt::Loop(..)),
            });
            let found = &mut self.reads;
            locals(&stmt_parts(stmt, self.loops), &mut |name| {
                found.entry(Rc::clone(name)).or_default().push(at);
            });
            let targets = match stmt {
                Stmt::Assign(assign) => &assign.targets[..],
                Stmt::Loop(LoopKind::For(variable, _), _) => std::slice::from_ref(variable),
                Stmt::Loop(LoopKind::ForIn(variables, _), _) => variables,
                _ => &[],
            };
            for name in targets.iter().filter_map(|target| target.local()) {
                if self.places[at].is_loop {
                    self.bound.insert(Rc::clone(name));
                } else {
                    self.writes.entry(Rc::clone(name)).or_default().push(at);
                }
            }
            for inner in nested(stmt) {
                self.survey(inner, Some(at));
            }
            self.places[at].last = self.places.len() - 1;
        }
    }

    fn sites(&self, name: &Name) -> &[usize] {
        self.reads.get(name).map_or(&[], Vec::as_slice)
    }

    /// Does only `user` read the value that `at` gives a name? Other reads
    /// must come before `at`, and in a loop every iteration must write the
    /// name before them. `again`: the value reads the name itself.
    fn dead_after(&self, name: &Name, at: usize, user: usize, again: bool) -> bool {
        let writes = self.writes.get(name).map_or(&[][..], Vec::as_slice);
        // Reads after another assignment that always runs before them do not
        // see this value, nor reads in another branch: copies of the same
        // code use the same names.
        let covered = move |site: usize| {
            self.exclusive(at, site)
                || writes
                    .iter()
                    .any(|&write| write > at && self.covers(write, site))
        };
        let others = || {
            let sites = self.sites(name).iter().copied();
            sites.filter(move |&site| site != user && !covered(site))
        };
        if others().any(|site| site > at) {
            return false;
        }
        let mut chain = vec![self.places[at].block];
        let mut around = self.places[at].parent;
        while let Some(id) = around
            && !self.places[id].is_loop
        {
            chain.push(self.places[id].block);
            around = self.places[id].parent;
        }
        let Some(head) = around else {
            return true;
        };
        let inside = head..=self.places[head].last;
        let mut outer = self.places[head].parent;
        while let Some(id) = outer
            && !self.places[id].is_loop
        {
            outer = self.places[id].parent;
        }
        if others().any(|site| !inside.contains(&site) && (outer.is_some() || site > head)) {
            return false;
        }
        let first = others().filter(|site| inside.contains(site)).min();
        writes.iter().any(|&write| {
            chain.contains(&self.places[write].block)
                && first.is_none_or(|first| first > write)
                && (write < at || write == at && !again)
        })
    }

    /// Does every way to `site` go through `write` first? It does if `write`
    /// comes before it in its block or in a block around it.
    fn covers(&self, write: usize, site: usize) -> bool {
        let block = self.places[write].block;
        let mut around = Some(site);
        while let Some(id) = around {
            if self.places[id].block == block {
                return write < id;
            }
            around = self.places[id].parent;
        }
        false
    }

    /// Are these in different branches of an `if` that no loop repeats?
    fn exclusive(&self, a: usize, b: usize) -> bool {
        // The statements around each, with the block that holds the way in.
        let around = |at: usize| {
            let mut path = Vec::new();
            let mut inner = at;
            while let Some(outer) = self.places[inner].parent {
                path.push((outer, self.places[inner].block));
                inner = outer;
            }
            path
        };
        let others: HashMap<usize, usize> = around(b).into_iter().collect();
        for (outer, block) in around(a) {
            if let Some(&other) = others.get(&outer) {
                let mut repeated = false;
                let mut up = Some(outer);
                while let Some(id) = up {
                    repeated |= self.places[id].is_loop;
                    up = self.places[id].parent;
                }
                return other != block && !repeated;
            }
        }
        false
    }

    fn move_reads(&mut self, parts: &[Part<'_>], from: usize, to: usize) {
        locals(parts, &mut |name| {
            for site in self.reads.get_mut(name).into_iter().flatten() {
                if *site == from {
                    *site = to;
                }
            }
        });
    }

    fn forget(sites: &mut HashMap<Name, Vec<usize>>, name: &Name, at: usize) {
        if let Some(sites) = sites.get_mut(name) {
            sites.retain(|&site| site != at);
        }
    }

    /// `x = value; <statement that reads x once>`: the statement with the
    /// value. The value moves past no call, and one with calls never moves
    /// to where it may not run.
    fn fold(&mut self, before: &Numbered, stmt: &mut Numbered) -> bool {
        let (from, at) = (before.0, stmt.0);
        let Some((name, value)) = single(&before.1) else {
            return false;
        };
        if self.words.contains(name) || matches!(**value, Expr::Func(_) | Expr::Closure(_)) {
            return false;
        }
        let Some(hit) = use_of(&stmt.1, name, value) else {
            return false;
        };
        let own = stmt_parts(&stmt.1, self.loops);
        if calls(value) && own.iter().any(|part| is_conditional(*part, hit)) {
            return false;
        }
        let mut count = 0;
        locals(&own, &mut |read| count += usize::from(read == name));
        let again = reads(value, name);
        let once = !again
            && self.sites(name).len() == count
            && !self.bound.contains(name)
            && self
                .writes
                .get(name)
                .is_some_and(|writes| writes.len() == 1);
        if !once && !self.dead_after(name, from, at, again) {
            return false;
        }
        let mut replace = |expr: &E| (expr.local() == Some(name)).then(|| Rc::clone(value));
        match &mut stmt.1 {
            Stmt::If(cond, ..) => *cond = map_expr(cond, &mut replace),
            Stmt::Return(Some(values)) => *values = map_multi(values, &mut replace),
            stmt => map_stmt(stmt, self.loops, &mut replace),
        }
        Self::forget(&mut self.reads, name, at);
        Self::forget(&mut self.writes, name, from);
        self.move_reads(&[Part::Expr(value)], from, at);
        true
    }

    /// `a, x = f(); y = x`: `a, y = f()`, if only the copy reads x.
    fn coalesce(&mut self, before: &mut Numbered, stmt: &Numbered) -> bool {
        let (from, at) = (before.0, stmt.0);
        let Some((to, value)) = single(&stmt.1) else {
            return false;
        };
        let (Stmt::Assign(assign), Some(copied)) = (&mut before.1, value.local()) else {
            return false;
        };
        let names: Option<Vec<_>> = assign.targets.iter().map(|target| target.local()).collect();
        let Some(names) = names.filter(|names| names.len() >= 2) else {
            return false;
        };
        let mut found = (0..names.len()).filter(|&i| names[i] == copied);
        let (Some(index), None) = (found.next(), found.next()) else {
            return false;
        };
        let items = &assign.values.items;
        if copied == to
            || assign.local
            || names.contains(&to)
            || self.words.contains(copied)
            || items
                .iter()
                .any(|item| reads(item, copied) || reads(item, to))
            || !self.dead_after(copied, from, at, false)
        {
            return false;
        }
        Self::forget(&mut self.reads, copied, at);
        Self::forget(&mut self.writes, copied, from);
        for site in self.writes.get_mut(to).into_iter().flatten() {
            if *site == at {
                *site = from;
            }
        }
        assign.targets[index] = Rc::new(Expr::Local(Rc::clone(to)));
        true
    }

    /// `x = {...}; x.k = value`: `x = {..., k = value}`. A number only as the
    /// next array slot: explicit numbers and positional items do not mix.
    fn fold_store(&mut self, before: &mut Numbered, stmt: &Numbered) -> bool {
        let Some(assign) = stmt.1.as_assign() else {
            return false;
        };
        let Some((target, value)) = assign.single() else {
            return false;
        };
        let Expr::Index(object, key) = &**target else {
            return false;
        };
        let (Some(name), Some(slot)) = (object.local(), key.constant()) else {
            return false;
        };
        let Some((table, constructor)) = single(&before.1) else {
            return false;
        };
        let Expr::Table(items, None) = &**constructor else {
            return false;
        };
        // A function that sees the table may run inside the value.
        if table != name || reads(value, name) || self.words.contains(name) && calls(value) {
            return false;
        }
        let same = |known: &E| known.constant().is_some_and(|known| known.same(slot));
        let key = match slot {
            Val::Bytes(_)
                if !items
                    .iter()
                    .any(|(known, _)| known.as_ref().is_some_and(same)) =>
            {
                Some(Rc::clone(key))
            }
            Val::Int(_) | Val::Float(_)
                if slot.is(array_len(items) + 1)
                    && items
                        .iter()
                        .all(|(key, _)| key.as_ref().is_none_or(|key| key.bytes().is_some())) =>
            {
                None
            }
            _ => return false,
        };
        let mut items = items.clone();
        items.push((key, Rc::clone(value)));
        let constructor = Rc::new(Expr::Table(items, None));
        before.1 = Stmt::assign(Rc::clone(object), constructor);
        Self::forget(&mut self.reads, name, stmt.0);
        self.move_reads(&[Part::Expr(value)], stmt.0, before.0);
        true
    }

    fn run(&mut self, stmts: Vec<Stmt>) -> Vec<Stmt> {
        let mut out: Vec<Numbered> = Vec::with_capacity(stmts.len());
        for stmt in stmts {
            let mut stmt = (self.count, stmt);
            self.count += 1;
            for inner in nested_mut(&mut stmt.1) {
                *inner = self.run(std::mem::take(inner));
            }
            if let Some(before) = out.last_mut()
                && self.coalesce(before, &stmt)
            {
                continue;
            }
            // Marks of dropped statements may stand between the values.
            while !matches!(stmt.1, Stmt::Comment(_)) {
                let mut blanks = Vec::new();
                while let Some(blank) = out.pop_if(|(_, stmt)| stmt.is_blank()) {
                    blanks.push(blank);
                }
                if out
                    .last()
                    .is_some_and(|before| self.fold(before, &mut stmt))
                {
                    out.pop();
                } else {
                    out.extend(blanks.into_iter().rev());
                    break;
                }
            }
            if let Some(before) = out.last_mut()
                && self.fold_store(before, &stmt)
            {
                continue;
            }
            out.push(stmt);
        }
        out.into_iter().map(|(_, stmt)| stmt).collect()
    }
}

/// What a statement evaluates, in Luau's order: operands first. An object
/// that is also the first argument (`f(x):M()`) runs once. None for
/// statements that nothing is folded into.
fn evaluated(stmt: &Stmt) -> Option<Vec<&E>> {
    struct Order<'a> {
        seen: HashSet<*const Expr>,
        out: Vec<&'a E>,
    }
    impl<'a> Order<'a> {
        fn multi(&mut self, values: &'a Multi) {
            self.list(&values.items, values.tail.as_ref());
        }

        fn list(&mut self, items: &'a [E], tail: Option<&'a Tail>) {
            for item in items {
                self.expr(item);
            }
            self.tail(tail);
        }

        fn tail(&mut self, tail: Option<&'a Tail>) {
            if let Some(Tail::Call(call)) = tail {
                self.expr(call);
            }
        }

        fn expr(&mut self, expr: &'a E) {
            if has_parts(expr) && !self.seen.insert(Rc::as_ptr(expr)) {
                return;
            }
            match &**expr {
                Expr::Index(a, b) | Expr::Bin(_, a, b) => {
                    self.expr(a);
                    self.expr(b);
                }
                Expr::Un(_, a) => self.expr(a),
                Expr::Call(function, args) => {
                    self.expr(function);
                    if is_method(function, args) {
                        self.list(&args.items[1..], args.tail.as_ref());
                    } else {
                        self.multi(args);
                    }
                }
                Expr::Pack(values) => self.multi(values),
                Expr::Table(items, tail) => {
                    for (key, value) in items {
                        if let Some(key) = key {
                            self.expr(key);
                        }
                        self.expr(value);
                    }
                    self.tail(tail.as_ref());
                }
                Expr::Iterator(args) | Expr::Stepper(_, _, args) => self.list(args, None),
                Expr::Tail(tail) => self.tail(Some(tail)),
                _ => {}
            }
            self.out.push(expr);
        }
    }
    let mut order = Order {
        seen: HashSet::new(),
        out: Vec::new(),
    };
    match stmt {
        Stmt::If(cond, ..) => order.expr(cond),
        Stmt::Call(call) => order.expr(call),
        Stmt::Assign(assign) => {
            for target in &assign.targets {
                if let Expr::Index(object, key) = &**target {
                    order.expr(object);
                    order.expr(key);
                }
            }
            order.multi(&assign.values);
        }
        Stmt::Return(Some(values)) => order.multi(values),
        _ => return None,
    }
    Some(order.out)
}

fn has_parts(expr: &Expr) -> bool {
    match expr {
        Expr::Index(..) | Expr::Bin(..) | Expr::Un(..) | Expr::Call(..) => true,
        Expr::Table(items, tail) => !items.is_empty() || tail.is_some(),
        Expr::Pack(values) => !values.is_empty(),
        Expr::Iterator(args) | Expr::Stepper(_, _, args) => !args.is_empty(),
        Expr::Tail(tail) => matches!(tail, Tail::Call(_)),
        _ => false,
    }
}

fn is_method(function: &E, args: &Multi) -> bool {
    let (Expr::Index(object, _), Some(first)) = (&**function, args.items.first()) else {
        return false;
    };
    if std::mem::discriminant(&**object) != std::mem::discriminant(&**first) || !has_parts(object) {
        return false;
    }
    if Rc::ptr_eq(object, first) || same_path(object, first) {
        return true;
    }
    let (names, loops) = (HashMap::new(), Vec::new());
    let mut renderer = Renderer::new(&names, &loops);
    renderer.expr(object, 0) == renderer.expr(first, 0)
}

/// The only use of a name in a statement, if its value can move there.
fn use_of<'a>(stmt: &'a Stmt, name: &Name, value: &E) -> Option<&'a E> {
    let order = evaluated(stmt)?;
    let is_name = |expr: &E| expr.local() == Some(name);
    let first = order.iter().position(|expr| is_name(expr))?;
    let hit = order[first];
    // `x:M()` reads x once.
    let selves = order.iter().filter(|expr| match &****expr {
        Expr::Call(function, args) => {
            matches!(&**function, Expr::Index(object, _) if is_name(object))
                && args.items.first().is_some_and(is_name)
        }
        _ => false,
    });
    if order.iter().filter(|expr| is_name(expr)).count() != selves.count() + 1 {
        return None;
    }
    if expands(value) {
        // As the last value of a list it would give all its results.
        let ends = |items: &[E], tail: Option<&Tail>| {
            tail.is_none() && items.last().is_some_and(|last| Rc::ptr_eq(last, hit))
        };
        let grows = order.iter().any(|expr| match &***expr {
            Expr::Call(_, args) => ends(&args.items, args.tail.as_ref()),
            Expr::Table(items, None) => {
                matches!(items.last(), Some((None, last)) if Rc::ptr_eq(last, hit))
            }
            _ => false,
        });
        if grows
            || matches!(stmt, Stmt::Return(Some(values)) if ends(&values.items, values.tail.as_ref()))
        {
            return None;
        }
    }
    let acts = |expr: &&E| matches!(***expr, Expr::Call(..) | Expr::Closure(_) | Expr::Func(_));
    (!order[..first].iter().any(acts)).then_some(hit)
}

/// Is this node on the right of `and`/`or`, or a branch of an `if` value?
fn is_conditional<'a>(part: Part<'a>, hit: &E) -> bool {
    let holds = |expr: &'a E| {
        any(expr, &mut |node| {
            node.expr().is_some_and(|expr| Rc::ptr_eq(expr, hit))
        })
    };
    part.any(&mut |node| match node.expr().map(|expr| &**expr) {
        Some(Expr::Bin(Op::And | Op::Or, _, b)) => holds(b),
        _ => false,
    })
}

/// Puts values that are read once where they are read.
pub fn fold_single_use(body: Vec<Stmt>, loops: &mut Loops) -> Vec<Stmt> {
    let mut found = HashSet::new();
    words(&body, loops, &mut found);
    let mut folder = Folder {
        loops,
        words: found,
        places: Vec::new(),
        blocks: 0,
        reads: HashMap::new(),
        writes: HashMap::new(),
        bound: HashSet::new(),
        count: 0,
    };
    folder.survey(&body, None);
    folder.run(body)
}

// ---- several values at once

/// `a, b, c = x, y, z` has all its values before it stores the first one:
/// `v = y; w = z; a = x; b = v; c = w`.
pub fn assign_together(body: &mut Vec<Stmt>, loops: &Loops) {
    let mut words_found = HashSet::new();
    words(body, loops, &mut words_found);
    let mut counts = Counts::default();
    counts.add(body, loops);
    let once = |name: &Name| {
        !words_found.contains(name)
            && counts.reads.get(name) == Some(&1)
            && counts.writes.get(name) == Some(&1)
    };
    together(body, &once);
}

/// How often the code reads and assigns each variable.
#[derive(Default)]
struct Counts {
    reads: HashMap<Name, usize>,
    writes: HashMap<Name, usize>,
}

impl Counts {
    fn add(&mut self, stmts: &[Stmt], loops: &Loops) {
        for stmt in stmts {
            locals(&stmt_parts(stmt, loops), &mut |name| {
                *self.reads.entry(Rc::clone(name)).or_default() += 1;
            });
            let targets = match stmt {
                Stmt::Assign(assign) => &assign.targets[..],
                Stmt::Loop(LoopKind::For(variable, _), _) => std::slice::from_ref(variable),
                Stmt::Loop(LoopKind::ForIn(variables, _), _) => variables,
                _ => &[],
            };
            for name in targets.iter().filter_map(|target| target.local()) {
                *self.writes.entry(Rc::clone(name)).or_default() += 1;
            }
            for inner in nested(stmt) {
                self.add(inner, loops);
            }
        }
    }
}

fn together(stmts: &mut Vec<Stmt>, once: &dyn Fn(&Name) -> bool) {
    for stmt in &mut *stmts {
        for inner in nested_mut(stmt) {
            together(inner, once);
        }
    }
    let mut at = 0;
    while at < stmts.len() {
        if let Some((count, stmt)) = multiple(&stmts[at..], once) {
            stmts.splice(at..at + count, [stmt]);
        }
        at += 1;
    }
}

/// The assignment of several values that starts here, and how many
/// statements it takes the place of.
fn multiple(stmts: &[Stmt], once: &dyn Fn(&Name) -> bool) -> Option<(usize, Stmt)> {
    let plain = |stmt: &&Stmt| {
        let pair = stmt
            .as_assign()
            .filter(|assign| !assign.local)
            .and_then(Assign::single);
        pair.is_some_and(|(_, value)| !calls(value) && !matches!(**value, Expr::Func(_)))
    };
    let pairs: Vec<(&E, &E)> = stmts
        .iter()
        .take_while(plain)
        .filter_map(|stmt| stmt.as_assign()?.single())
        .collect();
    let held: Vec<(&Name, &E)> = pairs
        .iter()
        .map_while(|(target, value)| Some((target.local().filter(|name| once(name))?, *value)))
        .collect();
    // The longest run of held values that the stores after it take.
    (1..=held.len())
        .rev()
        .find_map(|count| stored(&held[..count], &pairs[count..]))
}

/// `held` values, then the stores that take each of them in turn.
fn stored(held: &[(&Name, &E)], stores: &[(&E, &E)]) -> Option<(usize, Stmt)> {
    let mut targets: Vec<E> = Vec::new();
    let mut values: Vec<E> = Vec::new();
    let mut waiting = held.iter().peekable();
    for (target, value) in stores {
        let Some((name, held)) = waiting.peek() else {
            break;
        };
        // The stores before this one happen after it from now on.
        let depends = |expr: &E| {
            any(expr, &mut |node| {
                node.expr().is_some_and(|expr| match &**expr {
                    Expr::Index(..) => targets
                        .iter()
                        .any(|target| matches!(**target, Expr::Index(..))),
                    _ => targets.iter().any(|target| same_path(target, expr)),
                })
            })
        };
        let place = match &***target {
            Expr::Index(object, key) => depends(object) || depends(key),
            _ => targets.iter().any(|other| same_path(other, target)),
        };
        if place {
            return None;
        }
        if value.local() == Some(name) {
            values.push(Rc::clone(held));
            waiting.next();
        } else if depends(value) {
            return None;
        } else {
            values.push(Rc::clone(value));
        }
        targets.push(Rc::clone(target));
    }
    if waiting.peek().is_some() || targets.len() < 2 {
        return None;
    }
    // One value may just be kept for later, unless two places swap theirs.
    let swaps = || {
        targets.len() == 2
            && same_path(&targets[0], &values[1])
            && same_path(&targets[1], &values[0])
    };
    if held.len() < 2 && !swaps() {
        return None;
    }
    let count = held.len() + targets.len();
    let values = Multi {
        items: values,
        tail: None,
    };
    Some((count, Stmt::Assign(Assign::new(targets, values))))
}

// ---- loops and branches

/// Drops loop variables that the body never reads: `for k, v` as `for k`,
/// and `_` for an unused first one.
pub fn loop_vars(stmts: &mut [Stmt], loops: &Loops) {
    for stmt in stmts {
        for inner in nested_mut(stmt) {
            loop_vars(inner, loops);
        }
        if let Stmt::Loop(LoopKind::ForIn(variables, _), body) = stmt
            && variables.len() > 1
        {
            let mut used = HashSet::new();
            mentioned(body, loops, &mut used);
            let unused = |variable: &E| variable.local().is_some_and(|name| !used.contains(name));
            while variables.len() > 1 && variables.last().is_some_and(unused) {
                variables.pop();
            }
            if variables.len() > 1 && unused(&variables[0]) {
                variables[0] = local("_");
            }
        }
    }
}

/// An expression that only matters as true or false.
fn truth(expr: &E) -> E {
    let is = |expr: &E, value: bool| matches!(**expr, Expr::Const(Val::Bool(b)) if b == value);
    match &**expr {
        Expr::Bin(op @ (Op::And | Op::Or), a, b) => {
            let (a, b) = (truth(a), truth(b));
            if is(&b, *op == Op::And) {
                return a;
            }
            bin(*op, a, b)
        }
        Expr::Un(UnOp::Not, inner) => match &**inner {
            Expr::Un(UnOp::Not, inner) => truth(inner),
            _ => Rc::clone(expr),
        },
        _ => Rc::clone(expr),
    }
}

pub fn conditions(stmts: &mut [Stmt]) {
    for stmt in stmts {
        if let Stmt::If(cond, ..) | Stmt::Loop(LoopKind::While(cond) | LoopKind::Repeat(cond), _) =
            stmt
        {
            *cond = truth(cond);
        }
        for inner in nested_mut(stmt) {
            conditions(inner);
        }
    }
}

/// Whether a condition only gives its value.
fn is_idle(cond: &E) -> bool {
    !any(cond, &mut |node| match node.expr().map(|expr| &**expr) {
        Some(Expr::Call(function, _)) => {
            !matches!(&**function, Expr::Global(name) if name.starts_with("bit32.") || &**name == "type")
        }
        _ => false,
    })
}

/// Empties branches that hold only the marks of dropped code.
pub fn drop_blank_branches(stmts: &mut [Stmt]) {
    fn blank(stmts: &[Stmt]) -> bool {
        stmts.iter().all(Stmt::is_blank)
    }
    for stmt in stmts {
        for inner in nested_mut(stmt) {
            drop_blank_branches(inner);
        }
        let Stmt::If(cond, then, other) = stmt else {
            continue;
        };
        for branch in [&mut *then, &mut *other] {
            if blank(branch) {
                continue;
            }
            while branch.pop_if(|stmt| stmt.is_blank()).is_some() {}
            let code = |stmt: &&Stmt| !matches!(stmt, Stmt::Comment(_));
            if branch.iter().filter(code).count() <= 2 {
                branch.retain(|stmt| !stmt.is_blank());
            }
        }
        if blank(other) {
            other.clear();
        }
        if !then.is_empty() && blank(then) && !other.is_empty() {
            *cond = negate(cond);
            *then = std::mem::take(other);
        }
        if !then.is_empty() && blank(then) && is_idle(cond) {
            *stmt = Stmt::Comment(String::new());
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn show(stmts: &[Stmt]) -> String {
        Renderer::new(&HashMap::new(), &Vec::new())
            .block(stmts, "")
            .join("\n")
    }

    fn set(name: &str, value: E) -> Stmt {
        Stmt::assign(local(name), value)
    }

    fn truth(value: bool) -> E {
        Rc::new(Expr::Const(Val::Bool(value)))
    }

    fn field(object: E, key: &str) -> E {
        let key = Rc::new(Expr::Const(Val::Bytes(key.as_bytes().into())));
        Rc::new(Expr::Index(object, key))
    }

    #[test]
    fn writes_flags_as_their_conditions() {
        let same = bin(Op::Eq, local("a"), local("b"));
        // x = false; if a == b then x = true end
        let stmts = vec![
            set("x", truth(false)),
            Stmt::If(same.clone(), vec![set("x", truth(true))], Vec::new()),
        ];
        assert_eq!(show(&and_or(stmts, &Vec::new())), "x = a == b");
        // if a == b then x = true else x = y end
        let stmts = vec![Stmt::If(
            same.clone(),
            vec![set("x", truth(true))],
            vec![set("x", local("y"))],
        )];
        assert_eq!(show(&and_or(stmts, &Vec::new())), "x = a == b or y");
        // Not for a value that may be nil: false and nil differ.
        let stmts = vec![
            set("x", truth(false)),
            Stmt::If(local("c"), vec![set("x", truth(true))], Vec::new()),
        ];
        assert_eq!(show(&and_or(stmts, &Vec::new())).lines().count(), 4);
    }

    #[test]
    fn assigns_values_held_for_later_together() {
        let math = |name| field(global("math"), name);
        // v = math.floor; w = math.ceil; A = math.random; B = v; C = w
        let mut stmts = vec![
            set("v", math("floor")),
            set("w", math("ceil")),
            Stmt::assign(global("A"), math("random")),
            Stmt::assign(global("B"), local("v")),
            Stmt::assign(global("C"), local("w")),
        ];
        assign_together(&mut stmts, &Vec::new());
        assert_eq!(show(&stmts), "A, B, C = math.random, math.floor, math.ceil");
        // A swap.
        let print = Stmt::Call(Rc::new(Expr::Call(
            global("print"),
            Multi {
                items: vec![local("a"), local("b")],
                tail: None,
            },
        )));
        let mut swap = vec![
            set("t", local("a")),
            set("a", local("b")),
            set("b", local("t")),
            print,
        ];
        assign_together(&mut swap, &Vec::new());
        assert_eq!(show(&swap), "a, b = b, a\nprint(a, b)");
        // One value kept for later is no assignment of several.
        let mut kept = vec![
            set("t", field(local("s"), "x")),
            Stmt::assign(field(local("s"), "x"), local("n")),
            set("y", local("t")),
        ];
        assign_together(&mut kept, &Vec::new());
        assert_eq!(show(&kept).lines().count(), 3);
    }

    #[test]
    fn folds_values_across_marks_of_dropped_code() {
        let call = |function: &str, args: Vec<E>| {
            let args = Multi {
                items: args,
                tail: None,
            };
            Rc::new(Expr::Call(global(function), args))
        };
        // f = F; a = x.y; <mark>; b = x.z; r = f(a, b)
        let stmts = vec![
            set("f", global("F")),
            set("a", field(local("x"), "y")),
            Stmt::Comment(String::new()),
            set("b", field(local("x"), "z")),
            set(
                "r",
                Rc::new(Expr::Call(
                    local("f"),
                    Multi {
                        items: vec![local("a"), local("b")],
                        tail: None,
                    },
                )),
            ),
            Stmt::Call(call("print", vec![local("r"), local("r2")])),
        ];
        let mut loops = Vec::new();
        let body = fold_single_use(stmts, &mut loops);
        assert_eq!(show(&body), "print(F(x.y, x.z), r2)");
    }
}
