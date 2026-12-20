//! Registers to named variables: which uses belong together, where each local
//! is declared, Luau's limit of 200 locals, and parameters.

use super::cfg;
use super::ir::*;
use super::simplify::*;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;

// ---- which reads belong to which writes

/// An occurrence of a register: block, statement (the count for the block's
/// end), register.
type Site = (Id, usize, i64);

/// Where a register's value may come from: a write, or a capture of a
/// register that has no value yet.
type Origin = (bool, Site);

#[derive(Clone, Copy)]
enum Event {
    Capture,
    Use,
    Def,
    Close,
}

#[derive(Default)]
struct Union {
    parents: HashMap<Origin, Origin>,
}

impl Union {
    fn find(&mut self, mut origin: Origin) -> Origin {
        loop {
            let parent = *self.parents.entry(origin).or_insert(origin);
            if parent == origin {
                return origin;
            }
            let above = self.parents[&parent];
            self.parents.insert(origin, above);
            origin = above;
        }
    }

    fn join(&mut self, a: Origin, b: Origin) {
        let (a, b) = (self.find(a), self.find(b));
        if a != b {
            self.parents.insert(b, a);
        }
    }
}

type Origins = Rc<BTreeSet<Origin>>;

/// What each register may hold, and what closures that captured it see.
#[derive(Clone, Default, PartialEq)]
struct State {
    values: BTreeMap<i64, Origins>,
    open: BTreeMap<i64, Origins>,
}

impl State {
    fn merge(&mut self, other: &Self) {
        for (into, from) in [
            (&mut self.values, &other.values),
            (&mut self.open, &other.open),
        ] {
            for (&reg, origins) in from {
                into.entry(reg)
                    .and_modify(|known| add_all(known, origins))
                    .or_insert_with(|| Rc::clone(origins));
            }
        }
    }

    fn apply(&mut self, event: Event, site: Site) {
        let reg = site.2;
        match event {
            Event::Use => {}
            Event::Def => {
                self.values
                    .insert(reg, Rc::new(BTreeSet::from([(true, site)])));
            }
            Event::Capture => {
                let value = self
                    .values
                    .entry(reg)
                    .or_insert_with(|| Rc::new(BTreeSet::from([(false, site)])));
                self.open
                    .entry(reg)
                    .and_modify(|known| add_all(known, value))
                    .or_insert_with(|| Rc::clone(value));
            }
            Event::Close => {
                self.open.remove(&reg);
            }
        }
    }
}

fn add_all(known: &mut Origins, more: &Origins) {
    if !Rc::ptr_eq(known, more) && !more.is_subset(known) {
        Rc::make_mut(known).extend(more.iter().copied());
    }
}

/// The variable of each read (None: no value reaches it) and of each write.
struct Webs {
    uses: HashMap<Site, Option<Origin>>,
    defs: HashMap<Site, Origin>,
}

fn events(id: Id, block: &Block, loops: &Loops) -> Vec<(Event, Site)> {
    let mut found = Vec::new();
    let end = block.stmts.len();
    let mut read = |at: usize, parts: Vec<Part<'_>>| {
        let (mut captures, mut uses) = (Vec::new(), Vec::new());
        for part in parts {
            part.walk(&mut |node| {
                if let Node::Expr(expr) = node {
                    match &**expr {
                        Expr::Reg(reg) => uses.push((Event::Use, (id, at, *reg))),
                        Expr::Closure(closure) => {
                            uses.extend(closure.registers().map(|reg| (Event::Use, (id, at, reg))));
                            captures.extend(
                                closure.shared().map(|reg| (Event::Capture, (id, at, reg))),
                            );
                        }
                        _ => {}
                    }
                }
            });
        }
        found.extend(captures);
        found.extend(uses);
        let targets = match block.stmts.get(at) {
            Some(Stmt::Assign(assign)) => &assign.targets,
            Some(Stmt::Close(reg, _)) => {
                found.push((Event::Close, (id, at, *reg)));
                return;
            }
            Some(_) => return,
            None => &block.vars,
        };
        let targets = targets.iter().filter_map(|target| target.reg());
        found.extend(targets.map(|reg| (Event::Def, (id, at, reg))));
    };
    for (at, stmt) in block.stmts.iter().enumerate() {
        read(at, stmt_parts(stmt, loops));
    }
    read(end, block_parts(block).collect());
    found
}

/// A local captured by reference stays one variable while it is open: writes
/// between the closure's creation and Luraph's close join it.
fn webs(function: &Function) -> Webs {
    let Function {
        entry,
        blocks,
        loops,
        ..
    } = function;
    let events: BTreeMap<_, _> = blocks
        .iter()
        .map(|(id, block)| (id, events(id, block, loops)))
        .collect();
    let order = cfg::order(*entry, blocks);
    let mut preds = vec![Vec::new(); blocks.bound()];
    for (id, block) in blocks.iter() {
        for &next in &block.succ {
            preds[next].push(id);
        }
    }
    let mut before = vec![State::default(); blocks.bound()];
    let mut after = vec![State::default(); blocks.bound()];
    let mut changed = true;
    while changed {
        changed = false;
        for &id in &order {
            let mut state = State::default();
            for &pred in &preds[id] {
                state.merge(&after[pred]);
            }
            before[id] = state.clone();
            for &(event, site) in &events[&id] {
                state.apply(event, site);
            }
            if state != after[id] {
                after[id] = state;
                changed = true;
            }
        }
    }

    let mut union = Union::default();
    let mut uses = HashMap::new();
    let mut defs = HashMap::new();
    let join_all = |union: &mut Union, origins: &Origins| {
        let first = *origins.first()?;
        for &origin in origins.iter().skip(1) {
            union.join(first, origin);
        }
        Some(first)
    };
    for (&id, events) in &events {
        let mut state = std::mem::take(&mut before[id]);
        for &(event, site) in events {
            let reg = site.2;
            match event {
                Event::Use => {
                    let value = state.values.get(&reg);
                    uses.insert(site, value.and_then(|value| join_all(&mut union, value)));
                }
                Event::Def => {
                    for &open in state
                        .open
                        .get(&reg)
                        .into_iter()
                        .flat_map(|open| open.iter())
                    {
                        union.join(open, (true, site));
                    }
                    defs.insert(site, (true, site));
                }
                _ => {}
            }
            state.apply(event, site);
            if let Event::Capture = event {
                join_all(&mut union, &state.values[&reg]);
            }
        }
    }
    for origin in uses.values_mut().flatten() {
        *origin = union.find(*origin);
    }
    for origin in defs.values_mut() {
        *origin = union.find(*origin);
    }
    Webs { uses, defs }
}

struct Names<'a> {
    webs: Webs,
    prefix: &'a str,
    names: HashMap<Origin, Name>,
    /// Variables named so far for each register.
    counts: HashMap<i64, usize>,
    block: Id,
    at: usize,
}

impl Names<'_> {
    fn name(&mut self, web: Origin, reg: i64) -> Name {
        if let Some(name) = self.names.get(&web) {
            return Rc::clone(name);
        }
        let count = self.counts.entry(reg).or_insert(0);
        let name: Name = if *count == 0 {
            format!("{}{reg}", self.prefix).into()
        } else {
            format!("{}{reg}_{count}", self.prefix).into()
        };
        *count += 1;
        self.names.insert(web, Rc::clone(&name));
        name
    }

    fn define(&mut self, target: &mut E) {
        if let Some(reg) = target.reg() {
            let web = self.webs.defs[&(self.block, self.at, reg)];
            *target = Rc::new(Expr::Local(self.name(web, reg)));
        }
    }
}

impl Map for Names<'_> {
    fn expr(&mut self, expr: &E) -> Option<E> {
        match &**expr {
            Expr::Reg(reg) => {
                let web = *self.webs.uses.get(&(self.block, self.at, *reg))?;
                Some(match web {
                    Some(web) => Rc::new(Expr::Local(self.name(web, *reg))),
                    None => nil(),
                })
            }
            Expr::Closure(closure) => {
                let mut names: Vec<(i64, Name)> = Vec::new();
                for reg in closure.registers() {
                    let web = self.webs.uses.get(&(self.block, self.at, reg)).copied();
                    let name = match web.flatten() {
                        Some(web) => self.name(web, reg),
                        None => "nil".into(),
                    };
                    if names.iter().all(|(known, _)| *known != reg) {
                        names.push((reg, name));
                    }
                }
                closure.names.replace(names);
                Some(Rc::clone(expr))
            }
            _ => None,
        }
    }
}

/// What is left of `register = value` when nothing reads the register.
fn without_target(assign: &Assign) -> Option<Stmt> {
    match &assign.values {
        Multi {
            items,
            tail: Some(Tail::Call(call)),
        } if items.is_empty() => Some(Stmt::Call(Rc::clone(call))),
        values => {
            let value = values.only()?;
            if let Expr::Call(function, _) = &**value {
                return Some(if function.is_global("table.pack") {
                    Stmt::Comment(String::new())
                } else {
                    Stmt::Call(Rc::clone(value))
                });
            }
            let acts = any(value, &mut |node| node.is_call() || node.is_closure());
            (!acts).then(|| Stmt::Comment(String::new()))
        }
    }
}

/// Replaces registers by named variables; gives the names.
pub fn rename(function: &mut Function, prefix: &str) -> HashSet<Name> {
    let webs = webs(function);
    let used: HashSet<_> = webs.uses.values().flatten().copied().collect();
    for (id, block) in function.blocks.iter_mut() {
        for (at, stmt) in block.stmts.iter_mut().enumerate() {
            if let Stmt::Assign(assign) = stmt
                && let [target] = &assign.targets[..]
                && let Some(reg) = target.reg()
                && webs
                    .defs
                    .get(&(id, at, reg))
                    .is_some_and(|web| !used.contains(web))
                && let Some(rest) = without_target(assign)
            {
                *stmt = rest;
            }
        }
    }
    let mut names = Names {
        webs,
        prefix,
        names: HashMap::new(),
        counts: HashMap::new(),
        block: 0,
        at: 0,
    };
    let Function { blocks, loops, .. } = function;
    for (id, block) in blocks.iter_mut() {
        names.block = id;
        for (at, stmt) in block.stmts.iter_mut().enumerate() {
            names.at = at;
            if let Stmt::Assign(assign) = stmt {
                // Targets get their names before values do.
                for target in &mut assign.targets {
                    if target.reg().is_some() {
                        names.define(target);
                    } else if !plain_target(target) {
                        *target = map_expr(target, &mut names);
                    }
                }
                assign.values = map_multi(&assign.values, &mut names);
                assign.pack = false;
            } else {
                map_stmt(stmt, loops, &mut names);
            }
        }
        names.at = block.stmts.len();
        map_end(block, &mut names);
        for variable in &mut block.vars {
            names.define(variable);
        }
    }
    names.names.into_values().collect()
}

// ---- names in statements

fn names_in(part: Part<'_>, found: &mut dyn FnMut(&Name)) {
    part.walk(&mut |node| {
        if let Node::Expr(expr) = node {
            match &**expr {
                Expr::Local(name) => found(name),
                Expr::Func(function) => function.captures.iter().for_each(&mut *found),
                _ => {}
            }
        }
    });
}

/// Names a statement reads itself, without its nested blocks.
fn reads(stmt: &Stmt, loops: &Loops) -> Vec<Name> {
    let mut names = Vec::new();
    for part in stmt_parts(stmt, loops) {
        names_in(part, &mut |name| names.push(Rc::clone(name)));
    }
    names
}

fn writes(stmt: &Stmt) -> Vec<Name> {
    let targets = stmt.as_assign().map_or(&[][..], |assign| &assign.targets);
    targets
        .iter()
        .filter_map(|target| target.local().cloned())
        .collect()
}

fn loop_names(kind: &LoopKind) -> Vec<Name> {
    match kind {
        LoopKind::For(variable, _) => variable.local().cloned().into_iter().collect(),
        LoopKind::ForIn(variables, _) => variables
            .iter()
            .filter_map(|variable| variable.local().cloned())
            .collect(),
        _ => Vec::new(),
    }
}

pub fn nested(stmt: &Stmt) -> Vec<&Vec<Stmt>> {
    match stmt {
        Stmt::If(_, then, other) => vec![then, other],
        Stmt::Loop(_, body) | Stmt::Do(body) => vec![body],
        _ => Vec::new(),
    }
}

pub fn nested_mut(stmt: &mut Stmt) -> Vec<&mut Vec<Stmt>> {
    match stmt {
        Stmt::If(_, then, other) => vec![then, other],
        Stmt::Loop(_, body) | Stmt::Do(body) => vec![body],
        _ => Vec::new(),
    }
}

// ---- declarations

/// A statement's place: the blocks around it, outermost first, with the
/// index in each.
type Path = Rc<[(usize, usize)]>;

/// Names in order of appearance, with the statements they appear in.
#[derive(Default)]
struct Occurrences {
    index: HashMap<Name, usize>,
    paths: Vec<(Name, Vec<Path>)>,
}

impl Occurrences {
    fn add(&mut self, name: Name, path: &Path) {
        let next = self.paths.len();
        let at = *self.index.entry(Rc::clone(&name)).or_insert(next);
        if at == next {
            self.paths.push((name, Vec::new()));
        }
        self.paths[at].1.push(Rc::clone(path));
    }
}

/// Blocks are numbered in the order this visits them.
struct Survey<'a> {
    loops: &'a Loops,
    found: Occurrences,
    blocks: usize,
    /// What each loop body reads before it writes it: carried over turns.
    carried: HashMap<usize, HashSet<Name>>,
}

impl Survey<'_> {
    fn block(&mut self, stmts: &[Stmt], path: &[(usize, usize)]) {
        let block = self.blocks;
        self.blocks += 1;
        for (at, stmt) in stmts.iter().enumerate() {
            let here: Path = path.iter().copied().chain([(block, at)]).collect();
            for name in reads(stmt, self.loops).into_iter().chain(writes(stmt)) {
                self.found.add(name, &here);
            }
            if let Stmt::Loop(_, body) = stmt {
                self.carried
                    .insert(self.blocks, exposed_reads(body, self.loops));
            }
            for inner in nested(stmt) {
                self.block(inner, &here);
            }
        }
    }
}

/// Names read before they are surely written.
fn exposed_reads(stmts: &[Stmt], loops: &Loops) -> HashSet<Name> {
    fn run(
        stmts: &[Stmt],
        mut known: HashSet<Name>,
        loops: &Loops,
        exposed: &mut HashSet<Name>,
    ) -> HashSet<Name> {
        for stmt in stmts {
            if !matches!(
                stmt,
                Stmt::Loop(LoopKind::While(_) | LoopKind::Repeat(_), _)
            ) {
                let reads = reads(stmt, loops).into_iter();
                exposed.extend(reads.filter(|name| !known.contains(name)));
            }
            match stmt {
                Stmt::If(_, then, other) => {
                    let then = run(then, known.clone(), loops, exposed);
                    known = run(other, known, loops, exposed);
                    known.retain(|name| then.contains(name));
                }
                Stmt::Loop(kind, body) => {
                    let mut inner = known.clone();
                    inner.extend(loop_names(kind));
                    run(body, inner, loops, exposed);
                }
                _ => known.extend(writes(stmt)),
            }
        }
        known
    }
    let mut exposed = HashSet::new();
    run(stmts, HashSet::new(), loops, &mut exposed);
    exposed
}

fn loop_variables(stmts: &[Stmt], found: &mut HashSet<Name>) {
    for stmt in stmts {
        if let Stmt::Loop(kind, _) = stmt {
            found.extend(loop_names(kind));
        }
        for inner in nested(stmt) {
            loop_variables(inner, found);
        }
    }
}

/// Names written outside the loops that bind them.
fn assigned(stmts: &[Stmt], bound: &HashSet<Name>, found: &mut HashSet<Name>) {
    for stmt in stmts {
        found.extend(
            writes(stmt)
                .into_iter()
                .filter(|name| !bound.contains(name)),
        );
        if let Stmt::Loop(kind, body) = stmt {
            let mut bound = bound.clone();
            bound.extend(loop_names(kind));
            assigned(body, &bound, found);
        } else {
            for inner in nested(stmt) {
                assigned(inner, bound, found);
            }
        }
    }
}

/// Declares this function's own variables where they are first needed, in
/// the innermost block that holds every use.
pub fn declare(body: &mut Vec<Stmt>, loops: &Loops, own: &HashSet<Name>) {
    let mut survey = Survey {
        loops,
        found: Occurrences::default(),
        blocks: 0,
        carried: HashMap::new(),
    };
    survey.block(body, &[]);
    let mut variables = HashSet::new();
    loop_variables(body, &mut variables);
    let mut written = HashSet::new();
    assigned(body, &HashSet::new(), &mut written);

    let mut places: HashMap<usize, BTreeMap<usize, Vec<Name>>> = HashMap::new();
    for (name, paths) in survey.found.paths {
        if variables.contains(&name) && !written.contains(&name) || !own.contains(&name) {
            continue;
        }
        let (block, at) = place(&name, &paths, &survey.carried);
        let block = places.entry(block).or_default();
        block.entry(at).or_default().push(name);
    }
    insert(body, loops, &mut 0, &mut places);
}

fn place(name: &Name, paths: &[Path], carried: &HashMap<usize, HashSet<Name>>) -> (usize, usize) {
    let common = paths[1..].iter().fold(paths[0].len(), |common, path| {
        let same = paths[0][..common].iter().zip(path.iter());
        same.take_while(|(a, b)| a == b).count()
    });
    let mut found = None;
    for depth in 0..=common {
        let Some(steps) = paths
            .iter()
            .map(|path| path.get(depth))
            .collect::<Option<Vec<_>>>()
        else {
            break;
        };
        let block = steps[0].0;
        if steps.iter().any(|step| step.0 != block)
            || depth != 0
                && carried
                    .get(&block)
                    .is_some_and(|names| names.contains(name))
        {
            break;
        }
        found = steps.iter().map(|step| step.1).min().map(|at| (block, at));
    }
    found.unwrap_or_default()
}

fn insert(
    stmts: &mut Vec<Stmt>,
    loops: &Loops,
    count: &mut usize,
    places: &mut HashMap<usize, BTreeMap<usize, Vec<Name>>>,
) {
    let block = *count;
    *count += 1;
    for stmt in stmts.iter_mut() {
        for inner in nested_mut(stmt) {
            insert(inner, loops, count, places);
        }
    }
    for (at, mut names) in places.remove(&block).into_iter().flatten().rev() {
        if let Some(stmt) = stmts.get_mut(at) {
            let reads = reads(stmt, loops);
            if let Stmt::Assign(assign) = stmt
                && !assign.local
            {
                let targets: Vec<_> = assign.targets.iter().map_while(|t| t.local()).collect();
                let whole = targets.len() == assign.targets.len() && !targets.is_empty();
                let same = targets.len() == names.len()
                    && names.iter().all(|name| targets.contains(&name));
                if whole && same && !names.iter().any(|name| reads.contains(name)) {
                    assign.local = true;
                    continue;
                }
                if let [target] = targets[..]
                    && whole
                    && names.contains(target)
                    && !reads.contains(target)
                {
                    let target = Rc::clone(target);
                    assign.local = true;
                    names.retain(|name| *name != target);
                }
            }
        }
        if !names.is_empty() {
            stmts.insert(at, Stmt::Local(names));
        }
    }
}

// ---- Luau's limit of 200 locals

fn declared(stmt: &Stmt) -> Vec<Name> {
    match stmt {
        Stmt::Local(names) => names.clone(),
        Stmt::Assign(assign) if assign.local => writes(stmt),
        _ => Vec::new(),
    }
}

fn count_declared(stmts: &[Stmt]) -> i64 {
    stmts.iter().map(|stmt| declared(stmt).len() as i64).sum()
}

fn names_anywhere(stmt: &Stmt, loops: &Loops, found: &mut HashSet<Name>) {
    found.extend(reads(stmt, loops));
    found.extend(writes(stmt));
    for inner in nested(stmt) {
        for stmt in inner {
            names_anywhere(stmt, loops, found);
        }
    }
}

/// The last statement that mentions each name.
fn last_uses(stmts: &[Stmt], loops: &Loops) -> HashMap<Name, usize> {
    let mut last = HashMap::new();
    for (at, stmt) in stmts.iter().enumerate() {
        let mut names = HashSet::new();
        names_anywhere(stmt, loops, &mut names);
        last.extend(names.into_iter().map(|name| (name, at)));
    }
    last
}

/// Keeps the locals active at any point below the limit, with do ... end
/// blocks around parts whose locals are dead afterwards.
pub fn limit_locals(stmts: Vec<Stmt>, loops: &Loops, outer: i64) -> Vec<Stmt> {
    const BUDGET: i64 = 180;
    let mut stmts = if outer + count_declared(&stmts) > BUDGET {
        fit(stmts, loops, BUDGET - outer)
    } else {
        stmts
    };
    let mut active = outer;
    for stmt in &mut stmts {
        let extra = match stmt {
            Stmt::Loop(kind, _) => loop_names(kind).len() as i64,
            _ => 0,
        };
        for inner in nested_mut(stmt) {
            *inner = limit_locals(std::mem::take(inner), loops, active + extra);
        }
        active += declared(stmt).len() as i64;
    }
    stmts
}

/// Small do ... end segments when they suffice, else a split in two parts.
fn fit(stmts: Vec<Stmt>, loops: &Loops, room: i64) -> Vec<Stmt> {
    if count_declared(&stmts) <= room {
        return stmts;
    }
    let segments = Segments::new(&stmts, loops, room);
    if segments.peak(stmts.len()) > room {
        return match split(stmts, loops, room) {
            Ok(split) => split,
            Err(stmts) => segments.wrap(stmts, room),
        };
    }
    segments.wrap(stmts, room)
}

/// Cuts a block into a prefix in do ... end and the rest, where the fewest
/// locals live across the cut: those are declared in front. Gives the block
/// back if no cut helps.
fn split(stmts: Vec<Stmt>, loops: &Loops, room: i64) -> Result<Vec<Stmt>, Vec<Stmt>> {
    let count = stmts.len();
    let declared_at: Vec<_> = stmts.iter().map(declared).collect();
    let total = count_declared(&stmts);
    let last = last_uses(&stmts, loops);
    let mut first: HashMap<&Name, usize> = HashMap::new();
    let mut order = Vec::new();
    for (at, names) in declared_at.iter().enumerate() {
        for name in names {
            first.entry(name).or_insert_with(|| {
                order.push(name);
                at
            });
        }
    }
    let end = |name: &Name| last.get(name).copied().unwrap_or(first[name]);
    let mut crossing = vec![0; count + 2];
    for &name in &order {
        if end(name) > first[name] {
            crossing[first[name] + 1] += 1;
            crossing[end(name) + 1] -= 1;
        }
    }
    let mut best: Option<(i64, i64, usize)> = None;
    let (mut cross, mut left) = (0, 0);
    for cut in 1..count {
        cross += crossing[cut];
        left += declared_at[cut - 1].len() as i64;
        if left <= cross {
            continue;
        }
        let peak = left.max(cross + total - left);
        if best.is_none_or(|(p, c, _)| (peak, cross) < (p, c)) {
            best = Some((peak, cross, cut));
        }
    }
    let Some((_, _, cut)) = best.filter(|(peak, ..)| *peak < total) else {
        return Err(stmts);
    };
    let hoisted: Vec<_> = order
        .iter()
        .filter(|&&name| first[name] < cut && cut <= end(name))
        .map(|&name| Rc::clone(name))
        .collect();
    let room = room - hoisted.len() as i64;
    let mut prefix = stmts;
    let rest = prefix.split_off(cut);
    let mut out = declarations(&hoisted);
    let hoisted: HashSet<_> = hoisted.into_iter().collect();
    let prefix = undeclare(prefix, &hoisted);
    out.push(Stmt::Do(fit(prefix, loops, room)));
    out.extend(fit(rest, loops, room));
    Ok(out)
}

fn declarations(names: &[Name]) -> Vec<Stmt> {
    names
        .chunks(10)
        .map(|names| Stmt::Local(names.to_vec()))
        .collect()
}

/// Removes the declarations of `hoisted` names, which are declared before.
fn undeclare(stmts: Vec<Stmt>, hoisted: &HashSet<Name>) -> Vec<Stmt> {
    let mut out = Vec::with_capacity(stmts.len());
    for mut stmt in stmts {
        let mut kept = declared(&stmt);
        let count = kept.len();
        kept.retain(|name| !hoisted.contains(name));
        let changed = kept.len() != count;
        match &mut stmt {
            Stmt::Local(names) => {
                if kept.is_empty() {
                    continue;
                }
                *names = kept;
            }
            Stmt::Assign(assign) if changed => {
                assign.local = false;
                if !kept.is_empty() {
                    out.push(Stmt::Local(kept));
                }
            }
            _ => {}
        }
        out.push(stmt);
    }
    out
}

/// The source had scopes that left no trace in the bytecode: closed parts of
/// a block, whose locals are all dead after them. Locals that live long keep
/// a part from closing, so the longest-lived are declared in front of it.
struct Segments {
    declared_at: Vec<Vec<Name>>,
    hoisted: HashSet<Name>,
    /// First statement, end, locals declared inside.
    parts: Vec<(usize, usize, i64)>,
}

impl Segments {
    fn new(stmts: &[Stmt], loops: &Loops, room: i64) -> Self {
        let declared_at: Vec<_> = stmts.iter().map(declared).collect();
        let last = last_uses(stmts, loops);
        let end = |name: &Name, at: usize| last.get(name).copied().unwrap_or(at);
        let mut lives: Vec<_> = declared_at
            .iter()
            .enumerate()
            .flat_map(|(at, names)| {
                names
                    .iter()
                    .map(move |name| (end(name, at) as i64 - at as i64, name))
            })
            .collect();
        lives.sort_by(|a, b| b.cmp(a));
        let chunk = room.div_euclid(3).clamp(20, 80);
        let mut hoisted: HashSet<Name> = HashSet::new();
        let mut longest = lives.iter();
        let parts = loop {
            let mut parts = Vec::new();
            let (mut start, mut count, mut reach) = (0, 0, None);
            for (at, names) in declared_at.iter().enumerate() {
                for name in names.iter().filter(|name| !hoisted.contains(*name)) {
                    count += 1;
                    reach = reach.max(Some(end(name, at)));
                }
                if reach.is_none_or(|reach| at >= reach) {
                    parts.push((start, at + 1, count));
                    (start, count, reach) = (at + 1, 0, None);
                }
            }
            if start < stmts.len() {
                parts.push((start, stmts.len(), count));
            }
            let worst = parts.iter().map(|part| part.2).max().unwrap_or(0);
            if worst <= chunk || longest.len() == 0 || hoisted.len() as i64 + chunk >= room {
                break parts;
            }
            let step = (lives.len() / 50).max(1);
            hoisted.extend(longest.by_ref().take(step).map(|(_, name)| Rc::clone(name)));
        };
        Self {
            declared_at,
            hoisted,
            parts,
        }
    }

    /// The most locals active at once in the wrapped block.
    fn peak(&self, count: usize) -> i64 {
        let wraps = |&&(start, end, locals): &&(usize, usize, i64)| {
            locals >= 1 && end - start > 1 && end - start < count
        };
        let inside = self.parts.iter().filter(wraps).map(|part| part.2).max();
        let outside: i64 = self
            .parts
            .iter()
            .filter(|part| !wraps(part))
            .map(|part| part.2)
            .sum();
        self.hoisted.len() as i64 + outside + inside.unwrap_or(0)
    }

    fn wrap(&self, stmts: Vec<Stmt>, room: i64) -> Vec<Stmt> {
        // Parts with a single local are wrapped only if that is not enough.
        let out = self.build(stmts.clone(), 2);
        if count_declared(&out) <= room - 10 {
            out
        } else {
            self.build(stmts, 1)
        }
    }

    fn build(&self, stmts: Vec<Stmt>, least: i64) -> Vec<Stmt> {
        let count = stmts.len();
        let mut stmts = stmts.into_iter();
        let mut out = Vec::new();
        for &(start, end, locals) in &self.parts {
            let part = stmts.by_ref().take(end - start).collect();
            let part = undeclare(part, &self.hoisted);
            let front: Vec<_> = self.declared_at[start..end]
                .iter()
                .flatten()
                .filter(|name| self.hoisted.contains(*name))
                .cloned()
                .collect();
            out.extend(declarations(&front));
            if locals >= least && part.len() > 1 && end - start < count {
                out.push(Stmt::Do(part));
            } else {
                out.extend(part);
            }
        }
        out
    }
}

/// `local x` right before `x = value`: `local x = value`. Hoisting leaves such
/// pairs when the part it was for is not wrapped after all.
pub fn merge_declarations(stmts: Vec<Stmt>, loops: &Loops) -> Vec<Stmt> {
    let mut out: Vec<Stmt> = Vec::with_capacity(stmts.len());
    for mut stmt in stmts {
        for inner in nested_mut(&mut stmt) {
            *inner = merge_declarations(std::mem::take(inner), loops);
        }
        if let Some(Stmt::Local(names)) = out.last_mut() {
            let targets = writes(&stmt);
            let distinct = targets.iter().collect::<HashSet<_>>().len() == targets.len();
            let reads = reads(&stmt, loops);
            if let Stmt::Assign(assign) = &mut stmt
                && !assign.local
                && !targets.is_empty()
                && targets.len() == assign.targets.len()
                && distinct
                && targets
                    .iter()
                    .all(|name| names.contains(name) && !reads.contains(name))
            {
                // `local x` holds nil already.
                let nils = assign.values.tail.is_none()
                    && assign
                        .values
                        .items
                        .iter()
                        .all(|value| matches!(**value, Expr::Const(Val::Nil)));
                if nils {
                    continue;
                }
                assign.local = true;
                names.retain(|name| !targets.contains(name));
                if names.is_empty() {
                    out.pop();
                }
            }
        }
        out.push(stmt);
    }
    out
}

// ---- parameters

/// Rebuilds every expression of a body. Child functions are text already.
fn map_body(stmts: &mut [Stmt], loops: &mut Loops, done: &mut HashSet<Id>, map: &mut impl Map) {
    for stmt in stmts {
        let mut header = |header: Id, loops: &mut Loops, map: &mut _| {
            if done.insert(header) {
                loops[header] = map_list(&loops[header], map);
            }
        };
        match stmt {
            Stmt::If(cond, ..) | Stmt::Loop(LoopKind::While(cond) | LoopKind::Repeat(cond), _) => {
                *cond = map_expr(cond, map);
            }
            Stmt::Loop(LoopKind::For(_, id) | LoopKind::ForIn(_, id), _) | Stmt::ForPrep(id) => {
                header(*id, loops, map);
            }
            Stmt::Return(Some(values)) => *values = map_multi(values, map),
            _ => map_stmt(stmt, loops, map),
        }
        for inner in nested_mut(stmt) {
            map_body(inner, loops, done, map);
        }
    }
}

fn visit_body<'a>(stmts: &'a [Stmt], loops: &'a Loops, visit: &mut dyn FnMut(Node<'a>)) {
    for stmt in stmts {
        for part in stmt_parts(stmt, loops) {
            part.walk(visit);
        }
        for inner in nested(stmt) {
            visit_body(inner, loops, visit);
        }
    }
}

/// The first vararg a node takes as the start of a list.
fn rest_start(node: Node<'_>) -> Option<i64> {
    let tail = match node {
        Node::Tail(tail) => tail,
        Node::Expr(expr) => match &**expr {
            Expr::Count(tail) => tail,
            _ => return None,
        },
        Node::Captured(_) => return None,
    };
    match tail {
        Tail::Vararg(start) => Some(*start),
        _ => None,
    }
}

/// Reads of `...` once its first values are parameters.
struct Params<'a>(&'a [Name]);

impl Params<'_> {
    fn after(&self, index: i64) -> i64 {
        index - self.0.len() as i64
    }
}

impl Map for Params<'_> {
    fn expr(&mut self, expr: &E) -> Option<E> {
        match &**expr {
            Expr::Vararg(index) => Some(Rc::new(
                match usize::try_from(index - 1)
                    .ok()
                    .and_then(|at| self.0.get(at))
                {
                    Some(name) => Expr::Local(Rc::clone(name)),
                    None => Expr::Vararg(self.after(*index)),
                },
            )),
            Expr::Count(Tail::Vararg(start)) => {
                Some(Rc::new(Expr::Count(Tail::Vararg(self.after(*start)))))
            }
            _ => None,
        }
    }

    fn tail(&mut self, tail: &Tail) -> Option<Tail> {
        match tail {
            Tail::Vararg(start) => Some(Tail::Vararg(self.after(*start))),
            _ => None,
        }
    }
}

/// Luraph's functions take `...` and copy their parameters out of it: each
/// `local x = <vararg i>` becomes a parameter, with names for the gaps.
pub fn extract_params(body: &mut Vec<Stmt>, loops: &mut Loops) -> Vec<Name> {
    let vararg = |stmt: &Stmt| -> Option<(i64, Name)> {
        let assign = stmt.as_assign()?;
        let (target, value) = assign.single()?;
        match **value {
            Expr::Vararg(index) if assign.local => Some((index, Rc::clone(target.local()?))),
            _ => None,
        }
    };
    let mut lead: BTreeMap<i64, Name> = BTreeMap::new();
    let mut top = 0;
    let mut limit = i64::MAX;
    let (mut again, mut seen) = (HashSet::new(), HashSet::new());
    let (mut changed, mut captured) = (HashSet::new(), HashSet::new());
    for stmt in body.iter() {
        if let Some((index, name)) = vararg(stmt)
            && !lead.contains_key(&index)
            && seen.insert(Rc::clone(&name))
        {
            top = top.max(index);
            lead.insert(index, name);
            continue;
        }
        names_anywhere(stmt, loops, &mut seen);
        let stmt = std::slice::from_ref(stmt);
        assigned(stmt, &HashSet::new(), &mut changed);
        visit_body(stmt, loops, &mut |node| {
            match node.expr().map(|expr| &**expr) {
                Some(Expr::Vararg(index)) => {
                    top = top.max(*index);
                    again.insert(*index);
                }
                Some(Expr::Func(function)) => captured.extend(function.captures.iter().cloned()),
                _ => {}
            }
            if let Some(start) = rest_start(node) {
                limit = limit.min(start - 1);
            }
        });
    }
    top = top.min(limit);
    // A later read of the argument wants its first value.
    lead.retain(|index, name| {
        let kept = !again.contains(index) || !changed.contains(name) && !captured.contains(name);
        *index <= top && kept
    });
    let mut params: Vec<Name> = Vec::new();
    for index in 1..=top {
        let name = lead.get(&index).cloned().unwrap_or_else(|| {
            let mut name = format!("arg{index}");
            while lead.values().chain(&params).any(|known| **known == *name) {
                name.push('_');
            }
            name.into()
        });
        params.push(name);
    }
    let mut lead = lead;
    body.retain(|stmt| match vararg(stmt) {
        Some((index, name)) if lead.get(&index) == Some(&name) => {
            lead.remove(&index);
            false
        }
        _ => true,
    });
    if !params.is_empty() {
        map_body(body, loops, &mut HashSet::new(), &mut Params(&params));
    }
    let mut rest = false;
    visit_body(body, loops, &mut |node| {
        rest |= rest_start(node).is_some()
            || matches!(
                node.expr().map(|expr| &**expr),
                Some(Expr::Vararg(_) | Expr::Count(_))
            );
    });
    if rest {
        params.push("...".into());
    }
    params
}
