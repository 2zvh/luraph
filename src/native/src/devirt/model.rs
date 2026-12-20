//! The shape of the interpreters in a VM source file: their dispatch loops,
//! the functions that make them, and the variables that hold VM state.

use super::ast::{self, Any, Decl, Expr, Function, Item, Kind, Loc, Node, Source, Stat, StatKind};
use super::value::{Key, Map, Run, Set, Val, unsupported};
use crate::lower::{Name, Op, UnOp};
use std::cell::{Cell, OnceCell, RefCell};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

/// What a local of the interpreter stands for, when it is not a plain value.
#[derive(Clone, Debug, PartialEq)]
pub enum Special {
    /// A variable of the enclosing for loops.
    Pseudo(Name),
    /// The list of open upvalue boxes.
    Sink,
    /// The loop stack of an LPH_JIT function.
    JitStack,
    Reg(i64),
    Upval(i64),
}

/// How a captured prototype names its interpreter.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Maker {
    /// `maker(vm, proto, upvalues)` assigns the interpreter to a local.
    Assigned,
    /// The interpreter decodes its prototype itself.
    Inside,
}

/// Parts that only LPH_JIT functions have: plain Luau state machines.
#[derive(Debug)]
pub struct Jit {
    /// The state variable, and the local the loop tests.
    pub pc: Decl,
    pub condition: Option<Decl>,
    /// Its loop, as a position in the function body.
    pub at: usize,
    pub assigned: HashSet<Decl>,
    pub params: Vec<Decl>,
    pub locals: Vec<Decl>,
}

#[derive(Debug)]
pub struct Model {
    pub tag: String,
    pub kind: Maker,
    /// The function that makes the interpreter; none for a function that an
    /// LPH_JIT function makes.
    pub maker: Option<&'static Function>,
    pub vm: &'static Function,
    /// The function with the dispatch loops: `vm`, or one it calls protected.
    pub inner: &'static Function,
    dispatch: HashSet<usize>,
    /// The statements of `vm` before the protected call, the variables that
    /// get its results, and the statements after it.
    pub prologue: &'static [Stat],
    pub results: Vec<&'static ast::Local>,
    pub post: Option<&'static [Stat]>,
    /// The protected call is an argument of another call.
    pub nested: bool,
    pub special: Map<Decl, Special>,
    /// The for loop stack, and the field of an entry with the one below.
    pub loop_stack: Option<(Decl, Key)>,
    pub proto_index: usize,
    pub upvalues_index: usize,
    /// The functions around the maker, outermost first.
    pub chain: Vec<&'static Function>,
    /// Variables of the functions around the interpreter.
    pub outer: Vec<(Decl, Name)>,
    /// v14: the maker sits in an initializer and closes over its variables,
    /// which a capture has under these names.
    pub closed_over: Vec<(Decl, String)>,
    pub v14: bool,
    pub curried: bool,
    pub jit: Option<Jit>,
    pub source: Rc<SourceFile>,
    pub cache: Cache,
}

/// Results that hold for every function an interpreter runs.
#[derive(Debug, Default)]
pub struct Cache {
    /// Dispatch loop of a mode, by the function's own selector.
    pub loops: RefCell<HashMap<(Option<Key>, Option<Key>), usize>>,
    /// Modes that keep the selector.
    pub keeps: RefCell<HashSet<(Option<Key>, Option<Key>)>>,
    /// `R[x]` pairs in the dispatch loops.
    pub indexed: OnceCell<Vec<(Decl, Decl)>>,
    pub loop_locals: OnceCell<HashSet<Decl>>,
    pub restored: Cell<bool>,
}

/// One VM source file: the script, or a chunk it loaded.
#[derive(Debug)]
pub struct SourceFile {
    pub key: String,
    pub text: Source,
    /// Functions in table constructors, by key, and assigned by index.
    pub functions: Map<Key, &'static Function>,
    pub assigned: Map<(Rc<[u8]>, Key), &'static Function>,
    /// The model that each maker function belongs to.
    pub makers: RefCell<HashMap<usize, &'static Model>>,
    /// Models of functions that LPH_JIT functions make.
    nested: RefCell<HashMap<usize, Option<&'static Model>>>,
}

pub fn address<T>(node: &T) -> usize {
    std::ptr::from_ref(node) as usize
}

impl Model {
    pub fn is_dispatch(&self, stat: &Stat) -> bool {
        self.dispatch.contains(&address(stat))
    }

    /// The prototype a capture belongs to.
    pub fn proto_of(&self, capture: &Capture) -> Option<Val> {
        match capture.get("self") {
            Some(value) if !value.is_nil() => Some(value.clone()),
            _ => capture
                .get(&*self.maker?.args.get(self.proto_index)?.name)
                .cloned(),
        }
    }

    /// The table the interpreter keeps its state in.
    pub fn state_of(&self, capture: &Capture) -> Option<Val> {
        if let Some(arg) = self
            .chain
            .first()
            .and_then(|function| function.args.first())
            && let Some(value) = capture.get(&*arg.name)
            && !value.is_nil()
        {
            return Some(value.clone());
        }
        capture.get(&*self.maker?.args.first()?.name).cloned()
    }

    /// The arguments its maker got for one prototype.
    pub fn maker_args(
        &self,
        state: &Val,
        proto: &Val,
        upvalues: &Val,
        capture: Option<&Capture>,
    ) -> Vec<Val> {
        let args: &[_] = self.maker.map_or(&[], |maker| &maker.args);
        let count = args.len().max(3);
        if self.kind == Maker::Inside
            && let Some(capture) = capture
        {
            if self.chain.is_empty() {
                // The maker does not take (state, prototype, upvalues): the
                // capture holds its real arguments.
                let mut values: Vec<_> = args
                    .iter()
                    .map(|arg| capture.get(&*arg.name).cloned().unwrap_or(Val::Nil))
                    .collect();
                values.resize(count, Val::Nil);
                return values;
            }
            // The capture has the numeric arguments of the innermost maker
            // (v15.2: the function's decryption keys); the others stand for
            // the upvalue list.
            let mut values = vec![upvalues.clone(); count];
            for (value, arg) in values.iter_mut().zip(args) {
                if let Some(Val::Num(number)) = capture.get(&*format!("__m_{}", arg.name)) {
                    *value = Val::Num(*number);
                }
            }
            return values;
        }
        // With a single argument both positions may be the same: the
        // prototype wins.
        let mut values = vec![Val::Nil; count.max(self.upvalues_index + 1)];
        values[0] = state.clone();
        values[self.upvalues_index] = upvalues.clone();
        values[self.proto_index] = proto.clone();
        values
    }

    /// The name of the table with the interpreter's state, in captures.
    pub fn state_names(&self) -> impl Iterator<Item = &Name> {
        let maker = self.maker.and_then(|maker| maker.args.first());
        let outer = self.chain.first().and_then(|outer| outer.args.first());
        maker.into_iter().chain(outer).map(|arg| &arg.name)
    }

    /// The model of a function that the code of this one makes.
    pub fn nested(&'static self, function: &'static Function) -> Option<&'static Self> {
        let mut nested = self.source.nested.borrow_mut();
        *nested.entry(address(function)).or_insert_with(|| {
            let tag = format!("jit-nested@{}", function.at);
            jit_model(tag, None, 1, function, &self.source)
                .map(|model| &*Box::leak(Box::new(model)))
        })
    }
}

/// The values the harness saw in the variables of one prototype's maker.
pub type Capture = indexmap::IndexMap<String, Val>;

// ---- dispatch loops

fn endless(stat: &'static Stat) -> Option<&'static [Stat]> {
    match &stat.kind {
        StatKind::While(
            Expr {
                kind: Kind::Bool(true),
                ..
            },
            body,
        )
        | StatKind::Repeat(
            Expr {
                kind: Kind::Bool(false),
                ..
            },
            body,
        ) => Some(body),
        _ => None,
    }
}

fn is_comparison(node: Node) -> bool {
    matches!(
        node.unwrap().kind,
        Kind::Binary(Op::Lt | Op::Le | Op::Gt | Op::Ge | Op::Eq | Op::Ne, ..)
    )
}

/// `op = CODE[pc]`, with the variables that get values.
fn fetches(stat: &'static Stat) -> bool {
    let (named, values): (Vec<bool>, _) = match &stat.kind {
        StatKind::Local(vars, values) => (vec![true; vars.len()], ast::read(values)),
        StatKind::Assign(vars, values) => (
            ast::read(vars)
                .iter()
                .map(|var| var.local().is_some())
                .collect(),
            ast::read(values),
        ),
        _ => return false,
    };
    named
        .iter()
        .zip(values)
        .any(|(named, value)| *named && fetch(value).is_some())
}

/// The variable that indexes the code, in `CODE[pc]`.
fn fetch(node: Node) -> Option<&'static ast::Local> {
    let Kind::Index(code, pc) = node.unwrap().kind else {
        return None;
    };
    code.unwrap().local()?;
    pc.unwrap().local()
}

/// `while true do local op = CODE[pc]; if ... end`, also as `repeat ... until
/// false`, after one other statement, or with the first test in a local.
fn is_dispatcher(stat: &'static Stat) -> bool {
    let Some(body) = endless(stat) else {
        return false;
    };
    (0..2).any(|at| {
        let [first, second, rest @ ..] = body.get(at..).unwrap_or_default() else {
            return false;
        };
        let single = match &second.kind {
            StatKind::Local(_, values) | StatKind::Assign(_, values) if values.len() == 1 => {
                Some(values[0].get())
            }
            _ => None,
        };
        fetches(first)
            && (matches!(second.kind, StatKind::If(..))
                || single.is_some_and(is_comparison)
                    && matches!(
                        rest,
                        [
                            Stat {
                                kind: StatKind::If(..),
                                ..
                            },
                            ..
                        ]
                    ))
    })
}

/// The value fetched at the head of a dispatch loop.
pub fn fetched(stat: &'static Stat) -> Option<Node> {
    let body = endless(stat)?;
    for stat in body.iter().take(2) {
        let (StatKind::Local(_, values) | StatKind::Assign(_, values)) = &stat.kind else {
            continue;
        };
        for value in ast::read(values) {
            if fetch(value).is_some() {
                return Some(value.unwrap());
            }
        }
    }
    None
}

/// The instruction pointer of a dispatch loop.
pub fn pointer(stat: &'static Stat) -> Option<&'static ast::Local> {
    fetch(fetched(stat)?)
}

// ---- makers

struct Found {
    at: (u32, u32),
    kind: Maker,
    maker: Option<&'static Function>,
    vm: &'static Function,
    chain: Vec<&'static Function>,
    curried: bool,
    proto_index: usize,
    upvalues_index: usize,
}

/// Where the interpreter closure is on a stack of functions: two nested
/// `function(...)` count as the outer one.
fn vm_position(stack: &[&'static Function]) -> usize {
    let plain = |function: &Function| function.vararg && function.args.is_empty();
    match stack {
        [.., outer, inner] if plain(inner) && plain(outer) => stack.len() - 2,
        _ => stack.len() - 1,
    }
}

fn returned(function: &'static Function) -> Option<Node> {
    match &function.body.last()?.kind {
        StatKind::Return(values) if values.len() == 1 => Some(values[0]),
        _ => None,
    }
}

/// `function(a, b, c, d, e) ... return function(...) ... return vm end end`
fn is_curried(stack: &[&'static Function], vm: usize) -> bool {
    let Some(at) = vm.checked_sub(2) else {
        return false;
    };
    let (outer, middle) = (stack[at], stack[at + 1]);
    if outer.args.len() < 5 {
        return false;
    }
    let Some(result) = returned(outer) else {
        return false;
    };
    result
        .function()
        .is_some_and(|function| std::ptr::eq(function, middle))
        || result.local().is_some() && returned(middle).is_some_and(|value| value.local().is_some())
}

/// An interpreter that decodes its prototype itself: known by its second
/// statement.
fn decodes_inside(stack: &[&'static Function], found: &mut Vec<Found>) {
    if stack.is_empty() {
        return;
    }
    let position = vm_position(stack);
    let vm = stack[position];
    if !vm.vararg || !vm.args.is_empty() || vm.body.len() < 2 {
        return;
    }
    let call = |stat: &Stat| match &stat.kind {
        StatKind::Local(vars, values) => values
            .iter()
            .take(vars.len())
            .any(|value| matches!(value.get().kind, Kind::Call { .. })),
        _ => false,
    };
    let is_local = |stat: &Stat| matches!(&stat.kind, StatKind::Local(vars, _) if !vars.is_empty());
    if !is_local(&vm.body[0]) {
        return;
    }
    let target = vm.body[..vm.body.len() - 1]
        .iter()
        .take_while(|stat| matches!(stat.kind, StatKind::Local(..)))
        .position(call)
        .unwrap_or(0);
    let second = vm.body[target + 1].at;
    let at = (second.line, second.col);
    if found
        .iter()
        .any(|other| other.kind == Maker::Inside && other.at == at)
    {
        return;
    }
    found.push(Found {
        at,
        kind: Maker::Inside,
        maker: position.checked_sub(1).map(|at| stack[at]),
        vm,
        chain: stack[..position.saturating_sub(1)].to_vec(),
        curried: is_curried(stack, position),
        proto_index: 1,
        upvalues_index: 2,
    });
}

/// Finds what makes the interpreter around a dispatch loop.
fn register(stack: &[&'static Function], stats: &[(&'static Stat, usize)], found: &mut Vec<Found>) {
    let outer = stack.iter().rposition(|function| function.args.len() >= 2);
    if let Some(outer) = outer
        && let Some(&vm) = stack.get(outer + 1)
    {
        let stat = stats.iter().rfind(|(_, depth)| *depth == outer + 1);
        if let Some((stat, _)) = stat
            && let StatKind::Assign(vars, values) = &stat.kind
            && vars.iter().zip(values).any(|(var, value)| {
                var.get().local().is_some()
                    && value
                        .get()
                        .function()
                        .is_some_and(|function| std::ptr::eq(function, vm))
            })
        {
            let at = (stat.at.end_line, stat.at.end_col);
            if !found
                .iter()
                .any(|other| other.kind == Maker::Assigned && other.at == at)
            {
                let (proto_index, upvalues_index) = maker_parameters(stack[outer]);
                found.push(Found {
                    at,
                    kind: Maker::Assigned,
                    maker: Some(stack[outer]),
                    vm,
                    chain: stack[..outer].to_vec(),
                    curried: false,
                    proto_index,
                    upvalues_index,
                });
            }
            return;
        }
    }
    decodes_inside(stack, found);
}

/// v14: the instruction pointer of `op = CODE[pc]; if ... end`.
fn v14_pointer(stat: &'static Stat) -> Option<&'static ast::Local> {
    let [
        first,
        Stat {
            kind: StatKind::If(..),
            ..
        },
        ..,
    ] = endless(stat)?
    else {
        return None;
    };
    let (StatKind::Local(_, values) | StatKind::Assign(_, values)) = &first.kind else {
        return None;
    };
    let [value] = &values[..] else {
        return None;
    };
    fetches(first).then(|| fetch(value.get()))?
}

/// The statement that gives a function a name.
fn binding(function: &'static Function, stats: &[(&'static Stat, usize)]) -> Option<&'static Stat> {
    let is_it = |node: Node| {
        let found = node.unwrap().function();
        found.is_some_and(|found| std::ptr::eq(found, function))
    };
    let mut stats = stats.iter().rev().map(|(stat, _)| *stat);
    stats.find(|stat| match &stat.kind {
        StatKind::Local(vars, values) => values
            .iter()
            .take(vars.len())
            .any(|value| is_it(value.get())),
        StatKind::Assign(vars, values) => vars
            .iter()
            .zip(values)
            .any(|(var, value)| var.get().local().is_some() && is_it(value.get())),
        StatKind::LocalFunction(_, node) => is_it(node),
        _ => false,
    })
}

/// v14: the interpreter is the function that declares the instruction
/// pointer, and its maker the next one around it with parameters.
fn register_v14(
    stack: &[&'static Function],
    stats: &[(&'static Stat, usize)],
    pointer: &ast::Local,
    found: &mut Vec<Found>,
) {
    let picked = (1..stack.len()).rev().find_map(|at| {
        let vm = stack[at];
        if vm
            .own_locals()
            .iter()
            .all(|local| local.name != pointer.name)
        {
            return None;
        }
        let maker = stack[..at]
            .iter()
            .rfind(|function| !function.args.is_empty())?;
        Some((*maker, vm, binding(vm, stats)?))
    });
    let Some((maker, vm, stat)) = picked else {
        return;
    };
    let at = (stat.at.end_line, stat.at.end_col);
    if found.iter().any(|other| other.at == at) {
        return;
    }
    let (proto_index, upvalues_index) = v14_parameters(maker);
    found.push(Found {
        at,
        kind: Maker::Assigned,
        maker: Some(maker),
        vm,
        chain: Vec::new(),
        curried: false,
        proto_index,
        upvalues_index,
    });
}

/// As `maker_parameters`, for v14: the prototype can come first.
fn v14_parameters(maker: &'static Function) -> (usize, usize) {
    let args = &maker.args;
    let position = |decl: Decl| args.iter().position(|arg| arg.decl == decl);
    let mut used = vec![false; args.len()];
    let mut itself = vec![0; args.len()];
    let mut constant = vec![0; args.len()];
    ast::visit_function(maker, &mut |node| {
        if let Any::Expr(expr) = node {
            if let Some(at) = expr.local().and_then(|local| position(local.decl)) {
                used[at] = true;
            }
            if let Kind::Index(object, key) = &expr.kind
                && let Some(local) = object.unwrap().local()
                && let Some(at) = position(local.decl)
            {
                match &key.unwrap().kind {
                    Kind::Num(_) => constant[at] += 4,
                    Kind::Index(inner, _)
                        if inner.unwrap().local().map(|inner| inner.decl) == Some(local.decl) =>
                    {
                        itself[at] += 8;
                    }
                    _ => {}
                }
            }
        }
        true
    });
    // Of repeated names only the last is visible.
    let visible =
        || (0..args.len()).filter(|&at| args[at + 1..].iter().all(|arg| arg.name != args[at].name));
    let first = std::cmp::Reverse;
    let proto = visible()
        .max_by_key(|&at| (itself[at] + constant[at], constant[at], first(at)))
        .unwrap_or(0);
    let upvalues = visible()
        .filter(|&at| at != proto)
        .max_by_key(|&at| (used[at], constant[at], first(at)))
        .unwrap_or(proto);
    (proto, upvalues)
}

/// v14: what a maker reads from around it. The harness numbers the names in
/// the order of their places in the source, as text; it counts the variables
/// of the functions inside too.
fn closed_over(maker: &'static Function) -> Vec<(Decl, String)> {
    let own: HashSet<Decl> = maker.own_locals().iter().map(|local| local.decl).collect();
    let mut found = std::collections::BTreeMap::new();
    ast::visit_function(maker, &mut |node| {
        if let Any::Expr(expr) = node
            && let Some(local) = expr.local()
            && !own.contains(&local.decl)
        {
            found.insert(local.at.to_string(), local);
        }
        true
    });
    let is_unique = |name: &Name| found.values().filter(|local| local.name == *name).count() == 1;
    let unique = found.values().filter(|local| is_unique(&local.name));
    (1..)
        .zip(unique)
        .map(|(number, local)| (local.decl, format!("__venv{number}")))
        .collect()
}

struct Scan {
    v14: bool,
    stack: Vec<&'static Function>,
    stats: Vec<(&'static Stat, usize)>,
    dispatchers: Vec<&'static Stat>,
    found: Vec<Found>,
}

impl Scan {
    fn stat(&mut self, stat: &'static Stat) {
        self.stats.push((stat, self.stack.len()));
        if self.v14 {
            if let Some(pointer) = v14_pointer(stat) {
                self.dispatchers.push(stat);
                register_v14(&self.stack, &self.stats, pointer, &mut self.found);
            }
        } else if is_dispatcher(stat) {
            self.dispatchers.push(stat);
            register(&self.stack, &self.stats, &mut self.found);
        }
        self.children(Any::Stat(stat));
        self.stats.pop();
    }

    fn children(&mut self, node: Any) {
        // The direct children only: statements and functions need the stacks.
        let mut first = true;
        ast::visit(node, &mut |child| {
            if std::mem::take(&mut first) {
                return true;
            }
            match child {
                Any::Stat(stat) => {
                    self.stat(stat);
                    false
                }
                Any::Expr(expr) => match expr.function() {
                    Some(function) => {
                        self.stack.push(function);
                        for stat in &function.body {
                            self.stat(stat);
                        }
                        self.stack.pop();
                        false
                    }
                    None => true,
                },
            }
        });
    }
}

/// The positions of the prototype and of the upvalue list among a maker's
/// parameters. The prototype is the one indexed through itself, `P[P[k]]`,
/// perhaps by another name; the upvalue list is the first other one in use.
fn maker_parameters(maker: &'static Function) -> (usize, usize) {
    let args = &maker.args;
    // Of repeated names only the last is visible.
    let visible: Vec<usize> = (0..args.len())
        .filter(|&at| args[at + 1..].iter().all(|arg| arg.name != args[at].name))
        .collect();
    let position = |decl: Decl| args.iter().position(|arg| arg.decl == decl);

    let mut aliases: Map<Decl, Decl> = Map::default();
    ast::visit_function(maker, &mut |node| {
        if let Any::Stat(Stat {
            kind: StatKind::Local(vars, values),
            ..
        }) = node
        {
            for (var, value) in vars.iter().zip(values) {
                if let Some(source) = value.get().local()
                    && (position(source.decl).is_some() || aliases.contains_key(&source.decl))
                {
                    aliases.insert(var.decl, source.decl);
                }
            }
        }
        true
    });
    let resolve = |mut decl: Decl| {
        for _ in 0..10 {
            match aliases.get(&decl) {
                Some(source) if position(decl).is_none() => decl = *source,
                _ => break,
            }
        }
        decl
    };

    let mut used = Set::default();
    let mut itself = vec![0; args.len()];
    let mut aliased = vec![0; args.len()];
    let mut constant = vec![0; args.len()];
    ast::visit_function(maker, &mut |node| {
        let Any::Expr(expr) = node else {
            return true;
        };
        match expr.kind {
            Kind::Local(local) => {
                used.insert(local.decl);
            }
            Kind::Index(object, key) => {
                if let Some(local) = object.local() {
                    let source = resolve(local.decl);
                    let count = |own: &mut Vec<u32>, other: Option<&mut Vec<u32>>| {
                        if let Some(at) = position(local.decl) {
                            own[at] += 1;
                        } else if let Some(at) = position(source) {
                            other.unwrap_or(own)[at] += 1;
                        }
                    };
                    match key.kind {
                        Kind::Index(inner, _)
                            if inner.local().is_some_and(|other| other.decl == local.decl) =>
                        {
                            count(&mut itself, Some(&mut aliased));
                        }
                        Kind::Num(_) => count(&mut constant, None),
                        _ => {}
                    }
                }
            }
            _ => {}
        }
        true
    });

    let candidates: Vec<_> = visible.iter().copied().filter(|&at| at > 0).collect();
    // The first of the best, as `max` in the reference engine.
    let best = |score: &dyn Fn(usize) -> (u32, bool)| {
        candidates
            .iter()
            .copied()
            .fold(None, |best, at| match best {
                Some(best) if score(best) >= score(at) => Some(best),
                _ => Some(at),
            })
    };
    let mut proto = best(&|at| (itself[at], at == 1)).unwrap_or(1);
    if itself.get(proto).is_none_or(|count| *count == 0) {
        let by_alias = candidates
            .iter()
            .copied()
            .max_by_key(|&at| (aliased[at], at));
        proto = match by_alias {
            Some(at) if aliased[at] > 0 => at,
            _ => best(&|at| (constant[at], false))
                .filter(|&at| constant[at] > 0)
                .unwrap_or(1),
        };
    }
    let upvalues = visible
        .iter()
        .copied()
        .find(|&at| at != 0 && at != proto && used.contains(&args[at].decl))
        .unwrap_or(if proto + 1 >= args.len() && proto > 1 {
            proto - 1
        } else {
            proto + 1
        });
    (proto, upvalues)
}

// ---- state variables

/// The loop stack `K = {..., [x] = K}` with the values saved in it, and the
/// list of open upvalues.
fn state_variables(
    vm: &'static Function,
    inner: &'static Function,
    dispatch: &HashSet<usize>,
) -> (Map<Decl, Special>, Option<(Decl, Key)>) {
    let own: HashSet<Decl> = [vm, inner]
        .iter()
        .flat_map(|function| function.own_locals())
        .map(|local| local.decl)
        .collect();
    let mut top: HashSet<Decl> = HashSet::new();
    for function in [vm, inner] {
        top.extend(function.args.iter().map(|arg| arg.decl));
        for stat in &function.body {
            if !dispatch.contains(&address(stat))
                && let StatKind::Local(vars, _) = &stat.kind
            {
                top.extend(vars.iter().map(|var| var.decl));
            }
        }
    }

    let mut aliases: HashMap<Decl, HashSet<Decl>> = HashMap::new();
    let mut iterated = HashSet::new();
    let mut cleared = HashSet::new();
    let mut tables = Vec::new();
    let mut copies = Vec::new();
    ast::visit_function(vm, &mut |node| {
        let Any::Stat(stat) = node else {
            return true;
        };
        match &stat.kind {
            StatKind::Assign(vars, values) => {
                for (var, value) in vars.iter().zip(values) {
                    let (var, value) = (var.get(), value.get());
                    match (&var.kind, &value.kind) {
                        (Kind::Local(var), Kind::Local(value)) => {
                            aliases.entry(var.decl).or_default().insert(value.decl);
                        }
                        (Kind::Local(var), Kind::Table(items)) if own.contains(&var.decl) => {
                            tables.push((var.decl, items));
                        }
                        (Kind::Index(object, _), Kind::Nil) => {
                            cleared.extend(object.local().map(|local| local.decl));
                        }
                        _ => {}
                    }
                }
            }
            StatKind::Local(vars, values) => {
                for (var, value) in vars.iter().zip(values) {
                    if let Some(value) = value.get().local() {
                        aliases.entry(var.decl).or_default().insert(value.decl);
                        if own.contains(&value.decl) {
                            copies.push((var.decl, value.decl));
                        }
                    }
                }
            }
            StatKind::ForIn(_, values, _) => {
                let over = match &values[..] {
                    [only] => Some(only),
                    [_, second, ..] => Some(second),
                    [] => None,
                };
                iterated.extend(over.and_then(|node| node.local()).map(|local| local.decl));
            }
            _ => {}
        }
        true
    });

    let mut special = Map::default();
    let mut stack = None;
    for (decl, items) in tables {
        let mut link = None;
        let mut saved = Vec::new();
        for item in items {
            let Some(value) = item.value().local() else {
                continue;
            };
            let is_itself = value.decl == decl
                || aliases
                    .get(&value.decl)
                    .is_some_and(|of| of.len() == 1 && of.contains(&decl));
            match item {
                Item::General(key, _) if is_itself => link = constant_key(key),
                _ => saved.push(value),
            }
        }
        if let Some(link) = link {
            stack = Some((decl, link));
            for local in saved {
                special.insert(local.decl, Special::Pseudo(Rc::clone(&local.name)));
            }
        }
    }
    let candidates: HashSet<_> = iterated.intersection(&cleared).copied().collect();
    let sources = copies
        .iter()
        .filter(|(copy, _)| candidates.contains(copy))
        .map(|(_, source)| source);
    for decl in sources.chain(&candidates) {
        if top.contains(decl) {
            special.entry(*decl).or_insert(Special::Sink);
        }
    }
    (special, stack)
}

/// The key of `[x] = value`, if it is a constant.
pub fn constant_key(node: Node) -> Option<Key> {
    Some(match &node.unwrap().kind {
        Kind::Num(value) => Key::number(*value),
        Kind::Str(text) => Key::Str(Rc::clone(text)),
        Kind::Bool(value) => Key::Bool(*value),
        Kind::Unary(UnOp::Minus, value) => match value.kind {
            Kind::Num(value) => Key::number(-value),
            _ => return None,
        },
        _ => return None,
    })
}

// ---- models

/// The protected call around the dispatch loops, `local ... = pcall(function()
/// ... end)`: where it is, the function it runs, and whether it is nested.
fn protected(
    vm: &'static Function,
    dispatch: &HashSet<usize>,
) -> Option<(usize, &'static Function, bool)> {
    let has_loop = |function: &'static Function| {
        let mut found = false;
        ast::visit_function(function, &mut |node| {
            if let Any::Stat(stat) = node {
                found |= dispatch.contains(&address(stat));
            }
            !found
        });
        found
    };
    vm.body.iter().enumerate().find_map(|(at, stat)| {
        let StatKind::Local(_, values) = &stat.kind else {
            return None;
        };
        let [value] = &values[..] else {
            return None;
        };
        let mut node = value.get();
        let mut nested = false;
        while let Kind::Call { args, .. } = &node.kind {
            node = args.first()?;
            if let Some(function) = node.function()
                && has_loop(function)
            {
                return Some((at, function, nested));
            }
            nested = true;
        }
        None
    })
}

fn model(
    found: Found,
    root: &'static [Stat],
    loops: &[&'static Stat],
    source: &Rc<SourceFile>,
    v14: bool,
) -> Model {
    let vm = found.vm;
    let mut inside = HashSet::new();
    ast::visit_function(vm, &mut |node| {
        if let Any::Stat(stat) = node
            && loops.iter().any(|other| std::ptr::eq(*other, stat))
        {
            inside.insert(address(stat));
        }
        true
    });
    let call = protected(vm, &inside);
    let inner = call.map_or(vm, |(_, inner, _)| inner);
    let (prologue, results, post) = match call {
        Some((at, ..)) => {
            let StatKind::Local(vars, _) = &vm.body[at].kind else {
                unreachable!("the protected call initializes locals")
            };
            (&vm.body[..at], vars.clone(), Some(&vm.body[at + 1..]))
        }
        None => (&[][..], Vec::new(), None),
    };
    let (special, loop_stack) = state_variables(vm, inner, &inside);
    Model {
        tag: format!("{}@{},{}", source.key, found.at.0, found.at.1),
        kind: found.kind,
        maker: found.maker,
        vm,
        inner,
        dispatch: inside,
        prologue,
        results,
        post,
        nested: call.is_some_and(|(_, _, nested)| nested),
        special,
        loop_stack,
        proto_index: found.proto_index,
        upvalues_index: found.upvalues_index,
        outer: if v14 {
            Vec::new()
        } else {
            outer_locals(root, vm)
        },
        closed_over: match found.maker {
            Some(maker) if v14 => closed_over(maker),
            _ => Vec::new(),
        },
        v14,
        chain: found.chain,
        curried: found.curried,
        jit: None,
        source: Rc::clone(source),
        cache: Cache::default(),
    }
}

/// The variables of the functions around `target`.
fn outer_locals(root: &'static [Stat], target: &'static Function) -> Vec<(Decl, Name)> {
    let inside = |outer: Loc| {
        (outer.line, outer.col) <= (target.at.line, target.at.col)
            && (target.at.end_line, target.at.end_col) <= (outer.end_line, outer.end_col)
    };
    let mut found = Vec::new();
    for stat in root {
        ast::visit(Any::Stat(stat), &mut |node| match node {
            Any::Stat(_) => true,
            Any::Expr(expr) => {
                let Some(function) = expr.function() else {
                    return inside(expr.at);
                };
                if std::ptr::eq(function, target) || !inside(function.at) {
                    return false;
                }
                let locals = function.own_locals().iter();
                found.extend(locals.map(|local| (local.decl, Rc::clone(&local.name))));
                true
            }
        });
    }
    found
}

/// Functions in table constructors, by key. A file can have several such
/// tables: the one with most functions comes first.
fn constructor_functions(root: &'static [Stat]) -> Map<Key, &'static Function> {
    let mut tables = Vec::new();
    for stat in root {
        ast::visit(Any::Stat(stat), &mut |node| {
            if let Any::Expr(Expr {
                kind: Kind::Table(items),
                ..
            }) = node
            {
                let functions = items
                    .iter()
                    .filter(|item| item.value().function().is_some());
                let count = functions.count();
                if count > 0 {
                    tables.push((count, items));
                }
            }
            true
        });
    }
    tables.sort_by_key(|(count, _)| std::cmp::Reverse(*count));
    let mut found = Map::default();
    for (rank, (_, items)) in (0..).zip(tables) {
        let mut position = 0;
        for item in items {
            let key = match item {
                Item::List(_) => {
                    position += 1;
                    let start = if rank == 0 { 0 } else { 100_000 * (rank + 1) };
                    Some(Key::Int(start + position))
                }
                Item::Record(name, _) => Some(Key::Str(Rc::clone(name))),
                Item::General(key, _) => match &key.kind {
                    Kind::Num(value) => Some(Key::number(*value)),
                    Kind::Str(text) => Some(Key::Str(Rc::clone(text))),
                    _ => None,
                },
            };
            if let (Some(key), Some(function)) = (key, item.value().function()) {
                found.entry(key).or_insert(function);
            }
        }
    }
    found
}

/// Functions that are assigned by index: `A[60] = function ...`.
fn assigned_functions(root: &'static [Stat]) -> Map<(Rc<[u8]>, Key), &'static Function> {
    let mut found = Map::default();
    for stat in root {
        ast::visit(Any::Stat(stat), &mut |node| {
            if let Any::Stat(Stat {
                kind: StatKind::Assign(vars, values),
                ..
            }) = node
            {
                for (var, value) in vars.iter().zip(values) {
                    if let Some(function) = value.get().unwrap().function()
                        && let Kind::Index(object, key) = var.get().kind
                        && let Some(table) = object.unwrap().local()
                        && let Kind::Num(_) | Kind::Str(_) = key.unwrap().kind
                        && let Some(key) = constant_key(key)
                    {
                        let name = table.name.chars().map(|c| c as u8).collect();
                        found.entry((name, key)).or_insert(function);
                    }
                }
            }
            true
        });
    }
    found
}

/// The models of one VM source file.
pub fn analyze(
    key: String,
    bytes: Vec<u8>,
    root: &'static [Stat],
    v14: bool,
) -> Vec<&'static Model> {
    let source = Rc::new(SourceFile {
        key,
        text: Source::new(bytes),
        functions: constructor_functions(root),
        assigned: assigned_functions(root),
        makers: RefCell::default(),
        nested: RefCell::default(),
    });
    let mut scan = Scan {
        v14,
        stack: Vec::new(),
        stats: Vec::new(),
        dispatchers: Vec::new(),
        found: Vec::new(),
    };
    for stat in root {
        scan.stat(stat);
    }
    let Scan {
        dispatchers, found, ..
    } = scan;
    let mut models: Vec<_> = found
        .into_iter()
        .map(|found| model(found, root, &dispatchers, &source, v14))
        .collect();
    for (key, function) in &source.functions {
        if let Some((proto, inner)) = jit_parts(function) {
            let name = match key {
                Key::Str(text) => text.iter().copied().map(char::from).collect(),
                Key::Int(value) => value.to_string(),
                _ => continue,
            };
            let tag = format!("{}@jit:{name}", source.key);
            models.extend(jit_model(tag, Some(function), proto, inner, &source));
        }
    }
    let models: Vec<&'static Model> = models
        .into_iter()
        .map(|model| &*Box::leak(Box::new(model)))
        .collect();
    let makers = models
        .iter()
        .filter_map(|model| Some((address(model.maker?), *model)));
    source.makers.replace(makers.collect());
    models
}

// ---- LPH_JIT

/// LPH_JIT functions are methods of the VM object, `function(g, upvalues, P)
/// local W = P[P[k]]; return function(...) ... while c do ... end end end`:
/// the position of the prototype, and the inner function.
fn jit_parts(function: &'static Function) -> Option<(usize, &'static Function)> {
    let [first, _] = &function.body[..] else {
        return None;
    };
    let StatKind::Local(_, values) = &first.kind else {
        return None;
    };
    let inner = returned(function)?.function()?;
    let [value] = &values[..] else {
        return None;
    };
    let Kind::Index(object, key) = value.get().kind else {
        return None;
    };
    let Kind::Index(object2, _) = key.kind else {
        return None;
    };
    let decl = object.local()?.decl;
    if object2.local()?.decl != decl {
        return None;
    }
    let proto = function.args.iter().rposition(|arg| arg.decl == decl)?;
    let has_loop = inner
        .body
        .iter()
        .any(|stat| matches!(stat.kind, StatKind::While(..)));
    has_loop.then_some((proto, inner))
}

/// The state variable that an `if pc <= K` compares.
fn compared(stat: &Stat) -> Option<Decl> {
    match stat.kind {
        StatKind::If(
            Expr {
                kind: Kind::Binary(_, left, _),
                ..
            },
            ..,
        ) => Some(left.local()?.decl),
        _ => None,
    }
}

/// An LPH_JIT function as an interpreter with one mode: a pass of its loop is
/// an instruction, and its parameters and locals are registers.
fn jit_model(
    tag: String,
    maker: Option<&'static Function>,
    proto: usize,
    inner: &'static Function,
    source: &Rc<SourceFile>,
) -> Option<Model> {
    let at = inner
        .body
        .iter()
        .position(|stat| matches!(stat.kind, StatKind::While(..)))?;
    let StatKind::While(condition, body) = &inner.body[at].kind else {
        return None;
    };
    let pc = body
        .iter()
        .find(|stat| !matches!(&stat.kind, StatKind::Local(_, values) if values.is_empty()))
        .and_then(compared)?;

    let mut assigned = HashSet::new();
    let mut stack = None;
    let params: Vec<_> = inner.args.iter().map(|arg| arg.decl).collect();
    let locals: Vec<_> = inner.body[..at]
        .iter()
        .filter_map(|stat| match &stat.kind {
            StatKind::Local(vars, _) => Some(vars),
            _ => None,
        })
        .flatten()
        .map(|var| var.decl)
        .collect();
    ast::visit(Any::Stat(&inner.body[at]), &mut |node| {
        match node {
            Any::Stat(stat) => match &stat.kind {
                StatKind::Assign(vars, _) => {
                    let vars = vars.iter().filter_map(|var| var.get().local());
                    assigned.extend(vars.map(|var| var.decl));
                }
                StatKind::Compound(_, var, _) => {
                    assigned.extend(var.local().map(|var| var.decl));
                }
                _ => {}
            },
            Any::Expr(expr) => {
                if let Kind::Table(items) = &expr.kind {
                    for item in items {
                        if let Some(local) = item.value().local()
                            && locals.contains(&local.decl)
                        {
                            stack = Some(local.decl);
                        }
                    }
                }
            }
        }
        true
    });

    let condition = condition.local().map(|local| local.decl);
    let candidates: HashSet<_> = params.iter().chain(&locals).copied().collect();
    let live = jit_live(&inner.body[at], pc, &candidates);
    let mut special = Map::default();
    if let Some(stack) = stack {
        special.insert(stack, Special::JitStack);
    }
    for decl in params.iter().chain(&locals) {
        if *decl != pc
            && Some(*decl) != condition
            && !special.contains_key(decl)
            && live.contains(decl)
        {
            let number = special.len() as i64 + 1;
            special.insert(*decl, Special::Reg(number));
        }
    }
    Some(Model {
        tag,
        kind: Maker::Assigned,
        maker,
        vm: inner,
        inner,
        dispatch: HashSet::from([address(&inner.body[at])]),
        prologue: &[],
        results: Vec::new(),
        post: None,
        nested: false,
        special,
        loop_stack: None,
        proto_index: proto,
        upvalues_index: 1,
        chain: Vec::new(),
        outer: Vec::new(),
        closed_over: Vec::new(),
        v14: false,
        curried: false,
        jit: Some(Jit {
            pc,
            condition,
            at,
            assigned,
            params,
            locals,
        }),
        source: Rc::clone(source),
        cache: Cache::default(),
    })
}

/// Variables that some pass of the loop reads before it assigns them, or that
/// a function made inside reads.
struct Live<'a> {
    candidates: &'a HashSet<Decl>,
    live: HashSet<Decl>,
}

impl Live<'_> {
    fn expr(&mut self, node: Node, done: &HashSet<Decl>) {
        ast::visit(Any::Expr(node), &mut |node| {
            let Any::Expr(expr) = node else {
                return true;
            };
            if let Some(local) = expr.local()
                && self.candidates.contains(&local.decl)
                && !done.contains(&local.decl)
            {
                self.live.insert(local.decl);
            }
            if let Some(function) = expr.function() {
                ast::visit_function(function, &mut |node| {
                    if let Any::Expr(expr) = node
                        && let Some(local) = expr.local()
                        && self.candidates.contains(&local.decl)
                    {
                        self.live.insert(local.decl);
                    }
                    true
                });
            }
            true
        });
    }

    fn block(&mut self, stats: &'static [Stat], done: &HashSet<Decl>) -> HashSet<Decl> {
        let mut done = done.clone();
        for stat in stats {
            done = self.stat(stat, done);
        }
        done
    }

    fn stat(&mut self, stat: &'static Stat, mut done: HashSet<Decl>) -> HashSet<Decl> {
        match &stat.kind {
            StatKind::Local(_, values) => {
                ast::read(values)
                    .iter()
                    .for_each(|value| self.expr(value, &done));
            }
            StatKind::Assign(vars, values) => {
                let vars = ast::read(vars);
                ast::read(values)
                    .iter()
                    .for_each(|value| self.expr(value, &done));
                for var in vars.iter().filter(|var| var.local().is_none()) {
                    self.expr(var, &done);
                }
                done.extend(
                    vars.iter()
                        .filter_map(|var| var.local())
                        .map(|var| var.decl),
                );
            }
            StatKind::Compound(_, var, value) => {
                self.expr(var, &done);
                self.expr(value, &done);
            }
            StatKind::If(condition, body, other) => {
                self.expr(condition, &done);
                let then = self.block(body, &done);
                let other = match other {
                    Some(other) => self.stat(other, done),
                    None => done,
                };
                done = then.intersection(&other).copied().collect();
            }
            StatKind::While(condition, body) | StatKind::Repeat(condition, body) => {
                self.expr(condition, &done);
                self.block(body, &done);
            }
            StatKind::For(_, header, body) => {
                for value in header.iter().flatten() {
                    self.expr(value, &done);
                }
                self.block(body, &done);
            }
            StatKind::ForIn(_, values, body) => {
                values.iter().for_each(|value| self.expr(value, &done));
                self.block(body, &done);
            }
            StatKind::Block(body) => done = self.block(body, &done),
            StatKind::Return(values) | StatKind::Other(_, values) => {
                values.iter().for_each(|value| self.expr(value, &done));
            }
            StatKind::Expr(value) | StatKind::LocalFunction(_, value) => self.expr(value, &done),
            StatKind::Break | StatKind::Continue => {}
        }
        done
    }

    /// The code of every state, below the `if pc <= K` tree.
    fn leaves(&mut self, stats: &'static [Stat], pc: Decl, done: &HashSet<Decl>) {
        if let [stat] = stats
            && compared(stat) == Some(pc)
            && let StatKind::If(_, body, other) = &stat.kind
        {
            self.leaves(body, pc, done);
            match other {
                Some(Stat {
                    kind: StatKind::Block(body),
                    ..
                }) => self.leaves(body, pc, done),
                Some(other) => self.leaves(std::slice::from_ref(*other), pc, done),
                None => {}
            }
        } else {
            self.block(stats, done);
        }
    }
}

fn jit_live(stat: &'static Stat, pc: Decl, candidates: &HashSet<Decl>) -> HashSet<Decl> {
    let StatKind::While(condition, body) = &stat.kind else {
        return HashSet::new();
    };
    let mut live = Live {
        candidates,
        live: HashSet::new(),
    };
    let none = HashSet::new();
    let at = body
        .iter()
        .position(|stat| compared(stat) == Some(pc))
        .unwrap_or(body.len());
    let done = live.block(&body[..at], &none);
    if let Some(stat) = body.get(at) {
        live.leaves(std::slice::from_ref(stat), pc, &done);
        live.block(&body[at + 1..], &none);
    }
    live.expr(condition, &none);
    live.live
}

/// The interpreter that a capture's tag names, if its source is known.
pub fn no_source<T>(tag: &str) -> Run<T> {
    unsupported(format!(
        "no source for VM {tag} (a loadstring'd chunk that was not saved?)"
    ))
}
