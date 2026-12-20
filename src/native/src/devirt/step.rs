//! Runs single instructions of an interpreter: every path through one, and the
//! states they lead to.

use super::ast::{self, Any, Decl, Kind, Node as Ast, Stat, StatKind};
use super::code::{Node, Outcome, Path, State, Stmt, build_tree, identity};
use super::facts::{CARRIED, Fact, Var};
use super::lifter::{Lifter, Overlay, jit_bottom};
use super::model::{self, Jit, Model, Special};
use super::value::*;
use crate::lower::{Name, Op};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;

/// Where an LPH_JIT function starts: its prologue is an instruction too.
const ENTRY: i64 = -(1 << 40);
/// Registers for carried locals that hold what a register held before.
const HOMES: i64 = 820_000;
const MAX_PATHS: usize = 64;
/// How many instructions without a trace in the script may stand before the
/// one that decrypts the code after a test of Luraph's.
const MAX_PRELUDE: usize = 8;

/// A dispatch loop: `if mode == n then while true do ... end end`.
struct Dispatch {
    /// The statement of the interpreter function that holds it.
    at: usize,
    condition: Option<Ast>,
    stat: &'static Stat,
    /// What follows it inside the `if`.
    rest: &'static [Stat],
}

impl Dispatch {
    fn body(&self) -> &'static [Stat] {
        ast::blocks(self.stat).unwrap_or_default()
    }
}

pub struct Stepper<'p, 'f> {
    pub lf: Lifter<'p, 'f>,
    model: &'static Model,
    /// The interpreter's scope after its prologue.
    scope: Rc<Scope>,
    /// The variables of that scope and of those around it at the start.
    saved: Vec<(Rc<Scope>, Map<Decl, Val>)>,
    loops: Vec<Dispatch>,
    /// Statements before the first loop, inside its `if`.
    setup: &'static [Stat],
    pc: Decl,
    mode: Option<Decl>,
    /// What the condition of the first loop tests: the mode, or a value of the
    /// function's own that selects its loops.
    first_mode: Option<Decl>,
    selector: Option<Key>,
    /// Locals that every instruction sets, or that the state holds anyway.
    fixed: HashSet<Decl>,
    stack_pointers: HashSet<Decl>,

    /// Locals that keep a value between instructions: it is part of the state.
    pub carried: BTreeSet<Decl>,
    /// Such locals for values of registers: each has a register of its own.
    pub registers: Vec<(Decl, i64)>,
    /// What those registers hold at the start.
    pub initial: BTreeMap<i64, Val>,
    /// The last instruction showed that another local is one of them.
    pub found_carried: bool,
    /// There were too many states with their values.
    pub ignore_carried: bool,
    last_written: HashMap<Decl, Val>,
    read_first: HashSet<Decl>,
    written: HashSet<Decl>,
    not_carried: HashSet<Decl>,
}

/// The expression that a local of `body` is declared with or last assigned.
fn source_of(body: &'static [Stat], decl: Decl) -> Option<Ast> {
    body.iter().rev().find_map(|stat| {
        let (at, values) = match &stat.kind {
            StatKind::Local(vars, values) => {
                (vars.iter().position(|var| var.decl == decl)?, values)
            }
            StatKind::Assign(vars, values) => {
                let is_it = |var: &Ast| var.local().is_some_and(|var| var.decl == decl);
                (ast::read(vars).iter().position(is_it)?, values)
            }
            _ => return None,
        };
        Some(values.get(at)?.get())
    })
}

/// A local of the prologue with the same value on every entry: the
/// environment, library functions, constants, tables of the dump.
fn is_fixed(value: &Val) -> bool {
    match value {
        Val::Table(table) => table.tid.is_some(),
        Val::List(list) => list.tail.is_none() && list.items.borrow().is_empty(),
        Val::Env
        | Val::Builtin(_)
        | Val::Native(_)
        | Val::Func(_)
        | Val::Ups(_)
        | Val::Boxed(_)
        | Val::Frame(_) => true,
        value => value.is_plain(),
    }
}

/// Whether the state can hold this value for the next instruction.
fn can_carry(value: &Val) -> bool {
    match value {
        Val::Expr(expr) => matches!(
            **expr,
            Expr::Reg(_) | Expr::Pseudo(..) | Expr::Global(_) | Expr::Const(_) | Expr::Opaque(..)
        ),
        Val::Regs | Val::Env | Val::Table(_) | Val::Builtin(_) | Val::Native(_) | Val::Buf(_) => {
            true
        }
        value => value.is_plain(),
    }
}

fn is_register(value: &Val) -> bool {
    value.sym().is_some_and(|expr| expr.reg().is_some())
}

/// The result of a call that the walk could not run.
fn is_unknown_result(value: &Val) -> bool {
    value
        .sym()
        .is_some_and(|expr| matches!(**expr, Expr::TempVal(..)))
}

/// What a register holds when the instruction starts.
fn before(n: i64) -> Val {
    Val::expr(Expr::Reg(Reg {
        n,
        version: 0,
        unsigned: false,
    }))
}

impl<'p, 'f> Stepper<'p, 'f> {
    pub fn new(mut lf: Lifter<'p, 'f>) -> Run<Self> {
        let scope = lf.initial_scope()?;
        let model = lf.model;
        let mut stepper = Self {
            lf,
            model,
            scope,
            saved: Vec::new(),
            loops: Vec::new(),
            setup: &[],
            pc: 0,
            mode: None,
            first_mode: None,
            selector: None,
            fixed: HashSet::new(),
            stack_pointers: HashSet::new(),
            carried: BTreeSet::new(),
            registers: Vec::new(),
            initial: BTreeMap::new(),
            found_carried: false,
            ignore_carried: false,
            last_written: HashMap::new(),
            read_first: HashSet::new(),
            written: HashSet::new(),
            not_carried: HashSet::new(),
        };
        match &model.jit {
            Some(jit) => stepper.prepare_jit(jit)?,
            None => stepper.prepare()?,
        }
        Ok(stepper)
    }

    fn prepare(&mut self) -> Run<()> {
        let model = self.model;
        self.find_loops();
        let Some(pointer) = self
            .loops
            .first()
            .and_then(|first| model::pointer(first.stat))
        else {
            return unsupported("no dispatch loops in the VM function");
        };
        self.pc = pointer.decl;
        for dispatch in &self.loops {
            if let Some(ast::Expr {
                kind: Kind::Binary(_, left, right),
                ..
            }) = dispatch.condition
                && let Some(mode) = left.local().or_else(|| right.local())
            {
                self.first_mode.get_or_insert(mode.decl);
                self.mode = Some(mode.decl);
            }
        }
        self.find_register_file();
        self.clear_varargs();

        self.fixed.insert(self.pc);
        self.fixed.extend(self.mode);
        if let Some((stack, _)) = &model.loop_stack {
            self.fixed.insert(*stack);
        }
        for stat in self
            .loops
            .iter()
            .flat_map(|dispatch| dispatch.body().iter().take(2))
        {
            match &stat.kind {
                StatKind::Local(vars, _) => self.fixed.extend(vars.iter().map(|var| var.decl)),
                StatKind::Assign(vars, _) => {
                    let vars = vars.iter().filter_map(|var| var.get().local());
                    self.fixed.extend(vars.map(|var| var.decl));
                }
                _ => {}
            }
        }
        let locals = model.cache.loop_locals.get_or_init(|| self.loop_locals());
        self.fixed.extend(locals);
        self.find_stack_pointers()?;
        if !model.cache.restored.replace(true) {
            self.strip_restores();
        }
        if let Some(first) = self.first_mode.filter(|first| Some(*first) != self.mode) {
            let value = self.scope.get(first).filter(Val::is_plain);
            self.selector = value.as_ref().and_then(identity);
        }
        Ok(())
    }

    fn find_loops(&mut self) {
        let model = self.model;
        let body = &model.inner.body;
        let place = |stats: &'static [Stat]| stats.iter().position(|stat| model.is_dispatch(stat));
        for (at, stat) in body.iter().enumerate() {
            let StatKind::If(condition, then, _) = &stat.kind else {
                continue;
            };
            let Some(place) = place(then) else {
                continue;
            };
            if self.loops.is_empty() {
                self.setup = &then[..place];
            }
            let condition = condition
                .local()
                .and_then(|local| source_of(&body[..at], local.decl))
                .unwrap_or(condition);
            self.loops.push(Dispatch {
                at,
                condition: Some(condition),
                stat: &then[place],
                rest: &then[place + 1..],
            });
        }
        if self.loops.is_empty()
            && let Some(at) = place(body)
        {
            self.loops.push(Dispatch {
                at,
                condition: None,
                stat: &body[at],
                rest: &[],
            });
        }
    }

    /// Visits everything inside the dispatch loops.
    fn visit_loops(&self, mut action: impl FnMut(Any)) {
        for dispatch in &self.loops {
            ast::visit(Any::Stat(dispatch.stat), &mut |node| {
                action(node);
                true
            });
        }
    }

    fn loop_locals(&self) -> HashSet<Decl> {
        let mut found = HashSet::new();
        self.visit_loops(|node| {
            if let Any::Stat(Stat {
                kind: StatKind::Local(vars, _),
                ..
            }) = node
            {
                found.extend(vars.iter().map(|var| var.decl));
            }
        });
        found
    }

    /// Some builds create the register file with a function of the VM's own,
    /// which the walk leaves as a call: it is the result whose items the
    /// handlers call and store.
    fn find_register_file(&self) {
        let candidates: Vec<Decl> = {
            let vars = self.scope.vars.borrow();
            let unknown = vars.iter().filter(|(_, value)| is_unknown_result(value));
            unknown.map(|(decl, _)| *decl).collect()
        };
        if candidates.is_empty() {
            return;
        }
        let object = |node: Ast| match node.kind {
            Kind::Index(object, _) => object.local().map(|local| local.decl),
            _ => None,
        };
        let copied = |values: &ast::Slots| {
            let values = ast::read(values).into_iter();
            values
                .filter_map(|value| value.local())
                .map(|local| local.decl)
                .collect::<Vec<_>>()
        };
        let mut called = HashSet::new();
        let mut stored = HashSet::new();
        self.visit_loops(|node| match node {
            Any::Expr(expr) => {
                if let Kind::Call { func, .. } = expr.kind {
                    called.extend(object(func));
                }
            }
            Any::Stat(stat) => match &stat.kind {
                StatKind::Assign(vars, values) => {
                    stored.extend(ast::read(vars).into_iter().filter_map(object));
                    stored.extend(copied(values));
                }
                StatKind::Compound(_, var, _) => stored.extend(object(var)),
                StatKind::Local(_, values) => stored.extend(copied(values)),
                _ => {}
            },
        });
        let mut hits = candidates
            .iter()
            .filter(|decl| called.contains(decl) && stored.contains(decl));
        if let (Some(decl), None) = (hits.next(), hits.next()) {
            self.scope.declare(*decl, Val::Regs);
        }
    }

    /// `local w, W = S[59](...)`: a function of the VM's own splits the
    /// arguments. The walk starts with none: position 0 and an empty table.
    fn clear_varargs(&self) {
        for stat in self.model.prologue {
            if let StatKind::Local(vars, values) = &stat.kind
                && let ([position, table], [value]) = (&vars[..], &values[..])
                && let Kind::Call { args, .. } = &value.get().kind
                && let [
                    ast::Expr {
                        kind: Kind::Varargs,
                        ..
                    },
                ] = &args[..]
            {
                let empty = Val::Table(Table::empty());
                for (local, value) in [(position, Val::Num(0.0)), (table, empty)] {
                    if self
                        .scope
                        .own(local.decl)
                        .as_ref()
                        .is_some_and(is_unknown_result)
                    {
                        self.scope.declare(local.decl, value);
                    }
                }
            }
        }
    }

    /// Locals of the prologue that the handlers index the register file with,
    /// `R[M]`: only these can be a stack pointer.
    fn find_stack_pointers(&mut self) -> Run<()> {
        let pairs = self.model.cache.indexed.get_or_init(|| {
            let mut pairs = Vec::new();
            self.visit_loops(|node| {
                if let Any::Expr(ast::Expr {
                    kind: Kind::Index(object, key),
                    ..
                }) = node
                    && let (Some(object), Some(key)) = (object.local(), key.local())
                {
                    pairs.push((object.decl, key.decl));
                }
            });
            pairs
        });
        let (_, inner) = self.enter(None, true)?;
        for (object, key) in pairs {
            let holds_registers = matches!(inner.get(*object), Some(Val::Regs));
            if holds_registers && inner.own(*key).is_some() {
                self.stack_pointers.insert(*key);
            }
        }
        Ok(())
    }

    /// Luraph wraps handlers in `local l = I; ... I = l` where nothing else
    /// reads `l`. Without the save and the restore, `I` is no longer taken for
    /// a local that keeps its value between instructions.
    fn strip_restores(&self) {
        let mut empty = HashSet::new();
        for stat in &self.model.inner.body[..self.loops[0].at] {
            if let StatKind::Local(vars, values) = &stat.kind
                && values.is_empty()
            {
                empty.extend(vars.iter().map(|var| var.decl));
            }
        }
        let nil: Ast = Box::leak(Box::new(ast::Expr {
            at: ast::Loc::default(),
            kind: Kind::Nil,
        }));
        for dispatch in &self.loops {
            let visit = |action: &mut dyn FnMut(Any)| {
                ast::visit(Any::Stat(dispatch.stat), &mut |node| {
                    action(node);
                    true
                });
            };
            let decl = |node: Ast| node.local().map(|local| local.decl);
            let mut saved: Map<Decl, Decl> = Map::default();
            visit(&mut |node| {
                if let Any::Stat(Stat {
                    kind: StatKind::Local(vars, values),
                    ..
                }) = node
                {
                    for (var, value) in vars.iter().zip(values) {
                        if let Some(source) = decl(value.get())
                            && source != var.decl
                            && empty.contains(&source)
                        {
                            saved.insert(var.decl, source);
                        }
                    }
                }
            });
            if saved.is_empty() {
                continue;
            }
            let mut reads: Map<Decl, i64> = Map::default();
            visit(&mut |node| match node {
                Any::Expr(expr) => {
                    if let Some(local) = decl(expr).filter(|local| saved.contains_key(local)) {
                        *reads.entry(local).or_default() += 1;
                    }
                }
                Any::Stat(Stat {
                    kind: StatKind::Assign(vars, values),
                    ..
                }) => {
                    for (var, value) in vars.iter().zip(values) {
                        if let Some(local) = decl(value.get())
                            && saved.get(&local).copied() == decl(var.get())
                            && saved.contains_key(&local)
                        {
                            // The restore itself.
                            *reads.entry(local).or_default() -= 1;
                        }
                    }
                }
                Any::Stat(_) => {}
            });
            saved.retain(|local, source| {
                reads.get(local) == Some(&0)
                    && !self.stack_pointers.contains(source)
                    && !self.fixed.contains(source)
            });
            visit(&mut |node| {
                let Any::Stat(stat) = node else {
                    return;
                };
                match &stat.kind {
                    StatKind::Local(vars, values) => {
                        for (var, value) in vars.iter().zip(values) {
                            if saved.contains_key(&var.decl) && decl(value.get()).is_some() {
                                value.set(nil);
                            }
                        }
                    }
                    StatKind::Assign(vars, values) => {
                        for (var, value) in vars.iter().zip(values) {
                            let local = decl(value.get());
                            let source = local.and_then(|local| saved.get(&local)).copied();
                            if source.is_some() && source == decl(var.get()) {
                                var.set(value.get());
                            }
                        }
                    }
                    _ => {}
                }
            });
        }
    }

    // ---- states

    /// The scopes at the top of the interpreter function, before its first
    /// loop, with the variables that the state holds. `select` tells whether
    /// the variable that the first loop tests is the mode too.
    fn enter(&mut self, state: Option<&State>, select: bool) -> Run<(Rc<Scope>, Rc<Scope>)> {
        let model = self.model;
        let outer = self.scope.duplicate();
        if let Some(state) = state
            && let Some(first) = self.first_mode.filter(|_| select)
            && outer.holder(first).is_some()
        {
            // Not where it is declared: that may be a scope that all runs share.
            outer.declare(first, state.mode.clone());
        }
        let inner = Scope::new(Some(&outer));
        inner.varargs.replace(outer.varargs());
        self.lf.scope = Rc::clone(&inner);
        self.lf.in_prologue = true;
        self.lf
            .block(&model.inner.body[..self.loops[0].at], &inner)?;
        self.lf.block(self.setup, &inner)?;
        self.lf.in_prologue = false;
        {
            let mut vars = inner.vars.borrow_mut();
            for (decl, value) in &*outer.vars.borrow() {
                vars.entry(*decl).or_insert_with(|| value.clone());
            }
        }
        if let Some(state) = state {
            inner.set(self.pc, state.pc.clone());
            if let Some(mode) = self.mode {
                inner.set(mode, state.mode.clone());
            }
            if let Some((stack, _)) = &model.loop_stack {
                inner.set(*stack, state.loops.clone());
            }
            for (decl, value) in &state.carried {
                inner.declare(*decl, value.clone());
            }
            for (decl, reg) in &self.registers {
                inner.declare(*decl, before(*reg));
            }
        }
        Ok((outer, inner))
    }

    /// The state before the first instruction. Forgets what earlier walks of
    /// the function decoded.
    pub fn initial(&mut self) -> Run<State> {
        if self.model.jit.is_some() {
            return Ok(State {
                mode: Val::Num(0.0),
                pc: Val::int(ENTRY),
                loops: Val::Table(jit_bottom()),
                jumps: Vec::new(),
                packs: Vec::new(),
                carried: Vec::new(),
            });
        }
        if self.saved.is_empty() {
            let mut scope = Some(Rc::clone(&self.scope));
            while let Some(own) = scope {
                scope = own.parent.clone();
                let vars = own.vars.borrow().clone();
                self.saved.push((own, vars));
            }
        } else {
            for (scope, vars) in &self.saved {
                scope.vars.replace(vars.clone());
            }
            self.lf.decoded = Overlay::default();
            self.lf.writes = None;
        }
        let overlaid = self.lf.overlaid;
        self.lf.restart(BTreeMap::new(), BTreeMap::new());
        self.lf.overlaid = overlaid;
        let (_, inner) = self.enter(None, true)?;
        for (decl, reg) in &self.registers {
            let value = inner.own(*decl).unwrap_or(Val::Nil);
            if value.is_plain() {
                self.initial.insert(*reg, value);
            }
        }
        let carried = self.carried_values(&inner);
        if let Some(base) = self.stack_pointer(&carried) {
            self.lf.stack_base = Some(base);
            let Self {
                lf,
                initial,
                registers,
                ..
            } = self;
            registers.retain(|(_, reg)| {
                let known = initial.get(reg).is_some_and(|value| !value.is_nil());
                if known {
                    lf.jump_regs.insert(*reg);
                    lf.selectors.insert(*reg);
                } else {
                    lf.carriers.remove(reg);
                }
                known
            });
        }
        let is_state =
            |reg: &i64| self.lf.carriers.contains(reg) && self.lf.jump_regs.contains(reg);
        let jumps = self.initial.iter();
        let jumps = jumps.filter(|(reg, value)| is_state(reg) && !value.is_nil());
        Ok(State {
            jumps: jumps.map(|(reg, value)| (*reg, value.clone())).collect(),
            packs: Vec::new(),
            carried,
            ..self.position(&inner)
        })
    }

    /// The variables of the state machine itself.
    fn position(&self, scope: &Scope) -> State {
        let read = |decl: Decl| scope.get(decl).unwrap_or(Val::Nil);
        State {
            mode: self.mode.map_or(Val::Num(0.0), read),
            pc: read(self.pc),
            loops: match &self.model.loop_stack {
                Some((stack, _)) => read(*stack),
                None => Val::Nil,
            },
            jumps: Vec::new(),
            packs: Vec::new(),
            carried: Vec::new(),
        }
    }

    /// The values of the carried locals. One that a state cannot hold is left
    /// out: the next instruction sees nil.
    fn carried_values(&mut self, scope: &Scope) -> Vec<(Decl, Val)> {
        let mut values = Vec::new();
        for (home, decl) in (HOMES..).zip(&self.carried) {
            let value = scope.own(*decl).unwrap_or(Val::Nil);
            if can_carry(&value) {
                values.push((*decl, self.lf.settle(value, home)));
            }
        }
        values
    }

    /// The stack pointer's value among the carried locals.
    pub fn stack_pointer(&self, carried: &[(Decl, Val)]) -> Option<i64> {
        carried
            .iter()
            .filter(|(decl, _)| self.stack_pointers.contains(decl))
            .find_map(|(_, value)| value.as_int())
    }

    // ---- one run

    fn select(&mut self, scope: &Rc<Scope>) -> Run<Option<usize>> {
        for at in 0..self.loops.len() {
            let Some(condition) = self.loops[at].condition else {
                return Ok(Some(at));
            };
            let condition = self.lf.eval(condition, scope)?;
            if self.lf.truth(&condition)? {
                return Ok(Some(at));
            }
        }
        Ok(None)
    }

    /// The scopes for an instruction, and the loop that runs it.
    fn dispatch(&mut self, state: &State) -> Run<(Rc<Scope>, Rc<Scope>, usize)> {
        let cache = &self.model.cache;
        let key = (identity(&state.mode), self.selector.clone());
        let keeps = cache.keeps.borrow().contains(&key);
        let (mut outer, mut inner) = self.enter(Some(state), !keeps)?;
        inner.log.replace(Some(Log::default()));
        let known = cache.loops.borrow().get(&key).copied();
        let mut found = match known {
            Some(at) => Some(at),
            None => self.select(&inner)?,
        };
        if found.is_none() && !keeps && self.first_mode != self.mode {
            // The conditions test two variables, `if C == 9` and `elseif A ==
            // 95`, and the first is the function's own: it is not the mode.
            (outer, inner) = self.enter(Some(state), false)?;
            inner.log.replace(Some(Log::default()));
            found = self.select(&inner)?;
            if found.is_some() {
                cache.keeps.borrow_mut().insert(key.clone());
            }
        }
        let Some(at) = found else {
            let mode = val_text(&state.mode);
            return unsupported(format!("mode {mode} selects no dispatch loop"));
        };
        if known.is_none() && !state.mode.is_sym() {
            cache.loops.borrow_mut().insert(key, at);
        }
        Ok((outer, inner, at))
    }

    /// The interpreter left its loop: the code after it.
    fn leave(&mut self, at: usize, inner: &Rc<Scope>) -> Run<()> {
        let Dispatch { at, rest, .. } = self.loops[at];
        self.lf.block(rest, &Scope::new(Some(inner)))?;
        self.lf.block(&self.model.inner.body[at + 1..], inner)
    }

    /// The results of the function, once its protected part returned `values`.
    fn results(&mut self, outer: &Rc<Scope>, inner: &Scope, values: Multi) -> Run<Multi> {
        let Some(post) = self.model.post else {
            return Ok(values);
        };
        if let Some(log) = &*inner.log.borrow() {
            let own = inner.vars.borrow();
            for (decl, value) in &mut *outer.vars.borrow_mut() {
                if log.written.contains(decl)
                    && let Some(new) = own.get(decl)
                {
                    *value = new.clone();
                }
            }
        }
        let scope = Scope::new(Some(outer));
        match &self.model.results[..] {
            [only] if self.model.nested => {
                let mut items = vec![Val::Bool(true)];
                items.extend(values.items);
                let list = List::new(items, values.tail, None);
                scope.declare(only.decl, Val::List(list));
            }
            [ok, rest @ ..] => {
                scope.declare(ok.decl, Val::Bool(true));
                for (local, value) in rest.iter().zip(values.adjust(rest.len())) {
                    scope.declare(local.decl, value);
                }
            }
            [] => {}
        }
        match self.lf.block(post, &scope) {
            Ok(()) => Ok(Multi::default()),
            Err(Stop::Return(values)) => Ok(values),
            Err(stop) => Err(stop),
        }
    }

    fn run(&mut self, state: &State) -> Run<Outcome> {
        let (outer, inner, at) = self.dispatch(state)?;
        let body = self.loops[at].body();
        let mut result = self.lf.block(body, &Scope::new(Some(&inner)));
        if let Err(Stop::Break) = result {
            result = match self.leave(at, &inner) {
                Ok(()) => Err(Stop::Return(Multi::default())),
                result => result,
            };
        }
        let returned = match result {
            Ok(()) | Err(Stop::Continue | Stop::Yield) => None,
            Err(Stop::Return(values)) => {
                let values = self.results(&outer, &inner, values)?;
                Some(self.lf.arguments(values)?)
            }
            Err(stop) => return Err(stop),
        };
        let log = inner.log.take().unwrap_or_default();
        self.note_access(&inner, &log);
        if let Some(values) = returned {
            return Ok(Outcome::Return(values));
        }

        for (decl, reg) in self.registers.clone() {
            if !log.written.contains(&decl) {
                continue;
            }
            let value = inner.own(decl).unwrap_or(Val::Nil);
            let source = value.sym().and_then(|expr| expr.copied_reg());
            if source == Some(reg) {
                continue;
            }
            let value = self.lf.value_of(value)?;
            self.lf.assign(super::value::reg(reg), value);
            if let Some(source) = source
                && self.lf.jump_regs.contains(&reg)
                && !self.lf.jumps.contains_key(&reg)
                && let Some(known) = self.lf.facts.get(&Var::Reg(source)).and_then(Fact::int)
            {
                self.lf.jumps.insert(reg, Val::int(known));
            }
        }
        let carried = self.carried_values(&inner);
        Ok(Outcome::Next(Rc::new(State {
            jumps: self.known_jumps(&carried),
            packs: self.lf.state_packs(),
            carried,
            ..self.position(&inner)
        })))
    }

    /// The known registers for the next state. Reading one makes it an
    /// ordinary value of the script, unless it is a selector or on the stack.
    fn known_jumps(&self, carried: &[(Decl, Val)]) -> Vec<(i64, Val)> {
        let lf = &self.lf;
        let stack = lf.stack_base.filter(|_| !carried.is_empty()).map(|base| {
            let pointers = carried
                .iter()
                .filter(|(decl, _)| self.stack_pointers.contains(decl));
            let top = pointers.filter_map(|(_, value)| value.as_int()).max();
            (base, top.unwrap_or(-1))
        });
        let keep = |reg: i64, value: &Val| {
            if lf.selectors.contains(&reg) || matches!(value, Val::Table(_)) {
                return true;
            }
            let read = lf.jumps_read.contains(&reg);
            match stack {
                Some((base, top)) => reg <= top && (!read || reg > base),
                None => !read,
            }
        };
        lf.jumps
            .iter()
            .filter(|(reg, value)| keep(**reg, value))
            .map(|(reg, value)| (*reg, value.clone()))
            .collect()
    }

    /// Finds locals that keep a value between instructions: those that some
    /// handler reads before it writes them, and some handler writes.
    fn note_access(&mut self, scope: &Scope, log: &Log) {
        if self.ignore_carried {
            return;
        }
        let value = |decl: &Decl| scope.own(*decl).unwrap_or(Val::Nil);
        let has_register =
            |registers: &[(Decl, i64)], decl: &Decl| registers.iter().any(|(own, _)| own == decl);
        for decl in &log.written {
            if !has_register(&self.registers, decl) {
                self.last_written.insert(*decl, value(decl));
            }
        }
        self.read_first.extend(&log.read_first);
        self.written.extend(&log.written);
        let mut kept: Vec<Decl> = self
            .read_first
            .intersection(&self.written)
            .filter(|decl| {
                !self.carried.contains(decl)
                    && !self.not_carried.contains(decl)
                    && !self.fixed.contains(decl)
                    && !has_register(&self.registers, decl)
            })
            .copied()
            .collect();
        kept.sort_unstable();
        for decl in &kept {
            if self.stack_pointers.contains(decl) {
                if self.lf.special.contains_key(decl) || value(decl).as_int().is_none() {
                    self.not_carried.insert(*decl);
                } else {
                    self.carried.insert(*decl);
                    self.found_carried = true;
                }
            }
        }
        let mut carried = self.carried.iter();
        let stack =
            self.lf.stack_base.is_some() || carried.any(|decl| self.stack_pointers.contains(decl));
        for decl in kept {
            if self.stack_pointers.contains(&decl) {
                continue;
            }
            let now = value(&decl);
            if !stack && self.last_written.get(&decl).is_some_and(is_register) {
                self.add_register(decl);
            } else if can_carry(&now) && !matches!(now, Val::Bool(_) | Val::Num(_)) {
                // Other values change from one instruction to the next: there
                // would be no end of states.
                self.carried.insert(decl);
                self.found_carried = true;
            }
        }
        if !stack {
            for decl in self.carried.clone() {
                let source = self.last_written.get(&decl).and_then(Val::sym);
                let source = source.and_then(|expr| expr.reg());
                if source.is_some_and(|source| !self.lf.carriers.contains(&source)) {
                    self.carried.remove(&decl);
                    self.add_register(decl);
                }
            }
        }
    }

    fn add_register(&mut self, decl: Decl) {
        let last = self.registers.iter().map(|(_, reg)| *reg).max();
        let reg = last.unwrap_or(CARRIED) + 1;
        self.registers.push((decl, reg));
        self.lf.carriers.insert(reg);
        self.found_carried = true;
    }

    // ---- all paths

    /// All paths of the instruction at `state`. An instruction that only
    /// decodes the code around it runs again, as the interpreter does.
    pub fn step(&mut self, state: &Rc<State>, prefix: &str) -> Run<Node> {
        let mut state = Rc::clone(state);
        for _ in 0..8 {
            let mut paths = Vec::new();
            let mut writes = None;
            let mut todo = vec![Vec::new()];
            while let Some(decisions) = todo.pop() {
                let known = decisions.len();
                let outcome = self.run_path(&state, decisions, prefix)?;
                if paths.len() > MAX_PATHS {
                    return unsupported("too many paths in one instruction");
                }
                let branches = std::mem::take(&mut self.lf.branches);
                let taken: Vec<_> = branches.iter().map(|branch| branch.taken).collect();
                for at in known..taken.len() {
                    let mut other = taken[..=at].to_vec();
                    other[at] = !other[at];
                    todo.push(other);
                }
                if paths.is_empty() {
                    writes = self.lf.writes.take();
                }
                paths.push(Path {
                    branches,
                    out: std::mem::take(&mut self.lf.out),
                    outcome,
                });
            }
            if let Some(writes) = writes {
                self.commit(writes);
            }
            if let [
                Path {
                    out,
                    outcome: Outcome::Next(next),
                    ..
                },
            ] = &paths[..]
                && out.is_empty()
                && self.lf.mutated
                && next.pc.same(&state.pc)
            {
                state = Rc::clone(next);
                continue;
            }
            let mut node = build_tree(paths, 0, 0);
            if self.model.jit.is_some() {
                counted_loop(&mut node, &mut self.lf);
            }
            return Ok(node);
        }
        unsupported("instruction keeps re-decoding itself")
    }

    /// The code that the code from `state` on starts with decrypting, if it
    /// does. None if it is encrypted itself.
    pub fn decrypts(&mut self, state: &Rc<State>) -> Option<Map<(i64, Key), Val>> {
        let children = self.lf.children.len();
        let captured = self.lf.captured.clone();
        let mut state = Rc::clone(state);
        let mut found = Some(Map::default());
        for _ in 0..MAX_PRELUDE {
            let Ok(outcome) = self.run_path(&state, Vec::new(), "") else {
                found = None;
                break;
            };
            let writes = self.lf.writes.take().unwrap_or_default();
            let branches = std::mem::take(&mut self.lf.branches);
            let out = std::mem::take(&mut self.lf.out);
            let pc = identity(&state.pc);
            let mut code = Map::default();
            for (slot, value) in &writes.slots {
                let table = self.lf.dump.table(slot.0);
                if Some(&slot.1) != pc.as_ref()
                    && table.is_some_and(|table| self.lf.arrays.contains(&table.id))
                {
                    code.insert(slot.clone(), value.clone());
                }
            }
            let is_silent = |stmt: &Stmt| matches!(stmt, Stmt::Assign { jump: true, .. });
            let goes_on = code.is_empty() && branches.is_empty() && out.iter().all(is_silent);
            found = Some(code);
            if !goes_on {
                break;
            }
            let Outcome::Next(next) = outcome else {
                break;
            };
            if next.pc.same(&state.pc) {
                self.commit(writes);
            }
            state = next;
        }
        self.lf.children.truncate(children);
        self.lf.captured = captured;
        found
    }

    fn run_path(&mut self, state: &State, decisions: Vec<bool>, prefix: &str) -> Run<Outcome> {
        let jumps = state.jumps.iter().cloned().collect();
        let packs = state.packs.iter().cloned().collect();
        self.lf.restart(jumps, packs);
        self.lf.temp_prefix = prefix.to_owned();
        self.lf.decisions = decisions;
        let result = match &self.model.jit {
            Some(jit) => self.run_jit(jit, state),
            None => self.run(state),
        };
        match result {
            Err(Stop::Crash) => Ok(Outcome::Crash),
            result => result,
        }
    }

    /// What the first path wrote into the code holds from here on: the other
    /// paths decode the same.
    fn commit(&mut self, writes: Overlay) {
        let lf = &mut self.lf;
        for ((table, key), value) in writes.slots {
            let is_code = lf
                .dump
                .table(table)
                .is_some_and(|table| lf.arrays.contains(&table.id));
            if !is_code && let (Key::Int(key), Val::Num(number)) = (&key, &value) {
                lf.dump.write_number(table, *key, *number);
            }
            if !is_code || !value.is_sym() {
                lf.decoded.slots.insert((table, key), value);
            }
        }
        for ((buf, offset), byte) in writes.bytes {
            lf.dump.write_byte(buf, offset, byte);
            lf.decoded.bytes.insert((buf, offset), byte);
        }
    }

    // ---- LPH_JIT

    fn prepare_jit(&mut self, jit: &'static Jit) -> Run<()> {
        self.pc = jit.pc;
        if let Some(super::value::Jit::Proto { upvalues, .. }) = &self.lf.proto.jit {
            let upvalues = upvalues.iter();
            let special = upvalues.map(|(decl, index)| (*decl, Special::Upval(*index)));
            self.lf.special.extend(special);
        }
        let inner = self.enter_jit(jit, None, false)?;
        for decl in &jit.locals {
            if !jit.assigned.contains(decl) && inner.own(*decl).is_none_or(|value| is_fixed(&value))
            {
                self.lf.special.remove(decl);
            }
        }
        self.lf.out.clear();
        Ok(())
    }

    /// Runs the prologue of an LPH_JIT function: once for its code, `entry`,
    /// and before every other instruction for the values it leaves.
    fn enter_jit(
        &mut self,
        jit: &'static Jit,
        state: Option<&State>,
        entry: bool,
    ) -> Run<Rc<Scope>> {
        let function = self.model.inner;
        let inner = Scope::new(Some(&self.scope.duplicate()));
        self.lf.in_prologue = !entry;
        self.lf.jit_stack = Some(jit_bottom());
        for (index, decl) in (1..).zip(&jit.params) {
            let value = Val::expr(Expr::Vararg(index));
            inner.declare(*decl, value.clone());
            if let Some(special) = self.lf.special.get(decl).cloned() {
                self.lf.write_special(&special, value)?;
            }
        }
        if function.vararg {
            let rest = Tail::Vararg(jit.params.len() as i64 + 1);
            inner.varargs.replace(Some(Multi::tail(rest)));
        }
        self.lf.scope = Rc::clone(&inner);
        self.lf.block(&function.body[..jit.at], &inner)?;
        self.lf.in_prologue = false;
        if let Some(state) = state {
            if let Val::Table(stack) = &state.loops {
                self.lf.jit_stack = Some(Rc::clone(stack));
            }
            if !entry {
                inner.set(self.pc, state.pc.clone());
            }
        }
        Ok(inner)
    }

    fn run_jit(&mut self, jit: &'static Jit, state: &State) -> Run<Outcome> {
        let function = self.model.inner;
        let entry = state.pc.as_int() == Some(ENTRY);
        let inner = self.enter_jit(jit, Some(state), entry)?;
        let mut result = Ok(());
        if !entry {
            self.lf.out.clear();
            let body = ast::blocks(&function.body[jit.at]).unwrap_or_default();
            let ended = match self.lf.block(body, &Scope::new(Some(&inner))) {
                Ok(()) | Err(Stop::Continue) => match jit.condition {
                    Some(condition) => {
                        let value = inner.get(condition).unwrap_or(Val::Nil);
                        if value.is_sym() {
                            return unsupported("symbolic LPH_JIT loop condition");
                        }
                        !value.truthy()
                    }
                    None => false,
                },
                Err(Stop::Break) => true,
                Err(stop) => {
                    result = Err(stop);
                    false
                }
            };
            if ended {
                result = self.lf.block(&function.body[jit.at + 1..], &inner);
                if result.is_ok() {
                    result = Err(Stop::Return(Multi::default()));
                }
            }
        }
        match result {
            Ok(()) => {}
            Err(Stop::Return(values)) => return Ok(Outcome::Return(self.lf.arguments(values)?)),
            Err(stop) => return Err(stop),
        }
        let jumps = self.lf.jumps.iter();
        let jumps = jumps.filter(|(reg, _)| !self.lf.jumps_read.contains(reg));
        Ok(Outcome::Next(Rc::new(State {
            mode: Val::Num(0.0),
            pc: inner.get(self.pc).unwrap_or(Val::Nil),
            loops: self.lf.jit_stack.clone().map_or(Val::Nil, Val::Table),
            jumps: jumps.map(|(reg, value)| (*reg, value.clone())).collect(),
            packs: self.lf.state_packs(),
            carried: Vec::new(),
        })))
    }
}

fn pseudo(expr: &Expr) -> Option<(&Name, i64)> {
    match expr {
        Expr::Pseudo(name, depth) => Some((name, *depth)),
        _ => None,
    }
}

/// One direction of a numeric for's test: the counter, the limit, and the
/// register that gets the counter.
struct Direction {
    count: E,
    limit: E,
    variable: Option<i64>,
}

/// `if limit <= count + step then count = count + step; var = count + step ...
/// else count = count + step end`, the assignment of the counter perhaps
/// before the test.
fn direction(node: &Node, op: Op, step: &Expr) -> Option<Direction> {
    let Expr::Bin(compare, sum, limit) = &**node.condition.as_ref()? else {
        return None;
    };
    let Expr::Bin(Op::Add, count, by) = &**sum else {
        return None;
    };
    let (_, depth) = pseudo(step)?;
    if *compare != op
        || pseudo(by) != pseudo(step)
        || pseudo(count)?.1 != depth
        || pseudo(limit)?.1 != depth
    {
        return None;
    }
    let (then, other) = (node.then.as_ref()?, node.other.as_ref()?);
    if then.condition.is_some() || other.condition.is_some() {
        return None;
    }
    let text = expr_text(sum);
    let target = |stmt: &Stmt| match stmt {
        Stmt::Assign { target, value, .. } if expr_text(value) == text => Some(Rc::clone(target)),
        _ => None,
    };
    let counts = |stmt: &Stmt| target(stmt).is_some_and(|target| pseudo(&target) == pseudo(count));
    let last = match (&node.stmts[..], &then.stmts[..], &other.stmts[..]) {
        ([first], [], []) if counts(first) => None,
        ([first], [last], []) if counts(first) => Some(last),
        ([], [first], [only]) if counts(first) && counts(only) => None,
        ([], [first, last], [only]) if counts(first) && counts(only) => Some(last),
        _ => return None,
    };
    let variable = match last {
        Some(last) => Some(target(last)?.reg()?),
        None => None,
    };
    Some(Direction {
        count: Rc::clone(count),
        limit: Rc::clone(limit),
        variable,
    })
}

/// Gives the header of an LPH_JIT numeric for the shape that the interpreter's
/// own handler has: `c = c + s; if s <= 0 then (if c >= l ...) else (if c <= l
/// ...)`.
fn counted_loop(node: &mut Node, lf: &mut Lifter<'_, '_>) {
    let Some(Expr::Bin(Op::Le, step, zero)) = node.condition.as_deref() else {
        return;
    };
    let is_zero = zero.constant().and_then(Val::num) == Some(0.0);
    let (Some(then), Some(other)) = (&node.then, &node.other) else {
        return;
    };
    if !node.stmts.is_empty() || !is_zero || pseudo(step).is_none() {
        return;
    }
    let step = Rc::clone(step);
    let (Some(down), Some(up)) = (
        direction(then, Op::Ge, &step),
        direction(other, Op::Le, &step),
    ) else {
        return;
    };
    if pseudo(&down.count) != pseudo(&up.count)
        || pseudo(&down.limit) != pseudo(&up.limit)
        || down.variable != up.variable
    {
        return;
    }
    let Direction {
        count,
        limit,
        variable,
    } = up;
    let variable = variable.unwrap_or_else(|| lf.new_scratch());
    let next = bin(Op::Add, Rc::clone(&count), step);
    node.stmts = vec![Stmt::assign(Rc::clone(&count), next)];
    for (side, op) in [(&mut node.then, Op::Ge), (&mut node.other, Op::Le)] {
        let Some(side) = side else {
            continue;
        };
        side.stmts.clear();
        side.condition = Some(bin(op, Rc::clone(&count), Rc::clone(&limit)));
        if let Some(body) = &mut side.then {
            body.stmts = vec![Stmt::assign(reg(variable), Rc::clone(&count))];
        }
        if let Some(exit) = &mut side.other {
            exit.stmts.clear();
        }
    }
}
