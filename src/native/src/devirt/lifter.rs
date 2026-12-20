//! Steps the instructions of one prototype: the state of the symbolic
//! registers, the code that runs emit, and how VM values become expressions.

use super::ast::{self, Any, Decl, Function, Kind};
use super::code::{Branch, FrameCall, Place, Stmt};
use super::dump::Dump;
use super::facts::{Fact, Facts, Var};
use super::model::{Capture, Maker, Model, Special, address};
use super::shared::{self, AllEffects, Effects, Holds, Known, Notes, Slot};
use super::value::*;
use crate::lower::{Name, Op, UnOp, Up};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;

/// Registers for values that need one while an instruction runs.
pub const SCRATCH: i64 = 900_000;
/// Copies of registers that an instruction overwrites before it reads them.
const SAVED: i64 = 810_001;
/// Tables for local arrays kept in a range of registers, by its start.
pub const ARRAYS: i64 = 1_000_000;

/// Writes into the arrays and buffers of the dump. Luraph decrypts code in
/// place, in layers, so decryptors on different paths must not see each
/// other's effects.
#[derive(Debug, Default)]
pub struct Overlay {
    /// By the table's number in the dump.
    pub slots: Map<(i64, Key), Val>,
    pub bytes: Map<(u32, usize), u8>,
}

/// What every function of the script shares: the known globals.
pub struct Globals {
    values: Map<Bytes, Val>,
    libraries: Map<u32, Name>,
}

impl Globals {
    pub fn new() -> Self {
        let mut values = Map::default();
        let mut libraries = Map::default();
        for library in ["bit32", "string", "table", "math", "buffer", "utf8"] {
            let table = Table::empty();
            for name in super::builtins::FUNCTIONS {
                if let Some((of, field)) = name.split_once('.')
                    && of == library
                {
                    table.set(text_key(field), Val::Builtin(name.into()));
                }
            }
            libraries.insert(table.id, library.into());
            values.insert(library.as_bytes().into(), Val::Table(table));
        }
        for name in ["select", "unpack", "getfenv", "setfenv", "tonumber"] {
            values.insert(name.as_bytes().into(), Val::Builtin(name.into()));
        }
        Self { values, libraries }
    }
}

pub struct Lifter<'p, 'f> {
    pub dump: &'p Dump<'f>,
    globals: &'p Globals,
    pub model: &'static Model,
    /// The table with the interpreter's state.
    pub state: Val,
    pub proto: Rc<Table>,
    /// The tables of the prototype itself: code and constants.
    pub arrays: Set<u32>,
    /// Captured variables by name, for those the scopes do not have.
    pub fallback: Rc<Capture>,
    pub special: Map<Decl, Special>,
    maker_scope: Rc<Scope>,
    /// Only looks: constants that are not decoded yet do not stop the walk.
    pub walk_only: bool,

    pub children: Vec<Rc<Closure>>,
    /// The upvalues of them that share a variable.
    pub sharing: Map<Var, Vec<Slot>>,
    pub holds: Holds,
    /// What functions did in the last lift.
    pub effects: Rc<AllEffects>,
    /// There while the last pass over the function takes them.
    pub notes: Option<Notes>,
    pub captured: Set<i64>,
    /// Registers used through captured frames, by upvalue.
    pub frame_uses: BTreeSet<(i64, i64)>,
    /// The last number assigned to each register.
    pub constants: Map<i64, f64>,
    /// Registers whose value is part of the state.
    pub jump_regs: Set<i64>,
    pub needed: Set<i64>,
    /// Registers of the script's own flattened control flow.
    pub selectors: Set<i64>,
    pub selectors_changed: bool,
    pub merged: Set<i64>,
    pub computed: Set<i64>,
    pub integers: Set<i64>,
    /// Where the stack of a stack machine starts.
    pub stack_base: Option<i64>,
    pub unstable: HashSet<(i64, Name)>,
    pub killed: HashSet<(i64, Name)>,
    pub reg_arrays: BTreeSet<i64>,
    /// Registers for interpreter locals that hold registers' values.
    pub carriers: Set<i64>,
    scratch: i64,
    pub facts: Rc<Facts>,
    pub known: Known,

    // One run through an instruction.
    pub out: Vec<Stmt>,
    pub temp_prefix: String,
    pub temps: usize,
    /// The instruction changed the code of the prototype.
    pub mutated: bool,
    /// The place that the walk is at.
    pub place: Place,
    /// Tests of values that surely are neither nil nor false, by the place and
    /// the path to the test there: whether they are part of the script.
    pub tests: HashMap<(Place, Vec<bool>), bool>,
    /// Such tests that the walk has to look into, with the side they take.
    pub new_tests: Vec<(Vec<bool>, bool)>,
    pub jumps: BTreeMap<i64, Val>,
    pub first_jumps: BTreeMap<i64, Val>,
    pub jumps_read: Set<i64>,
    versions: Map<i64, u32>,
    defined: Map<(i64, u32), usize>,
    saved: Map<(i64, u32), i64>,
    pub packs: BTreeMap<i64, Rc<List>>,
    copies: Map<i64, Rc<List>>,
    pub packs_read: Set<i64>,
    pub pending_tail: Option<(i64, Tail)>,
    /// Writes of earlier instructions, then of this run.
    pub decoded: Overlay,
    pub writes: Option<Overlay>,
    /// The overlays are in use; before that, writes change the dump.
    pub overlaid: bool,
    pub in_prologue: bool,
    making: bool,
    pub scope: Rc<Scope>,
    pub jit_stack: Option<Rc<Table>>,
    unfolding: HashSet<u32>,
    /// v14: writes to tables that the dump does not have.
    pub unresolved: HashMap<(Option<Key>, Name), Val>,

    // The interpreter.
    pub decisions: Vec<bool>,
    pub branches: Vec<Branch>,
    pub seen: Map<usize, (E, bool)>,
    pub steps: u32,
}

pub fn jit_bottom() -> Rc<Table> {
    let frame = Jit::Frame {
        link: None,
        depth: 0,
    };
    Table::new(None, Some(frame))
}

/// What a prototype runs with.
pub struct Setup {
    pub model: &'static Model,
    pub state: Val,
    pub proto: Rc<Table>,
    /// Upvalues that hold a whole register file of the parent.
    pub frames: Vec<i64>,
    pub capture: Option<Rc<Capture>>,
    pub fallback: Rc<Capture>,
    pub known: Known,
    pub walk_only: bool,
}

impl<'p, 'f> Lifter<'p, 'f> {
    pub fn new(dump: &'p Dump<'f>, globals: &'p Globals, setup: Setup) -> Run<Self> {
        let Setup {
            model,
            state,
            proto,
            frames,
            capture,
            fallback,
            known,
            walk_only,
        } = setup;
        let is_state = |table: &Table| matches!(&state, Val::Table(state) if state.id == table.id);
        let mut arrays: Set<u32> = proto
            .tables()
            .iter()
            .filter(|(_, table)| !is_state(table))
            .map(|(_, table)| table.id)
            .collect();
        if let Some(capture) = &capture
            && model.kind == Maker::Inside
        {
            arrays.extend(capture.iter().filter_map(|(name, value)| match value {
                Val::Table(table) if !is_state(table) && name != "self" && name != "U" => {
                    Some(table.id)
                }
                _ => None,
            }));
        }
        let mut lifter = Self {
            dump,
            globals,
            model,
            state,
            arrays,
            fallback: capture.clone().unwrap_or(fallback),
            special: model.special.clone(),
            maker_scope: Scope::new(None),
            walk_only,
            children: Vec::new(),
            sharing: Map::default(),
            holds: Holds::default(),
            effects: Rc::default(),
            notes: None,
            captured: Set::default(),
            frame_uses: BTreeSet::new(),
            constants: Map::default(),
            jump_regs: Set::default(),
            needed: Set::default(),
            selectors: Set::default(),
            selectors_changed: false,
            merged: Set::default(),
            computed: Set::default(),
            integers: Set::default(),
            stack_base: None,
            unstable: HashSet::new(),
            killed: HashSet::new(),
            reg_arrays: BTreeSet::new(),
            carriers: Set::default(),
            scratch: 0,
            facts: Rc::default(),
            known,
            out: Vec::new(),
            temp_prefix: String::new(),
            temps: 0,
            mutated: false,
            place: Place::default(),
            tests: HashMap::new(),
            new_tests: Vec::new(),
            jumps: BTreeMap::new(),
            first_jumps: BTreeMap::new(),
            jumps_read: Set::default(),
            versions: Map::default(),
            defined: Map::default(),
            saved: Map::default(),
            packs: BTreeMap::new(),
            copies: Map::default(),
            packs_read: Set::default(),
            pending_tail: None,
            decoded: Overlay::default(),
            writes: None,
            overlaid: false,
            in_prologue: false,
            making: false,
            scope: Scope::new(None),
            jit_stack: None,
            unfolding: HashSet::new(),
            unresolved: HashMap::new(),
            decisions: Vec::new(),
            branches: Vec::new(),
            seen: Map::default(),
            steps: 0,
            proto,
        };
        if let Some(Jit::Proto { env, .. }) = &lifter.proto.jit {
            lifter.maker_scope = Rc::clone(env);
        } else {
            lifter.maker_scope = lifter.make(capture.as_deref(), &frames)?;
        }
        Ok(lifter)
    }

    /// Runs the maker for this prototype: the scope of the interpreter it
    /// returns.
    fn make(&mut self, capture: Option<&Capture>, frames: &[i64]) -> Run<Rc<Scope>> {
        let model = self.model;
        let Some(maker) = model.maker else {
            return unsupported("an interpreter without a maker");
        };
        self.making = true;
        let outer = Scope::new(None);
        for (decl, name) in &model.closed_over {
            if let Some(value) = capture.and_then(|capture| capture.get(name)) {
                outer.declare(*decl, value.clone());
            }
        }
        if let Some(capture) = capture
            && !model.outer.is_empty()
        {
            // Variables of the functions around the maker have the values
            // that the real run saw.
            for (decl, name) in &model.outer {
                if let Some(value) = capture.get(&**name).filter(|value| value.is_captured()) {
                    outer.declare(*decl, value.clone());
                }
            }
            for function in &model.chain {
                for stat in &function.body {
                    if matches!(stat.kind, ast::StatKind::Local(..))
                        && let Err(stop) = self.stat(stat, &outer)
                    {
                        if let Stop::Fatal(_) = stop {
                            return Err(stop);
                        }
                        break;
                    }
                }
            }
        }
        let upvalues = Val::Ups(Rc::new(frames.iter().copied().collect()));
        let proto = Val::Table(Rc::clone(&self.proto));
        let args = model.maker_args(&self.state, &proto, &upvalues, capture);
        let function = Func {
            node: maker,
            env: outer,
        };
        let result = self.call_lua(&function, Multi::new(args))?.first();
        self.making = false;
        match result {
            Val::Func(function) if std::ptr::eq(function.node, model.vm) => {
                Ok(Rc::clone(&function.env))
            }
            _ => unsupported("closure maker did not return the VM closure"),
        }
    }

    /// The scope of the interpreter function after its prologue.
    pub fn initial_scope(&mut self) -> Run<Rc<Scope>> {
        self.in_prologue = true;
        let scope = Scope::new(Some(&self.maker_scope));
        scope.varargs.replace(Some(Multi::tail(Tail::Vararg(1))));
        self.scope = Rc::clone(&scope);
        self.restart_interpreter();
        self.block(self.model.prologue, &scope)?;
        self.in_prologue = false;
        Ok(scope)
    }

    pub fn restart_interpreter(&mut self) {
        self.decisions.clear();
        self.branches.clear();
        self.seen.clear();
        self.steps = 0;
    }

    /// Forgets the last run, except what it found out about the prototype.
    pub fn restart(&mut self, jumps: BTreeMap<i64, Val>, packs: BTreeMap<i64, Rc<List>>) {
        self.out.clear();
        self.temps = 0;
        self.mutated = false;
        self.first_jumps = jumps.clone();
        self.jumps = jumps;
        self.jumps_read.clear();
        self.versions.clear();
        self.defined.clear();
        self.saved.clear();
        self.packs = packs;
        self.copies.clear();
        self.packs_read.clear();
        self.overlaid = true;
        self.writes = None;
        self.restart_interpreter();
    }

    /// Whether a test whose result is known only takes that side.
    pub fn decides_test(&mut self, path: &[bool], side: bool) -> bool {
        match self.tests.get(&(self.place.clone(), path.to_vec())) {
            Some(part_of_script) => !part_of_script,
            None => {
                self.new_tests.push((path.to_vec(), side));
                true
            }
        }
    }

    /// The packed lists that nothing read, for the next state.
    pub fn state_packs(&self) -> Vec<(i64, Rc<List>)> {
        self.packs
            .iter()
            .filter(|(reg, list)| {
                (!self.packs_read.contains(reg) || matches!(list.tail, Some(Tail::Vararg(_))))
                    && (self.unstable.is_empty()
                        || !self.unstable.contains(&(**reg, list_shape(list))))
            })
            .map(|(reg, list)| (*reg, Rc::clone(list)))
            .collect()
    }

    pub fn add_child(&mut self, child: &Rc<Closure>) {
        let id = self.children.len();
        child.id.set(id);
        for (slot, upvalue) in child.numbered() {
            if let Some(var) = shared::variable(child, upvalue) {
                self.sharing.entry(var).or_default().push((id, slot));
            }
        }
        let proto = child.proto.table().and_then(|proto| proto.tid);
        let key = proto.and_then(|proto| self.dump.path(proto));
        let key = key.map(|path| (address(child.model.unwrap_or(self.model)), path));
        child.effects.replace(match &key {
            Some(key) => self.effects.get(key).cloned(),
            None => Some(Rc::new(Effects::unknown())),
        });
        child.key.replace(key);
        self.children.push(Rc::clone(child));
    }

    // ---- code

    pub fn new_temp(&mut self) -> Name {
        self.temps += 1;
        format!("{}{}", self.temp_prefix, self.temps).into()
    }

    pub fn new_scratch(&mut self) -> i64 {
        self.scratch += 1;
        SCRATCH + self.scratch
    }

    /// Emits a call: its results.
    pub fn emit_call(&mut self, func: E, args: Args) -> Multi {
        let temp = self.new_temp();
        let func = self.current(&func);
        let items = args.items.iter().map(|arg| self.current(arg)).collect();
        self.out.push(Stmt::Call {
            temp: Rc::clone(&temp),
            func,
            args: Args {
                items,
                tail: args.tail,
            },
            frame: FrameCall::Unknown,
        });
        Multi::tail(Tail::Temp(temp, 1))
    }

    /// The expression with registers that were overwritten since it was made
    /// replaced by copies of their old values.
    fn current(&mut self, expr: &E) -> E {
        if self.versions.is_empty() {
            return Rc::clone(expr);
        }
        match &**expr {
            Expr::Reg(reg) => {
                let now = self.versions.get(&reg.n).copied().unwrap_or_default();
                if reg.version == LATEST || reg.version >= now {
                    return Rc::clone(expr);
                }
                Rc::new(Expr::Reg(Reg {
                    n: self.save(reg.n, reg.version),
                    version: LATEST,
                    unsigned: reg.unsigned,
                }))
            }
            Expr::Index(a, b) => {
                let (x, y) = (self.current(a), self.current(b));
                if Rc::ptr_eq(a, &x) && Rc::ptr_eq(b, &y) {
                    return Rc::clone(expr);
                }
                Rc::new(Expr::Index(x, y))
            }
            Expr::Bin(op, a, b) => {
                let (x, y) = (self.current(a), self.current(b));
                if Rc::ptr_eq(a, &x) && Rc::ptr_eq(b, &y) {
                    return Rc::clone(expr);
                }
                bin(*op, x, y)
            }
            Expr::Un(op, a) => {
                let x = self.current(a);
                if Rc::ptr_eq(a, &x) {
                    return Rc::clone(expr);
                }
                Rc::new(Expr::Un(*op, x))
            }
            _ => Rc::clone(expr),
        }
    }

    /// The register with the value that `reg` had at `version`: copied before
    /// the assignment that replaced it.
    fn save(&mut self, n: i64, version: u32) -> i64 {
        if let Some(copy) = self.saved.get(&(n, version)) {
            return *copy;
        }
        let copy = SAVED + self.saved.len() as i64;
        self.saved.insert((n, version), copy);
        let at = self.defined[&(n, version)];
        self.out.insert(at, Stmt::assign(reg(copy), reg(n)));
        for place in self.defined.values_mut().filter(|place| **place >= at) {
            *place += 1;
        }
        for branch in self.branches.iter_mut().filter(|branch| branch.at >= at) {
            branch.at += 1;
        }
        copy
    }

    /// A value for the next instruction. A register that was overwritten since
    /// it was read keeps its old value in `home`.
    pub fn settle(&mut self, value: Val, home: i64) -> Val {
        let Val::Expr(expr) = &value else {
            return value;
        };
        let Expr::Reg(own) = &**expr else {
            return value;
        };
        let now = self.current(expr);
        let n = match now.reg() {
            Some(n) if n == own.n => n,
            _ => {
                self.assign(reg(home), now);
                home
            }
        };
        Val::expr(Expr::Reg(Reg {
            n,
            version: 0,
            unsigned: own.unsigned && n != home,
        }))
    }

    /// The integer that an expression has here, if it is known.
    pub fn resolve(&self, expr: &Expr) -> Option<i64> {
        self.resolve_before(expr, self.out.len())
    }

    /// A number that holds for the whole run of the function.
    fn fact(&self, var: &Var) -> Option<i64> {
        self.known.get(var)?.num().and_then(whole)
    }

    fn resolve_before(&self, expr: &Expr, end: usize) -> Option<i64> {
        match expr {
            Expr::Const(value) => value.as_int(),
            Expr::Upval(up) => self.fact(&Var::Upval(*up)),
            Expr::Vararg(index) => self.fact(&Var::Vararg(*index)),
            Expr::Reg(reg) if reg.unsigned => {
                let value = self.resolve_before(&super::value::reg(reg.n), end)?;
                Some(value & 0xffff_ffff)
            }
            Expr::Reg(reg) => {
                for at in (0..end).rev() {
                    if let Stmt::Assign { target, value, .. } = &self.out[at]
                        && target.reg() == Some(reg.n)
                    {
                        return self.resolve_before(value, at);
                    }
                }
                if let Some(value) = self.first_jumps.get(&reg.n).and_then(Val::as_int) {
                    return Some(value);
                }
                if self.jump_regs.contains(&reg.n) {
                    return None;
                }
                self.facts.get(&Var::Reg(reg.n)).and_then(Fact::int)
            }
            _ => None,
        }
    }

    pub fn assign(&mut self, target: E, value: E) {
        let value = self.current(&value);
        let Some(reg) = target.reg() else {
            let target = self.current(&target);
            self.out.push(Stmt::assign(target, value));
            return;
        };
        if let Some(old) = self.packs.remove(&reg)
            && !self.packs_read.contains(&reg)
        {
            self.killed.insert((reg, list_shape(&old)));
        }
        self.copies.remove(&reg);
        self.packs_read.remove(&reg);
        if matches!(*value, Expr::Bin(..))
            && let Some((count, tail)) = self.pending_tail.take()
        {
            let list = List::new(Vec::new(), Some(tail), Some(Key::Int(count)));
            self.packs.insert(reg, list);
            return;
        }
        if let Expr::List(list) = &*value {
            self.packs.insert(reg, Rc::clone(list));
            if matches!(list.count, Some(Key::Int(_))) {
                return;
            }
        }
        if let Some(Val::Regs | Val::Native(_) | Val::Table(_)) = self.jumps.get(&reg) {
            self.jumps.remove(&reg);
        }
        let mut number = self.resolve(&value);
        if number.is_some() {
            self.integers.insert(reg);
        }
        if let Expr::Bin(
            Op::Add | Op::Sub | Op::Mul | Op::Div | Op::FloorDiv | Op::Mod | Op::Pow | Op::Concat,
            a,
            b,
        ) = &*value
        {
            self.computed.insert(reg);
            self.computed.extend(a.reg());
            self.computed.extend(b.reg());
        }
        if self.selectors.contains(&reg) && self.jumps_read.contains(&reg) {
            // The script computes with it: not a state of flattened code.
            self.computed.insert(reg);
            self.selectors.remove(&reg);
            self.jump_regs.remove(&reg);
            self.jumps.remove(&reg);
            self.selectors_changed = true;
            number = None;
        }
        let tracked = self.selectors.contains(&reg) || self.jump_regs.contains(&reg);
        match number.filter(|_| tracked) {
            Some(number) => {
                self.jumps.insert(reg, Val::int(number));
                self.jumps_read.remove(&reg);
            }
            None => {
                self.jumps.remove(&reg);
            }
        }
        let on_stack = self.stack_base.is_some_and(|base| reg > base);
        let jump = tracked && (self.selectors.contains(&reg) || !on_stack);
        if value.copied_reg() != Some(reg) {
            let version = self.versions.entry(reg).or_default();
            self.defined.insert((reg, *version), self.out.len());
            *version += 1;
        }
        self.out.push(Stmt::Assign {
            target,
            value,
            jump,
        });
    }

    /// Registers that decide where the code goes must be part of the state.
    pub fn need_registers(&mut self, expr: &Expr) {
        for reg in expr.registers() {
            if !self.jump_regs.contains(&reg) {
                self.needed.insert(reg);
            }
        }
    }

    /// As `need_registers`, for the stack of a stack machine.
    pub fn need_stack(&mut self, values: &[&Val]) {
        let Some(base) = self.stack_base else {
            return;
        };
        for expr in values.iter().filter_map(|value| value.sym()) {
            for reg in expr.registers() {
                if reg > base && !self.jump_regs.contains(&reg) {
                    self.needed.insert(reg);
                }
            }
        }
    }

    // ---- registers

    pub fn read_register(&mut self, key: &Val) -> Run<Val> {
        if let Val::Expr(key) = key {
            let Some((table, index)) = self.register_array(key) else {
                self.need_stack(&[&Val::Expr(Rc::clone(key))]);
                return unsupported("symbolic register index");
            };
            return Ok(Val::expr(Expr::Index(table, index)));
        }
        let Some(n) = key.as_int() else {
            return unsupported(format!("register index {}", val_text(key)));
        };
        match self.stack_base {
            Some(_) if n < 1 => {
                return unsupported(format!("read below the stack VM's frame (register {n})"));
            }
            None if n < 0 || (1025..800_000).contains(&n) => {
                return unsupported(format!("corrupt/encrypted register index {n}"));
            }
            _ => {}
        }
        if let Some(value) = self.jumps.get(&n) {
            if !matches!(value, Val::Regs) {
                self.jumps_read.insert(n);
            }
            return Ok(value.clone());
        }
        if let Some(list) = self.packs.get(&n) {
            self.packs_read.insert(n);
            let copy = self.copies.entry(n).or_insert_with(|| {
                Rc::new(List {
                    items: list.items.clone(),
                    tail: list.tail.clone(),
                    count: list.count.clone(),
                    extra: list.extra.clone(),
                })
            });
            return Ok(Val::List(Rc::clone(copy)));
        }
        Ok(Val::expr(Expr::Reg(Reg {
            n,
            version: self.versions.get(&n).copied().unwrap_or_default(),
            unsigned: false,
        })))
    }

    /// `R[base + i]`: a local array that Luraph keeps in registers.
    fn register_array(&mut self, key: &Expr) -> Option<(E, E)> {
        let Expr::Bin(Op::Add, a, b) = key else {
            return None;
        };
        let int = |expr: &E| expr.constant().and_then(Val::as_int);
        let (base, index) = match (int(a), int(b)) {
            (_, Some(base)) => (base, a),
            (Some(base), None) => (base, b),
            (None, None) => return None,
        };
        self.reg_arrays.insert(base);
        Some((reg(ARRAYS + base), Rc::clone(index)))
    }

    pub fn write_register(&mut self, key: &Val, value: Val) -> Run<()> {
        if let Val::Expr(key) = key {
            let Some((table, index)) = self.register_array(key) else {
                self.need_stack(&[&Val::Expr(Rc::clone(key))]);
                return unsupported("symbolic register store");
            };
            let value = self.value_of(value)?;
            self.assign(Rc::new(Expr::Index(table, index)), value);
            return Ok(());
        }
        let Some(n) = key.as_int() else {
            return unsupported(format!("register store {}", val_text(key)));
        };
        let keeps = match &value {
            Val::Regs => true,
            Val::Native(native) => native.proto.get().is_some(),
            Val::Table(table) => {
                self.arrays.contains(&table.id)
                    || !table.int(-1).is_nil() && table.int(9).table().is_some()
            }
            _ => false,
        };
        if keeps {
            self.jumps.insert(n, value);
            self.jumps_read.remove(&n);
            return Ok(());
        }
        match self.stack_base {
            Some(_) if n < 1 => {
                return unsupported(format!("store below the stack VM's frame (register {n})"));
            }
            None if n < 0 || (1025..800_000).contains(&n) => {
                return unsupported(format!("corrupt/encrypted register store {n}"));
            }
            _ => {}
        }
        let value = self.value_of(value)?;
        self.assign(reg(n), value);
        Ok(())
    }

    // ---- special variables

    pub fn read_special(&mut self, special: &Special) -> Run<Val> {
        Ok(match special {
            Special::Sink => Val::OpenUps,
            Special::Reg(reg) => return self.read_register(&Val::int(*reg)),
            Special::JitStack => match &self.jit_stack {
                Some(stack) => Val::Table(Rc::clone(stack)),
                None => Val::Nil,
            },
            Special::Upval(index) => Val::expr(Expr::Upval(Up(*index, None))),
            Special::Pseudo(name) => Val::expr(Expr::Pseudo(Rc::clone(name), self.depth()?)),
        })
    }

    pub fn write_special(&mut self, special: &Special, value: Val) -> Run<()> {
        if self.in_prologue
            && matches!(
                special,
                Special::Reg(_) | Special::JitStack | Special::Upval(_)
            )
        {
            return Ok(());
        }
        match special {
            Special::Sink => {}
            Special::Upval(index) => {
                let value = self.value_of(value)?;
                self.assign(Rc::new(Expr::Upval(Up(*index, None))), value);
            }
            Special::Pseudo(name) => {
                let target = Expr::Pseudo(Rc::clone(name), self.depth()?);
                let value = self.value_of(value)?;
                self.assign(Rc::new(target), value);
            }
            Special::JitStack => return self.push_jit_frame(value),
            Special::Reg(reg) => {
                let key = Val::int(*reg);
                if let Val::Table(table) = &value {
                    if table.depth().is_some() {
                        self.jumps.insert(*reg, value);
                        return Ok(());
                    }
                    if self.jumps.get(reg).is_some_and(is_jit_frame) {
                        self.jumps.remove(reg);
                    }
                    if table.tid.is_none() && !table.is_empty() {
                        let new = self.unfold(table)?;
                        return self.write_register(&key, Val::expr(new));
                    }
                }
                if self.jumps.get(reg).is_some_and(is_jit_frame) {
                    self.jumps.remove(reg);
                }
                return self.write_register(&key, value);
            }
        }
        Ok(())
    }

    /// `N = {..., N, ...}`: a new entry of an LPH_JIT function's loop stack.
    /// Its other slots become variables of that depth.
    fn push_jit_frame(&mut self, value: Val) -> Run<()> {
        let table = match &value {
            Val::Nil => {
                self.jit_stack = Some(jit_bottom());
                return Ok(());
            }
            Val::Table(table) if table.depth().is_some() => {
                self.jit_stack = Some(Rc::clone(table));
                return Ok(());
            }
            Val::Table(table) if table.tid.is_none() => table,
            _ => {
                return unsupported(format!("LPH_JIT loop stack set to {}", val_text(&value)));
            }
        };
        let entries = table.entries();
        let mut links = entries.iter().filter(|(_, value)| is_jit_frame(value));
        let link = links.next().cloned();
        if links.next().is_some() {
            return unsupported(format!("LPH_JIT loop stack set to {}", val_text(&value)));
        }
        let parent = link.as_ref().and_then(|(_, parent)| parent.table());
        let depth = parent.and_then(|parent| parent.depth()).unwrap_or(0) + 1;
        let frame = Table::new(
            None,
            Some(Jit::Frame {
                link: link.as_ref().map(|(key, _)| key.clone()),
                depth,
            }),
        );
        for (key, value) in entries {
            if link.as_ref().is_some_and(|(link, _)| *link == key) {
                frame.set(key, value);
                continue;
            }
            let variable = Rc::new(Expr::Pseudo(jit_variable(&key), depth));
            let value = self.value_of(value)?;
            self.assign(Rc::clone(&variable), value);
            frame.set(key, Val::Expr(variable));
        }
        self.jit_stack = Some(frame);
        Ok(())
    }

    /// How many for loops are around the instruction.
    fn depth(&self) -> Run<i64> {
        if let Some(depth) = self.jit_stack.as_ref().and_then(|stack| stack.depth()) {
            return Ok(depth);
        }
        let Some((decl, link)) = &self.model.loop_stack else {
            return Ok(0);
        };
        let mut entry = self.scope.get(*decl);
        let mut depth = 0;
        while let Some(Val::Table(table)) = entry {
            depth += 1;
            if depth > 8 {
                return unsupported(format!("kstack depth {depth} exceeds limit"));
            }
            entry = Some(table.get(link));
        }
        Ok(depth)
    }

    // ---- values as expressions

    pub fn global(&self, name: &Name) -> Val {
        match self.globals.values.get(name.as_bytes()) {
            Some(value) => value.clone(),
            None => Val::expr(Expr::Global(Rc::clone(name))),
        }
    }

    pub fn is_making(&self) -> bool {
        self.making
    }

    pub fn as_expr(&mut self, value: &Val) -> Run<E> {
        Ok(match value {
            Val::RegBox(n) => reg(*n),
            Val::Expr(expr) => match &**expr {
                Expr::BoxPart(index, key) => {
                    let key = match key.val() {
                        Some(key) => constant(key),
                        None => return unsupported("an object as the field of an upvalue"),
                    };
                    let object = Rc::new(Expr::Upval(Up(*index, None)));
                    Rc::new(Expr::Index(object, key))
                }
                _ => Rc::clone(expr),
            },
            Val::Boxed(index) => Rc::new(Expr::Upval(Up(*index, None))),
            Val::Nil | Val::Bool(_) | Val::Num(_) | Val::Str(_) => constant(value.clone()),
            Val::List(list) => Rc::new(Expr::List(Rc::clone(list))),
            Val::Env => global("_ENV"),
            Val::Builtin(name) => Rc::new(Expr::Global(Rc::clone(name))),
            Val::Func(function) => return self.function(function),
            Val::Native(native) => match native.node.get() {
                Some(node) => opaque_function(self.plain_text(node)),
                None => global(&format!(
                    "luraph_runtime{}",
                    self.dump.runtime_number(native)
                )),
            },
            Val::Buf(buf) => {
                let text = Val::Str(buf.data.borrow().as_slice().into());
                let args = Args {
                    items: vec![constant(text)],
                    tail: None,
                };
                let result = self.emit_call(global("buffer.fromstring"), args).first();
                return self.as_expr(&result);
            }
            _ => {
                return unsupported(format!("value {} in an expression", val_text(value)));
            }
        })
    }

    /// The expression to assign for a value: also closures and tables.
    pub fn value_of(&mut self, value: Val) -> Run<E> {
        match &value {
            Val::Iterator(args) => {
                let args = args.borrow().clone();
                let args = args.map(|args| self.arguments(args)).transpose()?;
                Ok(Rc::new(Expr::GenIter(args)))
            }
            Val::Table(table) => {
                if table.id == self.proto.id {
                    return Err(Stop::Crash);
                }
                if table.is_open() {
                    return unsupported("a table of unknown length as a value");
                }
                let is_state = matches!(&self.state, Val::Table(state) if state.id == table.id);
                if is_state || self.arrays.contains(&table.id) || table.is_empty() {
                    return Ok(Rc::new(Expr::NewTable(Vec::new())));
                }
                if let Some(library) = self.globals.libraries.get(&table.id) {
                    return Ok(Rc::new(Expr::Global(Rc::clone(library))));
                }
                let count = text_key("n");
                let entries = table.entries();
                let is_list = !self.model.v14
                    && entries
                        .iter()
                        .all(|(key, _)| key.int().is_some() || *key == count);
                if !is_list {
                    return self.unfold(table).map(Rc::new);
                }
                let last = entries.iter().filter_map(|(key, _)| key.int()).max();
                let mut items = Vec::new();
                for index in 1..=last.unwrap_or(0) {
                    items.push(Val::Expr(self.value_of(table.int(index))?));
                }
                let count = Some(count).filter(|count| !table.get(count).is_nil());
                Ok(Rc::new(Expr::List(List::new(items, None, count))))
            }
            // The caller's register file as an argument.
            Val::Regs => Ok(Rc::new(Expr::FrameArg)),
            _ => self.as_expr(&value),
        }
    }

    pub fn arguments(&mut self, values: Multi) -> Run<Args> {
        let items = values.items.into_iter();
        Ok(Args {
            items: items
                .map(|value| self.value_of(value))
                .collect::<Run<_>>()?,
            tail: values.tail,
        })
    }

    /// A table with other keys than a list, as a constructor.
    fn unfold(&mut self, table: &Rc<Table>) -> Run<Expr> {
        if !self.unfolding.insert(table.id) {
            return unsupported("cyclic VM table");
        }
        let result = self.unfold_entries(table);
        self.unfolding.remove(&table.id);
        result
    }

    fn unfold_entries(&mut self, table: &Table) -> Run<Expr> {
        let mut entries = table.entries();
        entries.sort_by(|(a, _), (b, _)| a.cmp(b));
        let mut items = Vec::new();
        for (at, (key, value)) in (1..).zip(entries) {
            let key = if key == Key::Int(at) {
                None
            } else {
                match key.val() {
                    Some(key) => Some(constant(key)),
                    None => return unsupported("an object as a table key"),
                }
            };
            items.push((key, self.value_of(value)?));
        }
        Ok(Expr::NewTable(items))
    }

    // ---- functions that stay as they are

    /// A function of the VM source that the script gets as a value.
    fn function(&mut self, function: &Rc<Func>) -> Run<E> {
        if self.model.jit.is_some() {
            return self.jit_closure(function);
        }
        if let Some(closure) = self.plain_closure(function) {
            return Ok(Rc::new(Expr::Closure(closure)));
        }
        Ok(opaque_function(self.plain_text(function.node)))
    }

    /// The source of a small function that uses no outer locals: Luraph
    /// leaves trivial ones as plain Luau.
    fn plain_text(&self, node: &'static Function) -> Option<String> {
        if !outer_uses(node).is_empty() {
            return None;
        }
        self.model.source.text.text(node.at, 2000)
    }

    /// v14: a function of the VM that cannot be run here, as plain Luau.
    pub fn native_source(&mut self, node: &'static Function) -> Option<E> {
        if outer_uses(node).is_empty() {
            return self
                .plain_text(node)
                .map(|text| opaque_function(Some(text)));
        }
        let env = Rc::clone(&self.maker_scope);
        let closure = self.plain_closure(&Func { node, env })?;
        Some(Rc::new(Expr::Closure(closure)))
    }

    /// A plain function that uses registers of this one, directly or in a
    /// captured table with a constant index.
    fn plain_closure(&mut self, function: &Func) -> Option<Rc<Closure>> {
        let node = function.node;
        let text = &self.model.source.text;
        let start = text.offset(node.at.line, node.at.col)?;
        let uses = outer_uses(node);
        if uses.is_empty() {
            return None;
        }
        let mut upvalues = Vec::new();
        let mut parts = Vec::new();
        for (decl, at, field) in uses {
            let value = match (function.env.get(decl)?, field) {
                (Val::Table(table), Some(field)) => table.int(field),
                (Val::Table(_), None) => return None,
                (_, Some(_)) => return None,
                (value, None) => value,
            };
            let part = match &value {
                Val::Expr(expr) => match &**expr {
                    Expr::Reg(reg) => {
                        self.captured.insert(reg.n);
                        upvalues.push(value.clone());
                        super::value::Part::Reg(reg.n)
                    }
                    Expr::Global(name) => super::value::Part::Global(Rc::clone(name)),
                    _ => return None,
                },
                Val::Builtin(name) if field.is_some() => {
                    super::value::Part::Global(Rc::clone(name))
                }
                _ => return None,
            };
            let from = text.offset(at.line, at.col)?.checked_sub(start)?;
            let to = text.offset(at.end_line, at.end_col)?.checked_sub(start)?;
            parts.push((from, to, part));
        }
        let source = super::value::Source {
            text: text.text(node.at, usize::MAX)?,
            parts,
        };
        let closure = Closure::new(Proto::Source(Rc::new(source)), upvalues, None, None);
        self.add_child(&closure);
        Some(closure)
    }

    /// A Luau function made inside an LPH_JIT function, lifted with a model
    /// of its own. The outer locals it uses are upvalues: registers by
    /// reference, and other symbolic values copied into one.
    fn jit_closure(&mut self, function: &Rc<Func>) -> Run<E> {
        let Some(model) = self.model.nested(function.node) else {
            return unsupported(
                "a Lua function in an LPH_JIT function that is not a state machine",
            );
        };
        let mut upvalues = Vec::new();
        let mut positions: Vec<(Decl, i64)> = Vec::new();
        let mut decls = Vec::new();
        ast::visit_function(function.node, &mut |node| {
            if let Any::Expr(expr) = node
                && let Some(local) = expr.local()
                && !function.node.declares(local.decl)
                && !decls.contains(&local.decl)
            {
                decls.push(local.decl);
            }
            true
        });
        for decl in decls {
            let upvalue = match self.special.get(&decl) {
                Some(Special::Reg(n)) => reg(*n),
                Some(Special::Upval(index)) => Rc::new(Expr::Upval(Up(*index, None))),
                _ => {
                    let value = function.env.get(decl).filter(Val::is_sym);
                    let Some(value) = value else {
                        continue;
                    };
                    let copy = reg(self.new_scratch());
                    let value = self.value_of(value)?;
                    self.assign(Rc::clone(&copy), value);
                    copy
                }
            };
            self.captured.extend(upvalue.reg());
            upvalues.push(Val::Expr(upvalue));
            positions.push((decl, upvalues.len() as i64));
        }
        let proto = Table::new(
            None,
            Some(Jit::Proto {
                env: Rc::clone(&function.env),
                upvalues: positions,
            }),
        );
        let closure = Closure::new(Proto::Table(proto), upvalues, Some(model), None);
        self.add_child(&closure);
        Ok(Rc::new(Expr::Closure(closure)))
    }

    // ---- operators on symbolic values

    pub fn binary(&mut self, op: Op, a: &Val, b: &Val) -> Run<Val> {
        if matches!(a, Val::List(_)) || matches!(b, Val::List(_)) {
            return unsupported("arith on packed list");
        }
        if let (Val::Expr(x), Val::Expr(y)) = (a, b) {
            if Rc::ptr_eq(x, y) && matches!(**x, Expr::Bin(Op::Mod, ..)) {
                match op {
                    Op::Eq => return Ok(Val::Bool(true)),
                    Op::Ne => return Ok(Val::Bool(false)),
                    _ => {}
                }
            }
            // `x % 2^32 - (x % 2^32) % 1`: `x` as an unsigned 32-bit integer.
            if let (Op::Sub, Expr::Bin(Op::Mod, of, size), Expr::Bin(Op::Mod, inner, one)) =
                (op, &**x, &**y)
                && size.constant().and_then(Val::num) == Some(4_294_967_296.0)
                && one.constant().and_then(Val::num) == Some(1.0)
                && Rc::ptr_eq(inner, x)
            {
                return Ok(Val::Expr(match &**of {
                    Expr::Reg(reg) => Rc::new(Expr::Reg(Reg {
                        n: reg.n,
                        version: reg.version,
                        unsigned: true,
                    })),
                    _ if self.is_word(of) => Rc::clone(of),
                    _ => Rc::clone(x),
                }));
            }
        }
        let (a, b) = (self.as_expr(a)?, self.as_expr(b)?);
        Ok(Val::Expr(bin(op, a, b)))
    }

    /// Whether the value is an unsigned 32-bit integer already.
    fn is_word(&self, expr: &Expr) -> bool {
        match expr {
            Expr::Const(value) => value
                .as_int()
                .is_some_and(|value| (0..1 << 32).contains(&value)),
            Expr::TempVal(name, 1) => self.out.iter().rev().any(|stmt| {
                matches!(stmt, Stmt::Call { temp, func, .. } if temp == name
                    && matches!(&**func, Expr::Global(name) if name.starts_with("bit32.")))
            }),
            _ => false,
        }
    }

    pub fn unary(&mut self, op: UnOp, value: &Val) -> Run<Val> {
        if let Val::List(list) = value {
            return match op {
                UnOp::Len => Ok(list.length()),
                UnOp::Not => Ok(Val::Bool(false)),
                UnOp::Minus => unsupported("unop on packed list"),
            };
        }
        let value = self.as_expr(value)?;
        Ok(Val::expr(Expr::Un(op, value)))
    }
}

pub fn is_jit_frame(value: &Val) -> bool {
    value.table().is_some_and(|table| table.depth().is_some())
}

/// The variable for a slot of an LPH_JIT loop stack entry.
pub fn jit_variable(key: &Key) -> Name {
    let key = key.val().map(|key| val_text(&key)).unwrap_or_default();
    format!("JIT{key}").into()
}

fn opaque_function(text: Option<String>) -> E {
    let text = text.unwrap_or_else(|| "function(...) end".to_owned());
    Rc::new(Expr::Opaque("function".into(), text.into()))
}

/// The uses of outer locals in a function: the local, where the use is, and
/// the constant field if it is `local[n]`.
fn outer_uses(function: &'static Function) -> Vec<(Decl, ast::Loc, Option<i64>)> {
    let mut uses = Vec::new();
    ast::visit_function(function, &mut |node| {
        let Any::Expr(expr) = node else {
            return true;
        };
        let outer = |node: ast::Node| {
            let local = node.local()?;
            (!function.declares(local.decl)).then_some(local.decl)
        };
        match expr.kind {
            Kind::Index(
                object,
                ast::Expr {
                    kind: Kind::Num(field),
                    ..
                },
            ) => {
                if let Some(decl) = outer(object) {
                    uses.push((decl, expr.at, Some(*field as i64)));
                    return false;
                }
            }
            Kind::Local(local) if !function.declares(local.decl) => {
                uses.push((local.decl, expr.at, None));
            }
            _ => {}
        }
        true
    });
    uses
}
