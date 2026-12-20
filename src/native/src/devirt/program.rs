//! Lifts the script's functions: finds the one the script starts with, walks
//! it and the closures it creates, and puts their source together.

use super::dump::{Dump, sequence, tag_of};
use super::emit;
use super::facts::Var;
use super::lifter::{Globals, Lifter, Setup};
use super::model::{Capture, Model, address};
use super::shared::{Claim, Effects, Held, Holds, Id, Known, Summary};
use super::step::Stepper;
use super::value::*;
use super::walk::{self, Code, Hints, Limits};
use crate::lift::Stats;
use crate::lower::{self, Func, Name, Up, quote};
use crate::rounds::flag;
use anyhow::{Result, anyhow};
use indexmap::IndexMap;
use regex::Regex;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::env;
use std::panic::{self, AssertUnwindSafe};
use std::rc::Rc;

/// First letters of variable names, by the depth of their function.
const PREFIXES: [&str; 25] = [
    "r", "s", "t", "u", "v", "w", "x", "y", "z", "a", "b", "c", "d", "e", "f", "g", "h", "i", "j",
    "k", "l", "m", "n", "o", "p",
];

/// Registers used through captured register files, by upvalue.
type Uses = HashMap<i64, HashSet<i64>>;

/// A function to lift.
struct Job {
    model: &'static Model,
    /// The table its interpreter keeps its state in.
    state: Val,
    proto: Rc<Table>,
    /// Upvalues that hold a whole register file.
    frames: Vec<i64>,
    names: HashMap<Up, Name>,
    /// Upvalues that never change.
    fixed: HashSet<Up>,
    depth: usize,
    /// Captured variables, if this prototype was not captured itself.
    fallback: Rc<Capture>,
    known: Known,
}

struct Source {
    lines: Vec<String>,
    params: Vec<Name>,
}

/// The function whose closures are being lifted.
struct Parent<'a> {
    model: &'static Model,
    state: Val,
    names: &'a HashMap<Up, Name>,
    depth: usize,
    fallback: Rc<Capture>,
}

/// Closures with equal keys have the same source.
#[derive(Eq, Hash, PartialEq)]
struct ClosureKey {
    proto: u32,
    model: usize,
    frames: Vec<i64>,
    depth: usize,
    names: Vec<(Up, Name)>,
    fixed: Vec<Up>,
    known: Vec<(Var, Held)>,
}

struct Functions<'a, 'p, 'f> {
    dump: &'p Dump<'f>,
    globals: &'p Globals,
    hints: &'a mut Hints,
    limits: &'a Limits<'a>,
    stats: Stats,
    /// The prototypes being lifted.
    open: HashSet<u32>,
    lifted: HashSet<i64>,
    closures: HashMap<ClosureKey, Rc<Source>>,
    uses: HashMap<(u32, usize, Vec<i64>), Rc<Uses>>,
    /// What the functions lifted so far do.
    effects: HashMap<Id, Effects>,
    claims: HashSet<Claim>,
    /// Why nothing can go on.
    fatal: Option<anyhow::Error>,
}

fn upvalue_name(Up(index, reg): Up) -> Name {
    match reg {
        Some(reg) => format!("upv{index}_{reg}"),
        None => format!("upv{index}"),
    }
    .into()
}

/// The captured variables for a closure whose prototype was not captured.
fn child_fallback(parent: &Rc<Capture>, shared: &Rc<Capture>) -> Rc<Capture> {
    if shared.keys().all(|name| parent.contains_key(name)) {
        return Rc::clone(parent);
    }
    let mut both = Capture::clone(shared);
    both.extend(
        parent
            .iter()
            .map(|(name, value)| (name.clone(), value.clone())),
    );
    Rc::new(both)
}

/// A plain Luau function, with the names of the registers it uses.
fn plain_function(source: &super::value::Source, register: &impl Fn(i64) -> Option<Name>) -> Func {
    let mut text = String::new();
    let mut captures: Vec<Name> = Vec::new();
    let mut parts: Vec<_> = source.parts.iter().collect();
    parts.sort_by_key(|(from, ..)| *from);
    let mut done = 0;
    for (from, to, part) in parts {
        let name = match part {
            Part::Reg(reg) => {
                let name = register(*reg).unwrap_or_else(|| format!("r{reg}").into());
                if !captures.contains(&name) {
                    captures.push(Rc::clone(&name));
                }
                name
            }
            Part::Global(name) => Rc::clone(name),
        };
        text.push_str(&source.text[done..*from]);
        text.push_str(&format!(" {name} "));
        done = *to;
    }
    text.push_str(&source.text[done..]);
    Func::new(text.lines().map(str::to_owned).collect(), captures)
}

/// The names of a closure's upvalues, by those of the registers and upvalues
/// around it.
fn captured_names(
    closure: &Closure,
    register: &impl Fn(i64) -> Option<Name>,
    outer: &impl Fn(Up) -> Name,
) -> BTreeMap<Up, Name> {
    let nil = || Name::from("nil");
    let mut upvalues = BTreeMap::new();
    for (index, value) in closure.numbered() {
        let frame = closure.frame.borrow();
        let regs = || frame.get(&index).into_iter().flatten().copied();
        let name = match value {
            Val::Regs => {
                let names = regs().map(|reg| (Up(index, Some(reg)), register(reg)));
                upvalues.extend(names.map(|(up, name)| (up, name.unwrap_or_else(nil))));
                continue;
            }
            Val::Frame(own) => {
                let up = |reg| Up(*own, Some(reg));
                upvalues.extend(regs().map(|reg| (Up(index, Some(reg)), outer(up(reg)))));
                continue;
            }
            Val::RegBox(reg) => register(*reg),
            Val::Boxed(up) => Some(outer(Up(*up, None))),
            Val::Table(table) => match register_box(value).as_deref() {
                Some([reg, ..]) => register(*reg),
                _ => table.values().iter().find_map(|value| match value {
                    Val::Boxed(up) => Some(outer(Up(*up, None))),
                    _ => None,
                }),
            },
            Val::Expr(expr) => match &**expr {
                Expr::Reg(reg) => register(reg.n),
                Expr::Upval(up) => Some(outer(*up)),
                _ => None,
            },
            _ => None,
        };
        upvalues.insert(Up(index, None), name.unwrap_or_else(nil));
    }
    upvalues
}

/// The upvalues that hold a value, not a box with one.
fn copies(closure: &Closure) -> impl Iterator<Item = Up> {
    let copies = closure
        .numbered()
        .filter(|(_, value)| matches!(value, Val::Expr(_)));
    copies.map(|(index, _)| Up(index, None))
}

impl<'p, 'f> Functions<'_, 'p, 'f> {
    /// The values that the real run had for a prototype.
    fn capture(&self, model: &Model, proto: &Table) -> Option<Rc<Capture>> {
        self.dump.capture_of(proto.tid).or_else(|| {
            // v14.9 passes the prototype to the maker first, so it has the
            // place of the state there.
            let capture = self.dump.capture_of_state(proto.tid)?;
            let name = &model.maker?.args.first()?.name;
            let own = capture.get(&**name)?.table()?.tid;
            (own == proto.tid).then_some(capture)
        })
    }

    fn walk(&mut self, setup: Setup) -> Run<(Code, Summary, Stepper<'p, 'f>)> {
        let lifter = Lifter::new(self.dump, self.globals, setup)?;
        let mut stepper = Stepper::new(lifter)?;
        let (code, summary) = walk::walk(&mut stepper, self.hints, self.limits)?;
        Ok((code, summary, stepper))
    }

    /// Adds what a function does, once its closures are lifted.
    fn learn(&mut self, id: Id, summary: Summary, children: &[Rc<Closure>], holds: &Holds) {
        let Summary {
            mut effects,
            claims,
        } = summary;
        self.claims.extend(claims);
        for child in children {
            let key = child.key.borrow();
            if let Some(inner) = key.as_ref().and_then(|key| self.effects.get(key)) {
                effects.hand_on(child, inner, holds);
            }
        }
        self.effects.entry(id).or_default().add(&effects);
    }

    fn lift(&mut self, job: Job) -> Run<Source> {
        let Job {
            model,
            state,
            proto,
            frames,
            names,
            fixed,
            depth,
            fallback,
            known,
        } = job;
        self.stats.functions += 1;
        let started = self.stats.functions;
        let label = self.dump.name_of(&proto);
        if started == 1 || started.is_multiple_of(10) {
            progress!("[*] walk start: proto {label}, {started} functions started");
        }
        self.open.insert(proto.id);
        self.lifted.extend(proto.tid);
        let capture = self.capture(model, &proto);
        let state = own_state(model, capture.as_deref()).unwrap_or(state);
        let id = proto.tid.and_then(|id| self.dump.path(id));
        let id = id.map(|path| (address(model), path));
        let (code, summary, stepper) = self.walk(Setup {
            model,
            state: state.clone(),
            proto,
            frames,
            capture,
            fallback,
            known,
            walk_only: false,
        })?;
        let Stepper {
            lf: mut lifter,
            initial,
            ..
        } = stepper;
        let parent = Parent {
            model,
            state,
            names: &names,
            depth,
            fallback: Rc::clone(&lifter.fallback),
        };
        for child in &lifter.children {
            if !child.frames().is_empty() {
                let uses = self.frame_uses(child, &parent)?;
                child.frame.replace(uses);
            }
        }
        let (code, closures) = emit::function(code, &lifter.captured, &lifter.reg_arrays, &initial);
        let children = std::mem::take(&mut lifter.children);
        let holds = std::mem::take(&mut lifter.holds);
        drop(lifter);
        let mut lift_child =
            |id: usize, names: &[(i64, Name)]| self.closure(&parent, &closures[id], names);
        let prefix = PREFIXES[depth % PREFIXES.len()];
        let lowered = lower::run(code, prefix, &names, &fixed, &mut lift_child);
        if let Some(error) = self.fatal.take() {
            return Err(Stop::Fatal(error));
        }
        if let Some(id) = id {
            self.learn(id, summary, &children, &holds);
        }
        let mut lowered = lowered.or_else(|error| unsupported(format!("{error:#}")))?;
        self.stats.errors += lowered.errors as u32;
        self.stats.fallbacks += lowered.fallbacks as u32;
        if flag("DEVIRT_DEBUG") {
            lowered.lines.insert(0, format!("-- proto {label}"));
        }
        Ok(Source {
            lines: lowered.lines,
            params: lowered.params,
        })
    }

    /// The registers that a closure uses through the register files it has,
    /// itself or in closures it hands them on to.
    fn frame_uses(&mut self, closure: &Closure, parent: &Parent<'_>) -> Run<Rc<Uses>> {
        let Some(proto) = closure.proto.table() else {
            return Ok(Rc::default());
        };
        let model = closure.model.unwrap_or(parent.model);
        let frames = closure.frames();
        let key = (proto.id, address(model), frames.clone());
        if let Some(known) = self.uses.get(&key) {
            return Ok(Rc::clone(known));
        }
        self.uses.insert(key.clone(), Rc::default());
        let capture = self.dump.capture_of(proto.tid);
        let state = closure.state.clone().map(Val::Table);
        let state = own_state(model, capture.as_deref())
            .or(state)
            .unwrap_or_else(|| parent.state.clone());
        let walked = self.walk(Setup {
            model,
            state: state.clone(),
            proto: Rc::clone(proto),
            frames,
            capture,
            fallback: child_fallback(&parent.fallback, &self.dump.shared),
            known: closure.known.borrow().clone(),
            walk_only: true,
        });
        let lifter = match walked {
            Ok((_, _, stepper)) => stepper.lf,
            Err(Stop::Fatal(error)) => return Err(Stop::Fatal(error)),
            Err(_) => return Ok(Rc::default()),
        };
        let mut uses = Uses::new();
        for (index, reg) in &lifter.frame_uses {
            uses.entry(*index).or_default().insert(*reg);
        }
        let own = Parent {
            model,
            state,
            names: parent.names,
            depth: parent.depth + 1,
            fallback: Rc::clone(&lifter.fallback),
        };
        for child in &lifter.children {
            let hands_on = |value: &Val| matches!(value, Val::Frame(_));
            if !child.upvalues.iter().any(hands_on) {
                continue;
            }
            let inner = self.frame_uses(child, &own)?;
            for (index, upvalue) in child.numbered() {
                if let (Val::Frame(outer), Some(regs)) = (upvalue, inner.get(&index)) {
                    uses.entry(*outer).or_default().extend(regs);
                }
            }
        }
        let uses = Rc::new(uses);
        self.uses.insert(key, Rc::clone(&uses));
        Ok(uses)
    }

    /// The source of a closure, whose parent's registers have these names.
    fn closure(
        &mut self,
        parent: &Parent<'_>,
        closure: &Closure,
        names: &[(i64, Name)],
    ) -> Result<Func> {
        let register = |reg: i64| {
            let mut names = names.iter();
            let name = names.find(|(own, _)| *own == reg);
            name.map(|(_, name)| Rc::clone(name))
        };
        let proto = match &closure.proto {
            Proto::Source(source) => return Ok(plain_function(source, &register)),
            Proto::Table(proto) => proto,
        };
        if self.open.contains(&proto.id) {
            let marker = "function(...) --[[ recursive proto ]] end";
            return Ok(Func::new(vec![marker.to_owned()], Vec::new()));
        }
        let outer = |up: Up| {
            let name = parent.names.get(&up).cloned();
            name.unwrap_or_else(|| upvalue_name(up))
        };
        let upvalues = captured_names(closure, &register, &outer);
        let mut captures: Vec<Name> = Vec::new();
        for name in upvalues.values() {
            if !captures.contains(name) {
                captures.push(Rc::clone(name));
            }
        }

        let model = closure.model.unwrap_or(parent.model);
        let known = closure.known.borrow().clone();
        let mut facts: Vec<_> = known
            .iter()
            .map(|(var, held)| (var.clone(), *held))
            .collect();
        facts.sort_unstable();
        let key = ClosureKey {
            proto: proto.id,
            model: address(model),
            frames: closure.frames(),
            depth: parent.depth,
            names: upvalues
                .iter()
                .map(|(up, name)| (*up, Rc::clone(name)))
                .collect(),
            fixed: copies(closure).collect(),
            known: facts,
        };
        let source = match self.closures.get(&key) {
            Some(source) => Rc::clone(source),
            None => {
                let state = closure.state.clone().map(Val::Table);
                let source = self.lift_or_mark(Job {
                    model,
                    state: state.unwrap_or_else(|| parent.state.clone()),
                    proto: Rc::clone(proto),
                    frames: closure.frames(),
                    names: upvalues.into_iter().collect(),
                    fixed: copies(closure).collect(),
                    depth: parent.depth + 1,
                    fallback: child_fallback(&parent.fallback, &self.dump.shared),
                    known,
                });
                self.open.remove(&proto.id);
                let source = match source {
                    Ok(source) => Rc::new(source),
                    Err(error) => {
                        self.fatal = Some(error);
                        return Err(anyhow!("the walk ended"));
                    }
                };
                self.closures.insert(key, Rc::clone(&source));
                source
            }
        };
        let mut lines = vec![format!("function({})", source.params.join(", "))];
        lines.extend(source.lines.iter().map(|line| format!("\t{line}")));
        lines.push("end".to_owned());
        Ok(Func::new(lines, captures))
    }

    /// A function that cannot be lifted says why instead: the others go on.
    fn lift_or_mark(&mut self, job: Job) -> Result<Source> {
        let label = self.dump.name_of(&job.proto);
        let result = panic::catch_unwind(AssertUnwindSafe(|| self.lift(job)));
        let reason = match result {
            Ok(Ok(source)) => return Ok(source),
            Ok(Err(Stop::Fatal(error))) => return Err(error),
            Ok(Err(Stop::Unsupported(reason))) => reason,
            Ok(Err(Stop::Crash)) => "it only crashes".to_owned(),
            Ok(Err(stop)) => format!("unexpected {stop:?}"),
            Err(_) => "internal error".to_owned(),
        };
        progress!("[!] lifting closure {label} failed: {reason}");
        self.stats.errors += 1;
        let message = format!("devirt: could not lift closure: {reason}");
        Ok(Source {
            lines: vec![format!("error({})", quote(message.as_bytes()))],
            params: vec!["...".into()],
        })
    }

    fn lift_root(&mut self, root: &Root) -> Run<Source> {
        let model = self.dump.model_of(&root.capture)?;
        let Some(Val::Table(proto)) = model.proto_of(&root.capture) else {
            return unsupported("its prototype was not captured");
        };
        let first = root.key.parse().ok();
        let first = first.and_then(|id| self.dump.first_arguments.get(&id));
        self.lift(Job {
            model,
            state: model.state_of(&root.capture).unwrap_or(Val::Nil),
            proto,
            frames: Vec::new(),
            names: HashMap::new(),
            fixed: HashSet::new(),
            depth: 0,
            fallback: Rc::default(),
            known: first
                .map(|value| (Var::Vararg(1), Held::number(*value)))
                .into_iter()
                .collect(),
        })
    }
}

fn own_state(model: &Model, capture: Option<&Capture>) -> Option<Val> {
    let state = model.state_of(capture?)?;
    matches!(state, Val::Table(_)).then_some(state)
}

// ---- where the script starts

/// A captured function.
struct Root {
    /// When it was created, among all.
    seq: i64,
    key: String,
    capture: Rc<Capture>,
}

/// The captured functions by the interpreter that ran them. The script is the
/// first function of the last.
fn interpreters(dump: &Dump<'_>) -> Vec<(String, Vec<Root>)> {
    let mut tags: HashMap<(String, u32), String> = HashMap::new();
    let mut groups: IndexMap<String, Vec<Root>> = IndexMap::new();
    for (key, capture) in &*dump.captures.borrow() {
        let Some(mut tag) = tag_of(capture) else {
            continue;
        };
        let model = dump.models.get(&tag);
        let state = match model {
            Some(model) => model.state_of(capture),
            None => capture.get("self").cloned(),
        };
        if let Some(Val::Table(state)) = state
            && let Some((source, _)) = tag.split_once('@')
            && model.is_none_or(|model| !model.curried)
        {
            // Interpreters with the same state are one.
            let first = tags.entry((source.to_owned(), state.id));
            tag = first.or_insert_with(|| tag.clone()).clone();
        }
        groups.entry(tag).or_default().push(Root {
            seq: sequence(capture).unwrap_or_default(),
            key: key.clone(),
            capture: Rc::clone(capture),
        });
    }
    let mut groups: Vec<_> = groups.into_iter().collect();
    for (_, roots) in &mut groups {
        roots.sort_by(|a, b| (a.seq, &a.key).cmp(&(b.seq, &b.key)));
    }
    groups.sort_by_key(|(_, roots)| roots[0].seq);

    // The harness sees which function the script's own wrapper calls.
    // DEVIRT_ROOT_SEQ names another one by its place in the order of creation.
    let wanted = env::var("DEVIRT_ROOT_SEQ")
        .ok()
        .filter(|seq| !seq.is_empty());
    let is_start = |root: &Root| match &wanted {
        Some(seq) => root.seq.to_string() == *seq,
        None => dump.root.as_ref() == Some(&root.key),
    };
    let start = groups.iter().enumerate().find_map(|(group, (_, roots))| {
        let at = roots.iter().position(is_start)?;
        Some((group, at))
    });
    if let Some((group, at)) = start {
        let (tag, mut roots) = groups.remove(group);
        roots[..=at].rotate_right(1);
        groups.push((tag, roots));
    }
    groups
}

/// Stands for functions of Luraph's runtime that the script calls.
fn runtime_functions(dump: &Dump<'_>, lines: &mut Vec<String>) {
    let used = Regex::new(r"\bluraph_runtime(\d+)\b").expect("a valid pattern");
    let used: HashSet<usize> = lines
        .iter()
        .flat_map(|line| used.captures_iter(line))
        .filter_map(|found| found[1].parse().ok())
        .collect();
    let mut stubs = Vec::new();
    for number in (1..=dump.runtime_count()).filter(|number| used.contains(number)) {
        stubs.extend([
            "-- Luraph runtime function (from the VM object, not part of the script: not lifted)."
                .to_owned(),
            "-- LPH_ENCFUNC decrypts a function this way: (key, encrypted buffer, ...) -> function."
                .to_owned(),
            format!("local function luraph_runtime{number}(...)"),
            "\terror(\"Luraph runtime function, not devirtualized\")".to_owned(),
            "end".to_owned(),
            String::new(),
        ]);
    }
    let is_code = |line: &String| !line.is_empty() && !line.starts_with("--");
    let at = lines.iter().position(is_code).unwrap_or(lines.len());
    lines.splice(at..at, stubs);
}

/// A lift of the script.
pub struct Lifted {
    pub text: String,
    /// How much of it could be lifted.
    pub stats: Stats,
    /// Nothing that it took for granted turned out to be wrong.
    pub settled: bool,
    /// It found out more about the functions than the last one.
    pub learned: bool,
}

pub fn lift(dump: &Dump<'_>, hints: &mut Hints, limits: &Limits<'_>) -> Result<Lifted> {
    let globals = Globals::new();
    let mut functions = Functions {
        dump,
        globals: &globals,
        hints,
        limits,
        stats: Stats::default(),
        open: HashSet::new(),
        lifted: HashSet::new(),
        closures: HashMap::new(),
        uses: HashMap::new(),
        effects: HashMap::new(),
        claims: HashSet::new(),
        fatal: None,
    };
    let mut interpreters = interpreters(dump);
    let Some((_, roots)) = interpreters.pop() else {
        return Err(anyhow!("the capture has no functions"));
    };
    let root = functions.lift_root(&roots[0]).map_err(|stop| match stop {
        Stop::Fatal(error) => error,
        Stop::Unsupported(reason) => anyhow!("{reason}"),
        stop => anyhow!("unexpected {stop:?}"),
    })?;
    let mut lines = vec![String::new()];
    let params: Vec<_> = root
        .params
        .iter()
        .filter(|param| &***param != "...")
        .collect();
    if !params.is_empty() {
        let params: Vec<&str> = params.iter().map(|param| &***param).collect();
        lines.push(format!("local {} = ...", params.join(", ")));
    }
    lines.extend(root.lines);
    runtime_functions(dump, &mut lines);
    let Functions {
        stats,
        effects,
        claims,
        hints,
        ..
    } = functions;
    let effects = effects
        .into_iter()
        .map(|(id, found)| (id, Rc::new(found)))
        .collect();
    let settled = claims.iter().all(|claim| claim.holds(&effects));
    let learned = *hints.effects != effects;
    hints.effects = Rc::new(effects);
    Ok(Lifted {
        text: lines.join("\n"),
        stats,
        settled,
        learned,
    })
}
