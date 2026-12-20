//! Follows a function from its first instruction. Sparse conditional constant
//! propagation over the states that instructions lead to: what is known about
//! the registers flows along and meets where paths join. A branch that this
//! decides only leads to one side, so Luraph's opaque predicates never lead
//! into its junk code.

use super::ast::Decl;
use super::code::{Node, Outcome, Place, State, StateKey};
use super::dump::Replaced;
use super::facts::{self, Edge, Fact, Facts, Var, propagate};
use super::model::address;
use super::shared::{self, AllEffects, Id, Notes, Summary};
use super::step::Stepper;
use super::value::*;
use crate::lower::Name;
use crate::process::Deadline;
use crate::rounds::setting;
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::rc::Rc;
use std::time::{Duration, Instant};

/// How often a walk starts again with what the last one found out.
const RESTARTS: usize = 64;
/// Unlifted instructions after which a walk that only looks gives up.
const MAX_ERRORS: usize = 100;
/// States after which the stack pointer is no longer told apart.
const STACK_STATES: usize = 30_000;

/// What walks of a function found out, for the next round.
#[derive(Clone, Default)]
pub struct Hint {
    jump_regs: Set<i64>,
    selectors: Set<i64>,
    unstable: HashSet<(i64, Name)>,
    carried: BTreeSet<Decl>,
    registers: Vec<(Decl, i64)>,
    carriers: Set<i64>,
}

#[derive(Default)]
pub struct Hints {
    walks: HashMap<Id, Hint>,
    /// What functions did in the last lift.
    pub effects: Rc<AllEffects>,
}

pub struct Limits<'a> {
    pub deadline: &'a Deadline<'a>,
    states: usize,
    depths: usize,
}

impl<'a> Limits<'a> {
    pub fn new(deadline: &'a Deadline<'a>) -> anyhow::Result<Self> {
        Ok(Self {
            deadline,
            states: setting("DEVIRT_WALK_LIMIT", 250_000)?,
            depths: setting("DEVIRT_MAX_DEPTHS", 32)?,
        })
    }
}

/// The instructions of a function, with the states they start in, in the
/// order the walk reached them: the function starts with the first.
pub type Code = Vec<(Rc<State>, Node)>;

/// A state that the walk reached.
struct Point {
    state: Rc<State>,
    facts: Rc<Facts>,
    node: Option<usize>,
    queued: bool,
}

type Jumps = Vec<(i64, Option<Key>)>;

struct Walk<'a, 'p, 'f> {
    stepper: &'a mut Stepper<'p, 'f>,
    limits: &'a Limits<'a>,
    points: Vec<Point>,
    index: Map<StateKey, usize>,
    nodes: Vec<(usize, Node)>,
    queue: VecDeque<usize>,
    /// The packed lists at each place.
    packs: Map<(Place, i64, Jumps), Vec<(i64, Name)>>,
    /// The stack pointers seen at each place.
    depths: Map<(Place, Jumps), BTreeSet<Option<i64>>>,
    /// Instructions that jump back with a lower stack pointer.
    hubs: HashSet<Place>,
    /// Registers that decide where code goes, after all.
    pending: Set<i64>,
    errors: usize,
}

/// The next walk of the function starts with more than this one did.
struct Restart;

enum Arrival {
    State(Rc<State>),
    Error(String),
    /// For another walk.
    Waits,
}

pub fn walk(
    stepper: &mut Stepper<'_, '_>,
    hints: &mut Hints,
    limits: &Limits<'_>,
) -> Run<(Code, Summary)> {
    let lf = &stepper.lf;
    let path = lf.proto.tid.and_then(|id| lf.dump.path(id));
    let key = path.map(|path| (address(lf.model), path));
    stepper.lf.effects = Rc::clone(&hints.effects);
    if let Some(hint) = key.as_ref().and_then(|key| hints.walks.get(key)).cloned() {
        stepper.lf.jump_regs = hint.jump_regs;
        stepper.lf.selectors = hint.selectors;
        stepper.lf.unstable = hint.unstable;
        stepper.lf.carriers = hint.carriers;
        stepper.carried = hint.carried;
        stepper.registers = hint.registers;
    }
    let mut code = Code::new();
    let mut summary = Summary::default();
    for _ in 0..RESTARTS {
        stepper.lf.children.clear();
        stepper.lf.sharing.clear();
        stepper.lf.holds.clear();
        let mut walk = Walk::new(stepper, limits)?;
        let done = walk.run()?.is_ok();
        summary = walk.note();
        code = walk.finish();
        if done {
            let lf = &stepper.lf;
            let hint = Hint {
                jump_regs: lf.jump_regs.clone(),
                selectors: lf.selectors.clone(),
                unstable: lf.unstable.clone(),
                carried: stepper.carried.clone(),
                registers: stepper.registers.clone(),
                carriers: lf.carriers.clone(),
            };
            hints.walks.extend(key.map(|key| (key, hint)));
            break;
        }
    }
    if code.is_empty() {
        return unsupported("the walk does not settle");
    }
    Ok((code, summary))
}

/// Whether the second list of carried values is lower: in practice, whether
/// its stack pointer is.
fn is_lower(new: &State, old: &State) -> bool {
    let decls = |state: &State| {
        state
            .carried
            .iter()
            .map(|(decl, _)| *decl)
            .collect::<Vec<_>>()
    };
    let value = |value: &Val| match value.num() {
        Some(number) => (0, number, String::new()),
        None if value.is_nil() => (1, 0.0, String::new()),
        None => (2, 0.0, val_text(value)),
    };
    let values = || new.carried.iter().zip(&old.carried);
    let values = || values().map(|((_, a), (_, b))| value(a).partial_cmp(&value(b)));
    let order = decls(new).cmp(&decls(old));
    let order = values().fold(order, |order, next| {
        order.then(next.unwrap_or(Ordering::Equal))
    });
    order == Ordering::Less
}

impl<'a, 'p, 'f> Walk<'a, 'p, 'f> {
    fn new(stepper: &'a mut Stepper<'p, 'f>, limits: &'a Limits<'a>) -> Run<Self> {
        let first = Rc::new(stepper.initial()?);
        let mut facts = Facts::default();
        for (var, held) in &stepper.lf.known {
            held.note(var, &mut facts);
        }
        for (reg, value) in &stepper.initial {
            let var = Var::Reg(*reg);
            let expr = Expr::Const(value.clone());
            shared::mark(&var, shared::key(&expr, &facts), &mut facts);
            facts::mark_firm(&var, value.truthy(), &mut facts);
            facts.insert(var, value.clone().into());
        }
        let mut walk = Self {
            index: Map::default(),
            points: Vec::new(),
            nodes: Vec::new(),
            queue: VecDeque::new(),
            packs: Map::default(),
            depths: Map::default(),
            hubs: HashSet::new(),
            pending: Set::default(),
            errors: 0,
            stepper,
            limits,
        };
        let key = walk.key(&first);
        walk.reach(first, key, facts);
        Ok(walk)
    }

    fn key(&self, state: &State) -> StateKey {
        let model = self.stepper.lf.model;
        state.key(model.loop_stack.as_ref().map(|(_, link)| link))
    }

    /// Adds what holds on one more path to a state.
    fn reach(&mut self, state: Rc<State>, key: StateKey, facts: Facts) -> usize {
        let next = self.points.len();
        let at = *self.index.entry(key).or_insert(next);
        if at == next {
            self.points.push(Point {
                state,
                facts: Rc::new(facts),
                node: None,
                queued: true,
            });
            self.queue.push_back(at);
            return at;
        }
        let point = &mut self.points[at];
        if *point.facts == facts {
            return at;
        }
        let merged = facts::meet(&point.facts, &facts, &mut self.stepper.lf.merged);
        if merged != *point.facts {
            point.facts = Rc::new(merged);
            if !std::mem::replace(&mut point.queued, true) {
                match point.node {
                    Some(_) => self.queue.push_front(at),
                    None => self.queue.push_back(at),
                }
            }
        }
        at
    }

    fn run(&mut self) -> Run<Result<(), Restart>> {
        let mut places = HashSet::new();
        let (mut known_places, mut plateau) = (0, 0);
        let mut steps = 0_usize;
        let mut reported = Instant::now();
        while self.nodes.len() < self.limits.states
            && let Some(at) = self.queue.pop_front()
        {
            if self.stepper.lf.dump.is_replaced() {
                return Err(Stop::Fatal(Replaced.into()));
            }
            self.points[at].queued = false;
            let index = match self.points[at].node {
                Some(index) => index,
                None => {
                    if self.step(at)?.is_err() {
                        return Ok(Err(Restart));
                    }
                    places.insert(self.points[at].state.place());
                    if self.nodes.len().is_multiple_of(5000) {
                        plateau = if places.len() == known_places {
                            plateau + 1
                        } else {
                            0
                        };
                        known_places = places.len();
                        if plateau == 5 {
                            // The same code in ever more states.
                            break;
                        }
                    }
                    if self.stepper.lf.walk_only && self.errors > MAX_ERRORS {
                        break;
                    }
                    self.nodes.len() - 1
                }
            };
            steps += 1;
            if steps.is_multiple_of(256) {
                self.limits.deadline.remaining().map_err(Stop::Fatal)?;
                if reported.elapsed() >= Duration::from_secs(1) {
                    reported = Instant::now();
                    let lf = &self.stepper.lf;
                    progress!(
                        "[*] walk progress: proto {}, {} states visited ({} pending), {steps} steps processed",
                        lf.dump.name_of(&lf.proto),
                        self.nodes.len(),
                        self.queue.len()
                    );
                }
            }
            if steps > self.limits.states.saturating_mul(20) {
                break;
            }
            if self.stepper.lf.stack_base.is_some()
                && self.nodes.len() > STACK_STATES
                && !self.stepper.carried.is_empty()
            {
                self.stepper.carried.clear();
                self.stepper.ignore_carried = true;
                self.stepper.lf.stack_base = None;
                self.stepper.lf.jump_regs.clear();
                return Ok(Err(Restart));
            }
            if self.follow(at, index).is_err() {
                return Ok(Err(Restart));
            }
        }
        let lf = &mut self.stepper.lf;
        let needed = lf.needed.difference(&lf.jump_regs);
        self.pending.extend(needed);
        if self.pending.is_empty() {
            return Ok(Ok(()));
        }
        lf.jump_regs.extend(&self.pending);
        Ok(Err(Restart))
    }

    /// Runs the instruction at a state.
    fn step(&mut self, at: usize) -> Run<Result<(), Restart>> {
        let Point { state, facts, .. } = &self.points[at];
        let state = Rc::clone(state);
        self.stepper.lf.facts = Rc::clone(facts);
        let pc = state.pc.as_int().unwrap_or_default();
        let prefix = format!("{pc}_{}_", self.nodes.len());
        let node = match self.stepper.step(&state, &prefix) {
            Ok(node) => node,
            Err(Stop::Unsupported(reason)) => {
                self.errors += 1;
                Node {
                    error: Some(reason),
                    ..Node::default()
                }
            }
            Err(stop) => return Err(stop),
        };
        let found = std::mem::take(&mut self.stepper.found_carried);
        let changed = std::mem::take(&mut self.stepper.lf.selectors_changed);
        if found || changed {
            return Ok(Err(Restart));
        }
        self.points[at].node = Some(self.nodes.len());
        self.nodes.push((at, node));
        Ok(Ok(()))
    }

    /// Goes on to the states that an instruction leads to with what is known
    /// before it.
    fn follow(&mut self, at: usize, index: usize) -> Result<(), Restart> {
        let Point { state, facts, .. } = &self.points[at];
        let (from, facts) = (Rc::clone(state), Rc::clone(facts));
        self.stepper.lf.place = from.place();
        let edges = loop {
            let node = &mut self.nodes[index].1;
            let lf = &mut self.stepper.lf;
            let mut edges = Vec::new();
            if !propagate(node, Facts::clone(&facts), &mut Vec::new(), &mut edges, lf) {
                return Err(Restart);
            }
            let tests = std::mem::take(&mut lf.new_tests);
            if tests.is_empty() {
                break edges;
            }
            for (path, side) in tests {
                let part_of_script = self.is_own_test(index, &path, side)?;
                let key = (from.place(), path);
                self.stepper.lf.tests.insert(key, part_of_script);
            }
        };
        for Edge { state, facts, leaf } in edges {
            let (next, error) = match self.arrive(&from, &state, &facts)? {
                Arrival::State(state) => {
                    let key = self.key(&state);
                    self.join_packs(&key)?;
                    (Some(self.reach(state, key, facts)), None)
                }
                Arrival::Error(error) => (None, Some(error)),
                Arrival::Waits => continue,
            };
            let leaf = self.nodes[index].1.leaf(&leaf);
            leaf.next = next;
            leaf.error = error;
        }
        Ok(())
    }

    /// Whether a test that always goes to one side is part of the script.
    /// Luraph's own ones pick the key that the code from there on is decrypted
    /// with: both sides start with that, and only one gets it right.
    fn is_own_test(&mut self, index: usize, path: &[bool], side: bool) -> Result<bool, Restart> {
        let test = self.nodes[index].1.leaf(path);
        let (then, other) = (&test.then, &test.other);
        let (taken, left) = if side { (then, other) } else { (other, then) };
        let next = |node: &Option<Box<Node>>| match node.as_deref() {
            Some(Node {
                outcome: Outcome::Next(state),
                ..
            }) => Some(Rc::clone(state)),
            _ => None,
        };
        let (taken, left) = (next(taken), next(left));
        let mut decrypted: Option<Map<_, Val>> = None;
        for state in [left, taken].into_iter().flatten() {
            let code = self.stepper.decrypts(&state);
            let found = std::mem::take(&mut self.stepper.found_carried);
            let changed = std::mem::take(&mut self.stepper.lf.selectors_changed);
            if found || changed {
                return Err(Restart);
            }
            let Some(code) = code else {
                return Ok(false);
            };
            if let Some(other) = &decrypted {
                let is_same = |(slot, value): (_, &Val)| {
                    other.get(slot).is_none_or(|other| other.same(value))
                };
                return Ok(code.iter().all(is_same));
            }
            decrypted = Some(code);
        }
        Ok(true)
    }

    /// A state that the instruction at `from` leads to, with what the facts
    /// tell about it.
    fn arrive(&mut self, from: &State, to: &Rc<State>, facts: &Facts) -> Result<Arrival, Restart> {
        let lf = &mut self.stepper.lf;
        let mut state = Rc::clone(to);
        if to.pc.as_int().is_none() || to.mode.as_int().is_none() {
            let mut registers: BTreeSet<i64> = BTreeSet::new();
            for expr in [&to.pc, &to.mode]
                .into_iter()
                .filter_map(|value| value.sym())
            {
                registers.extend(expr.registers());
            }
            registers.retain(|reg| !lf.jump_regs.contains(reg));
            if !registers.is_empty() && lf.stack_base.is_some() {
                self.pending.extend(registers);
                return Ok(Arrival::Waits);
            }
            let resolve = |value: &Val| match value {
                Val::Expr(expr) => facts::eval(expr, facts).and_then(|fact| fact.int()),
                value => value.as_int(),
            };
            let (Some(mode), Some(pc)) = (resolve(&to.mode), resolve(&to.pc)) else {
                registers.retain(|reg| {
                    let fact = facts::eval(&super::value::reg(*reg), facts);
                    lf.integers.contains(reg)
                        && (lf.merged.contains(reg)
                            || fact.is_some_and(|fact| fact.int().is_some()))
                });
                if !registers.is_empty() {
                    lf.jump_regs.extend(registers);
                    return Err(Restart);
                }
                return Ok(Arrival::Error(format!(
                    "symbolic next pc/mode: {} / {}",
                    val_text(&to.pc),
                    val_text(&to.mode)
                )));
            };
            state = Rc::new(State {
                mode: Val::int(mode),
                pc: Val::int(pc),
                ..State::clone(to)
            });
        }
        if !state.carried.is_empty()
            && let Some(error) = self.deepen(from, &state)
        {
            return Ok(Arrival::Error(error));
        }
        let lf = &self.stepper.lf;
        let mut jumps: BTreeMap<_, _> = state.jumps.iter().cloned().collect();
        let mut changed = false;
        for reg in lf.carriers.intersection(&lf.jump_regs) {
            if let Some(value) = facts.get(&Var::Reg(*reg)).and_then(Fact::int) {
                let before = jumps.insert(*reg, Val::int(value));
                changed |= before.and_then(|before| before.as_int()) != Some(value);
            }
        }
        if changed {
            state = Rc::new(State {
                jumps: jumps.into_iter().collect(),
                ..State::clone(&state)
            });
        }
        Ok(Arrival::State(state))
    }

    /// Notes the stack pointer of a state. An error if the place has had too
    /// many: unlifted code between may leave values on the stack.
    fn deepen(&mut self, from: &State, to: &State) -> Option<String> {
        let goes_on = to.pc.as_int() == from.pc.as_int().map(|pc| pc + 1);
        if !goes_on && !from.carried.is_empty() && is_lower(to, from) {
            self.hubs.insert(from.place());
        }
        let top = self.stepper.stack_pointer(&to.carried);
        let key = self.key(to);
        let seen = self.depths.entry((to.place(), key.jumps)).or_default();
        if !seen.contains(&top)
            && seen.len() >= self.limits.depths
            && !self.hubs.contains(&to.place())
        {
            let text = |top: &Option<i64>| top.map_or("nil".to_owned(), |top| top.to_string());
            let seen: Vec<_> = seen.iter().map(text).collect();
            return Some(format!(
                "stack depth {} at {} (seen {})",
                text(&top),
                to.place_name(),
                seen.join(", ")
            ));
        }
        seen.insert(top);
        None
    }

    /// Paths may join with different lists in a register. Where such a list
    /// was overwritten, the states differ for nothing.
    fn join_packs(&mut self, key: &StateKey) -> Result<(), Restart> {
        let place = (key.mode.clone(), key.pc.clone());
        let spot = (place, key.depth, key.jumps.clone());
        let known = self.packs.entry(spot).or_insert_with(|| key.packs.clone());
        if *known == key.packs {
            return Ok(());
        }
        let lf = &mut self.stepper.lf;
        let only_first = known.iter().filter(|pack| !key.packs.contains(pack));
        let only_second = key.packs.iter().filter(|pack| !known.contains(pack));
        let bad: Vec<_> = only_first
            .chain(only_second)
            .filter(|pack| lf.killed.contains(pack) && !lf.unstable.contains(pack))
            .cloned()
            .collect();
        if bad.is_empty() {
            return Ok(());
        }
        lf.unstable.extend(bad);
        Err(Restart)
    }

    /// Goes over the function once more, now that all is known about it, for
    /// what it and its closures do with the variables they share.
    fn note(&mut self) -> Summary {
        self.stepper.lf.notes = Some(Notes::default());
        for (at, node) in &mut self.nodes {
            let facts = Facts::clone(&self.points[*at].facts);
            let lf = &mut self.stepper.lf;
            lf.place = self.points[*at].state.place();
            propagate(node, facts, &mut Vec::new(), &mut Vec::new(), lf);
        }
        self.stepper.lf.new_tests.clear();
        shared::conclude(&mut self.stepper.lf)
    }

    fn finish(self) -> Code {
        let Self {
            mut nodes, points, ..
        } = self;
        for (_, node) in &mut nodes {
            node.visit(&mut |leaf| {
                if let Some(next) = leaf.next {
                    leaf.outcome = Outcome::Next(Rc::clone(&points[next].state));
                    leaf.next = points[next].node;
                }
            });
        }
        let nodes = nodes.into_iter();
        nodes
            .map(|(at, node)| (Rc::clone(&points[at].state), node))
            .collect()
    }
}
