//! The code of the function being lifted: one tree of statements, branches and
//! outcomes for every instruction at every state the walk reaches.

use super::ast::Decl;
use super::value::*;
use crate::lower::Name;
use std::collections::BTreeMap;
use std::rc::Rc;

/// A call that got the caller's register file, as `facts::frame_call` ran it.
#[derive(Clone, Debug, Default)]
pub enum FrameCall {
    #[default]
    Unknown,
    /// Its effect on the registers is not known.
    Fails,
    Writes(BTreeMap<i64, Val>),
}

#[derive(Clone, Debug)]
pub enum Stmt {
    Assign {
        target: E,
        value: E,
        /// Only moves the state machine: not part of the script.
        jump: bool,
    },
    /// Keeps all results of a call in a temp.
    Call {
        temp: Name,
        func: E,
        args: Args,
        frame: FrameCall,
    },
    /// `table[start], table[start + 1], ... = values`
    SetList { table: E, start: i64, values: Args },
    /// The end of a captured register's scope.
    Close(i64),
}

impl Stmt {
    pub fn assign(target: E, value: E) -> Self {
        Self::Assign {
            target,
            value,
            jump: false,
        }
    }
}

/// An instruction boundary.
#[derive(Clone, Debug)]
pub struct State {
    /// Which dispatch loop runs, and the instruction.
    pub mode: Val,
    pub pc: Val,
    /// The stack of enclosing for loops.
    pub loops: Val,
    /// Known values of registers that decide where code goes.
    pub jumps: Vec<(i64, Val)>,
    /// Packed lists in registers, as long as nothing read them.
    pub packs: Vec<(i64, Rc<List>)>,
    /// Locals of the interpreter that last longer than an instruction.
    pub carried: Vec<(Decl, Val)>,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum CarriedKey {
    Regs,
    Env,
    Table(Option<i64>),
    Text(Name),
    Value(Option<Key>),
}

/// States with equal keys are the same.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct StateKey {
    pub mode: Option<Key>,
    pub pc: Option<Key>,
    pub depth: i64,
    pub jumps: Vec<(i64, Option<Key>)>,
    pub packs: Vec<(i64, Name)>,
    pub carried: Vec<(Decl, CarriedKey)>,
}

/// Like `Key::of`, with expressions by identity.
pub fn identity(value: &Val) -> Option<Key> {
    match value {
        Val::Expr(expr) => Some(Key::Ref(Rc::as_ptr(expr) as usize)),
        value => Key::of(value).ok().flatten(),
    }
}

impl CarriedKey {
    fn of(value: &Val) -> Self {
        match value {
            Val::Regs => Self::Regs,
            Val::Env => Self::Env,
            Val::Table(table) => Self::Table(table.tid),
            Val::Builtin(name) => Self::Text(Rc::clone(name)),
            Val::Expr(expr) => Self::Text(expr_text(expr).into()),
            value => Self::Value(identity(value)),
        }
    }
}

/// A dispatch loop and an instruction.
pub type Place = (Option<Key>, Option<Key>);

impl State {
    pub fn place(&self) -> Place {
        (identity(&self.mode), identity(&self.pc))
    }

    /// The place, for messages.
    pub fn place_name(&self) -> String {
        format!("{}:{}", val_text(&self.mode), val_text(&self.pc))
    }

    /// `link` is the field of an entry of the loop stack with the next one.
    pub fn key(&self, link: Option<&Key>) -> StateKey {
        let mut depth = 0;
        let mut loops = self.loops.clone();
        while let Val::Table(entry) = &loops {
            if let Some(own) = entry.depth() {
                depth = own;
                break;
            }
            depth += 1;
            loops = link.map_or(Val::Nil, |link| entry.get(link));
        }
        StateKey {
            mode: identity(&self.mode),
            pc: identity(&self.pc),
            depth,
            jumps: self
                .jumps
                .iter()
                .map(|(reg, value)| (*reg, identity(value)))
                .collect(),
            packs: self
                .packs
                .iter()
                .map(|(reg, list)| (*reg, list_shape(list)))
                .collect(),
            carried: self
                .carried
                .iter()
                .map(|(decl, value)| (*decl, CarriedKey::of(value)))
                .collect(),
        }
    }
}

#[derive(Debug, Default)]
pub enum Outcome {
    #[default]
    None,
    Next(Rc<State>),
    Return(Args),
    Crash,
}

#[derive(Debug, Default)]
pub struct Node {
    pub stmts: Vec<Stmt>,
    pub condition: Option<E>,
    pub then: Option<Box<Self>>,
    pub other: Option<Box<Self>>,
    pub outcome: Outcome,
    /// The only side of the branch that is ever taken; `Some(None)` if both
    /// are, `None` if the branch was never reached.
    pub decided: Option<Option<bool>>,
    pub error: Option<String>,
    /// The number of the instruction it leads to.
    pub next: Option<usize>,
}

impl Node {
    pub fn leaf(&mut self, path: &[bool]) -> &mut Self {
        let mut node = self;
        for &side in path {
            let child = if side {
                &mut node.then
            } else {
                &mut node.other
            };
            node = child.as_mut().expect("a path of this tree");
        }
        node
    }

    /// Every node of the tree.
    pub fn visit(&mut self, action: &mut impl FnMut(&mut Self)) {
        action(self);
        for child in [&mut self.then, &mut self.other].into_iter().flatten() {
            child.visit(action);
        }
    }
}

/// The path of one run through an instruction: the side taken at each branch,
/// with the branch's condition and place in the code, then the code.
#[derive(Debug)]
pub struct Path {
    pub branches: Vec<Branch>,
    pub out: Vec<Stmt>,
    pub outcome: Outcome,
}

#[derive(Clone, Debug)]
pub struct Branch {
    pub at: usize,
    pub condition: E,
    pub taken: bool,
}

/// Joins the paths of an instruction, which share their first `depth`
/// branches; statements before `start` are in the tree already.
pub fn build_tree(mut paths: Vec<Path>, depth: usize, start: usize) -> Node {
    let first = &mut paths[0];
    let Some(branch) = first.branches.get(depth).cloned() else {
        let first = paths.swap_remove(0);
        return Node {
            stmts: first.out.into_iter().skip(start).collect(),
            outcome: first.outcome,
            ..Node::default()
        };
    };
    let stmts = first.out[start.min(branch.at)..branch.at].to_vec();
    let (then, other): (Vec<_>, Vec<_>) = paths
        .into_iter()
        .partition(|path| path.branches.get(depth).is_some_and(|branch| branch.taken));
    let side = |paths: Vec<Path>| {
        (!paths.is_empty()).then(|| Box::new(build_tree(paths, depth + 1, branch.at)))
    };
    Node {
        stmts,
        condition: Some(branch.condition),
        then: side(then),
        other: side(other),
        ..Node::default()
    }
}
