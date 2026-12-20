//! The walk's code in the form the lowering takes.

use super::code::{FrameCall, Node, Outcome, Stmt};
use super::lifter::ARRAYS;
use super::value::*;
use super::walk::Code;
use crate::lower::ir::{self, Capture, End, Tree};
use crate::lower::{Constant, Name, Op, constant_text};
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::rc::Rc;

struct Writer<'a> {
    /// Registers that closures share.
    captured: &'a Set<i64>,
    closures: Vec<Rc<Closure>>,
    written: Map<usize, Rc<ir::Closure>>,
    /// Every close is distinct.
    closes: usize,
}

/// The code for the lowering, with the closures it numbers. `arrays` are the
/// tables that the function keeps ranges of registers in, `initial` the values
/// that registers have from the start.
pub fn function(
    code: Code,
    captured: &Set<i64>,
    arrays: &BTreeSet<i64>,
    initial: &BTreeMap<i64, Val>,
) -> (ir::Code, Vec<Rc<Closure>>) {
    let mut writer = Writer {
        captured,
        closures: Vec::new(),
        written: Map::default(),
        closes: 0,
    };
    let mut nodes: Vec<_> = code
        .into_iter()
        .map(|(state, node)| {
            let place = state.place_name();
            let tree = writer.tree(&node, &place);
            (Name::from(place), tree)
        })
        .collect();
    if let Some((_, entry)) = nodes.first_mut() {
        let set = |reg: i64, value: ir::E| ir::Stmt::Set(Rc::new(ir::Expr::Reg(reg)), value);
        let tables = arrays.iter().map(|base| {
            let table = ir::Expr::NewTable(Vec::new());
            set(ARRAYS + base, Rc::new(table))
        });
        let values = initial.iter().filter(|(_, value)| !value.is_nil());
        let values = values.map(|(reg, value)| set(*reg, writer.val(value)));
        let start: Vec<_> = tables.chain(values).collect();
        entry.stmts.splice(..0, start);
    }
    (ir::Code { entry: 0, nodes }, writer.closures)
}

fn number(value: f64) -> Constant {
    match whole(value) {
        Some(int) => Constant::Int(int),
        None => Constant::Float(value),
    }
}

fn constant(value: &Val) -> Option<Constant> {
    Some(match value {
        Val::Nil => Constant::Nil,
        Val::Bool(value) => Constant::Bool(*value),
        Val::Num(value) => number(*value),
        Val::Str(text) => Constant::Bytes(Rc::clone(text)),
        _ => return None,
    })
}

fn other(value: String, source: String) -> ir::Expr {
    ir::Expr::Other(value.into(), source.into())
}

/// `Vector3.new(...)` with the shortest numbers for the same 32-bit floats.
fn vector(parts: &[f64; 3]) -> String {
    if parts.iter().all(|part| *part == 0.0) {
        return "Vector3.zero".to_owned();
    }
    if parts.iter().all(|part| *part == 1.0) {
        return "Vector3.one".to_owned();
    }
    let text = |part: &f64| {
        let single = *part as f32;
        let short = if f64::from(single) == *part {
            single.to_string().parse().unwrap_or(*part)
        } else {
            *part
        };
        constant_text(&number(short))
    };
    let parts: Vec<_> = parts.iter().map(text).collect();
    format!("Vector3.new({})", parts.join(", "))
}

impl Writer<'_> {
    fn tree(&mut self, mut node: &Node, place: &str) -> Tree {
        let mut stmts = Vec::new();
        let end = loop {
            self.stmts(&node.stmts, &mut stmts);
            if let Some(error) = &node.error {
                break End::Error(format!("{error} (at {place})"));
            }
            let Some(condition) = &node.condition else {
                break self.end(&node.outcome, node.next);
            };
            match node.decided {
                Some(Some(side)) => {
                    let side = if side { &node.then } else { &node.other };
                    match side {
                        Some(side) => node = side,
                        None => break End::None,
                    }
                }
                Some(None) => {
                    let condition = self.expr(condition);
                    let sides = [&node.then, &node.other].map(|side| match side {
                        Some(side) => self.tree(side, place),
                        None => Tree {
                            stmts: Vec::new(),
                            end: End::None,
                        },
                    });
                    break End::Branch(condition, Box::new(sides));
                }
                // Nothing leads here.
                None => break End::None,
            }
        };
        Tree { stmts, end }
    }

    fn end(&mut self, outcome: &Outcome, next: Option<usize>) -> End {
        match (outcome, next) {
            (Outcome::None, _) => End::None,
            (Outcome::Next(_), Some(next)) => End::Next(next),
            (Outcome::Next(state), None) => {
                End::Error(format!("unexplored successor {}", state.place_name()))
            }
            (Outcome::Return(values), _) => End::Return(self.args(values)),
            (Outcome::Crash, _) => End::Crash,
        }
    }

    fn stmts(&mut self, stmts: &[Stmt], out: &mut Vec<ir::Stmt>) {
        for stmt in stmts {
            out.push(match stmt {
                Stmt::Assign { jump: true, .. } => continue,
                Stmt::Assign { target, value, .. } => {
                    ir::Stmt::Set(self.expr(target), self.expr(value))
                }
                Stmt::Call {
                    frame: FrameCall::Writes(writes),
                    ..
                } if !writes.is_empty() => {
                    for (reg, value) in writes {
                        let target = Rc::new(ir::Expr::Reg(*reg));
                        out.push(ir::Stmt::Set(target, self.val(value)));
                    }
                    continue;
                }
                Stmt::Call {
                    temp, func, args, ..
                } => ir::Stmt::Invoke(Rc::clone(temp), self.expr(func), self.args(args)),
                Stmt::SetList {
                    table,
                    start,
                    values,
                } => ir::Stmt::SetList(self.expr(table), *start, self.args(values)),
                // Luraph closes whole ranges of registers.
                Stmt::Close(reg) if !self.captured.contains(reg) => continue,
                Stmt::Close(reg) => {
                    self.closes += 1;
                    ir::Stmt::Close(*reg, self.closes)
                }
            });
        }
    }

    fn tail(tail: &Tail) -> ir::Tail {
        match tail {
            Tail::Temp(temp, start) => ir::Tail::Temp(Rc::clone(temp), *start),
            Tail::Vararg(start) => ir::Tail::Vararg(*start),
        }
    }

    fn args(&mut self, args: &Args) -> ir::Multi {
        ir::Multi {
            items: args.items.iter().map(|item| self.expr(item)).collect(),
            tail: args.tail.as_ref().map(Self::tail),
        }
    }

    fn val(&mut self, value: &Val) -> ir::E {
        Rc::new(match value {
            Val::Expr(expr) => return self.expr(expr),
            Val::Builtin(name) => ir::Expr::Global(Rc::clone(name)),
            Val::Env => ir::Expr::Global("_ENV".into()),
            Val::List(list) => self.list(list),
            value => match constant(value) {
                Some(value) => ir::Expr::Const(value),
                None => other(val_text(value), "nil --[[ a value of the VM ]]".to_owned()),
            },
        })
    }

    fn list(&mut self, list: &List) -> ir::Expr {
        ir::Expr::Pack(ir::Multi {
            items: list
                .items
                .borrow()
                .iter()
                .map(|item| self.val(item))
                .collect(),
            tail: list.tail.as_ref().map(Self::tail),
        })
    }

    fn expr(&mut self, expr: &E) -> ir::E {
        Rc::new(match &**expr {
            Expr::Const(value) => return self.val(value),
            Expr::Reg(reg) if reg.unsigned => {
                let words = ir::Expr::Const(ir::Val::Int(1 << 32));
                ir::Expr::Bin(Op::Mod, Rc::new(ir::Expr::Reg(reg.n)), Rc::new(words))
            }
            Expr::Reg(reg) => ir::Expr::Reg(reg.n),
            Expr::Pseudo(name, depth) => ir::Expr::Pseudo(Rc::clone(name), *depth),
            Expr::Global(name) => ir::Expr::Global(Rc::clone(name)),
            Expr::FrameArg => ir::Expr::Global(FRAME_ARG.into()),
            Expr::Upval(up) => ir::Expr::Upval(*up),
            Expr::Index(object, key) => ir::Expr::Index(self.expr(object), self.expr(key)),
            Expr::Bin(op, a, b) => ir::Expr::Bin(*op, self.expr(a), self.expr(b)),
            Expr::Un(op, a) => ir::Expr::Un(*op, self.expr(a)),
            Expr::TempVal(temp, index) => ir::Expr::TempVal(Rc::clone(temp), *index),
            Expr::Vararg(index) => ir::Expr::Vararg(*index),
            Expr::Count(tail) => ir::Expr::Count(Self::tail(tail)),
            Expr::List(list) => self.list(list),
            Expr::Closure(closure) => ir::Expr::Closure(self.closure(closure)),
            Expr::NewTable(items) => {
                let items = items.iter().map(|(key, value)| {
                    let key = key.as_ref().map(|key| self.expr(key));
                    (key, self.expr(value))
                });
                ir::Expr::NewTable(items.collect())
            }
            Expr::GenIter(args) => ir::Expr::GenIter(args.as_ref().map(|args| self.args(args))),
            Expr::Missing(_) => other(
                expr_text(expr),
                "nil --[[ constant not decoded ]]".to_owned(),
            ),
            Expr::Unresolved(_) => other(
                expr_text(expr),
                "nil --[[ read through an unresolved table ]]".to_owned(),
            ),
            Expr::Opaque(kind, source) if source.is_empty() => {
                other(expr_text(expr), format!("nil --[[ {kind} ]]"))
            }
            Expr::Opaque(_, source) => ir::Expr::Other(Rc::clone(source), Rc::clone(source)),
            Expr::Vector(parts) => other(expr_text(expr), vector(parts)),
            Expr::BoxPart(..) => {
                other(expr_text(expr), "nil --[[ part of an upvalue ]]".to_owned())
            }
        })
    }

    fn closure(&mut self, closure: &Rc<Closure>) -> Rc<ir::Closure> {
        let address = Rc::as_ptr(closure) as usize;
        if let Some(known) = self.written.get(&address) {
            return Rc::clone(known);
        }
        let mut captures = Vec::new();
        let mut pseudos = HashSet::new();
        for value in &closure.upvalues {
            match value {
                Val::RegBox(reg) => captures.push(Capture::Box(*reg)),
                Val::Table(_) => captures.extend(register_box(value).map(Capture::Table)),
                Val::Expr(expr) => {
                    captures.extend(expr.reg().map(Capture::Value));
                    expr.any(&mut |part| {
                        if let Expr::Pseudo(name, depth) = part {
                            pseudos.insert((Rc::clone(name), *depth));
                        }
                        false
                    });
                }
                _ => {}
            }
        }
        let mut pseudos: Vec<_> = pseudos.into_iter().collect();
        pseudos.sort_unstable();
        let frame = closure.frame.borrow();
        let frame: BTreeSet<i64> = closure
            .numbered()
            .filter(|(_, value)| matches!(value, Val::Regs))
            .filter_map(|(index, _)| frame.get(&index))
            .flatten()
            .copied()
            .collect();
        let written = Rc::new(ir::Closure::new(
            self.closures.len(),
            expr_text(&Expr::Closure(Rc::clone(closure))).into(),
            captures,
            frame.into_iter().collect(),
            closure.evaluated.get(),
            pseudos,
        ));
        self.closures.push(Rc::clone(closure));
        self.written.insert(address, Rc::clone(&written));
        written
    }
}
