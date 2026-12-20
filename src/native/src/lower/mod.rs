//! Turns the code of one lifted function, as the symbolic walk left it, into
//! Luau source.

mod cfg;
mod faint;
mod flow;
mod fold;
mod idioms;
pub mod ir;
mod loops;
mod render;
mod simplify;
mod structure;
mod variables;

pub use faint::is_random;
pub use ir::{Func, Name, Op, UnOp, Up, Val as Constant, number_text};
pub use render::{constant as constant_text, quote};

use anyhow::{Error, Result};
use ir::{Code, E, Expr, Function, Kind, Stmt};
use simplify::{Map, map_end, map_expr, map_multi, map_stmt, plain_target};
use std::collections::{HashMap, HashSet};
use std::env;
use std::rc::Rc;

pub struct Lowered {
    pub lines: Vec<String>,
    pub params: Vec<Name>,
    /// Blocks that could not be lifted.
    pub errors: usize,
    /// Jumps that could not be structured.
    pub fallbacks: usize,
}

/// Lifts a child function, given its number and the names of the parent's
/// registers it captures.
pub type Lift<'a> = &'a mut dyn FnMut(usize, &[(i64, Name)]) -> Result<Func>;

struct Children<'a> {
    lift: Lift<'a>,
    error: Option<Error>,
}

impl Map for Children<'_> {
    fn expr(&mut self, expr: &E) -> Option<E> {
        let Expr::Closure(closure) = &**expr else {
            return None;
        };
        if self.error.is_some() {
            return None;
        }
        match (self.lift)(closure.id, &closure.names.borrow()) {
            Ok(function) => Some(Rc::new(Expr::Func(Rc::new(function)))),
            Err(error) => {
                self.error = Some(error);
                None
            }
        }
    }
}

fn lift_children(function: &mut Function, lift: Lift<'_>) -> Result<()> {
    let mut children = Children { lift, error: None };
    let Function { blocks, loops, .. } = function;
    for (_, block) in blocks.iter_mut() {
        for stmt in &mut block.stmts {
            if let Stmt::Assign(assign) = stmt {
                assign.values = map_multi(&assign.values, &mut children);
                for target in &mut assign.targets {
                    if !plain_target(target) {
                        *target = map_expr(target, &mut children);
                    }
                }
            } else {
                map_stmt(stmt, loops, &mut children);
            }
        }
        map_end(block, &mut children);
    }
    children.error.map_or(Ok(()), Err)
}

/// Lowers a function. `prefix` starts the names of its variables; `upvalues`
/// are the names of those it captured, `fixed` the ones that never change.
pub fn run(
    code: Code,
    prefix: &str,
    upvalues: &HashMap<Up, Name>,
    fixed: &HashSet<Up>,
    lift: Lift<'_>,
) -> Result<Lowered> {
    let mut function = cfg::build(code);
    function.fixed.clone_from(fixed);
    if env::var_os("DEVIRT_NO_MERGE").is_none_or(|value| value.is_empty()) {
        cfg::skip_empty(&mut function);
        cfg::merge_equivalent(function.entry, &mut function.blocks);
        // Copies of the same code that compute with different numbers.
        while faint::sweep(&mut function) {
            cfg::skip_empty(&mut function);
            cfg::merge_equivalent(function.entry, &mut function.blocks);
        }
    }
    cfg::thread_empty(&mut function);
    loops::recognize(&mut function);
    cfg::thread_empty(&mut function);
    simplify::prepare(&mut function);
    faint::run(&mut function);
    simplify::run(&mut function);
    // Calls show what they call only now.
    while faint::run(&mut function) {
        simplify::run(&mut function);
    }
    cfg::join_conditions(&mut function.blocks);
    let mut own = variables::rename(&mut function, prefix);
    lift_children(&mut function, lift)?;
    faint::drop_unread(&mut function);

    let blocks = function.blocks.iter();
    let errors = blocks
        .filter(|(_, block)| block.kind == Kind::Error)
        .count();
    let structured = structure::run(&mut function, &mut own);
    let loops = &mut function.loops;
    let mut body = structure::cleanup(structured.body, false);
    idioms::drop_blank_branches(&mut body);
    flow::decided(&mut body, loops);
    idioms::vararg_tables(&mut body, loops);
    flow::merge_tails(&mut body, loops);
    // Values in their places let more `if`s pick a value, and the other way:
    // a round for each level of nesting.
    let mut size = usize::MAX;
    for _round in 0..8 {
        body = idioms::and_or(body, loops);
        body = idioms::fold_single_use(body, loops);
        let now = idioms::size(&body);
        if now >= size {
            break;
        }
        size = now;
    }
    idioms::assign_together(&mut body, loops);
    flow::flatten(&mut body);
    flow::early_breaks(&mut body);
    for _ in 0..2 {
        // Simpler conditions show more loops.
        flow::while_cond(&mut body);
        flow::strip_trailing_continue(&mut body);
        idioms::conditions(&mut body);
    }
    idioms::crashes(&mut body, loops);
    flow::strip_trailing_return(&mut body);
    flow::guards(&mut body);
    flow::join_branches(&mut body);
    idioms::loop_vars(&mut body, loops);
    flow::strip_trailing_return(&mut body);
    variables::declare(&mut body, loops, &own);
    body = variables::limit_locals(body, loops, 0);
    body = variables::merge_declarations(body, loops);
    let params = variables::extract_params(&mut body, loops);
    Ok(Lowered {
        lines: render::Renderer::new(upvalues, loops).block(&body, ""),
        params,
        errors,
        fallbacks: structured.fallbacks,
    })
}
