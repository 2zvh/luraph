//! Rewrites the branches and loops of structured code the way people write
//! them: loop conditions, early exits, guard clauses.

use super::ir::*;
use super::render::Renderer;
use super::simplify::calls;
use super::structure::{is_terminal, negate};
use super::variables::nested_mut;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

/// Inside `if x then` and its `else`, another test of `x` is decided while
/// nothing writes `x`: only the branch it takes stays. Variables that nested
/// functions mention are left alone, since a call may change them.
pub fn decided(body: &mut Vec<Stmt>, loops: &Loops) {
    let mut captured = HashSet::new();
    super::idioms::words(body, loops, &mut captured);
    decide(body, &HashMap::new(), &captured);
}

/// The variable a condition tests, and whether it holds when it is true.
fn tested(cond: &E) -> Option<(&Name, bool)> {
    match &**cond {
        Expr::Local(name) => Some((name, true)),
        Expr::Un(UnOp::Not, inner) => inner.local().map(|name| (name, false)),
        _ => None,
    }
}

/// Every variable a statement writes, nested ones too.
fn written(stmt: &Stmt, found: &mut Vec<Name>) {
    match stmt {
        Stmt::Assign(assign) => found.extend(
            assign
                .targets
                .iter()
                .filter_map(|target| target.local().cloned()),
        ),
        Stmt::Temp(name, _) => found.push(Rc::clone(name)),
        Stmt::Local(names) => found.extend(names.iter().cloned()),
        Stmt::Loop(LoopKind::For(variable, _), _) => found.extend(variable.local().cloned()),
        Stmt::Loop(LoopKind::ForIn(variables, _), _) => found.extend(
            variables
                .iter()
                .filter_map(|variable| variable.local().cloned()),
        ),
        _ => {}
    }
    for inner in super::variables::nested(stmt) {
        for stmt in inner {
            written(stmt, found);
        }
    }
}

fn decide(stmts: &mut Vec<Stmt>, known: &HashMap<Name, bool>, captured: &HashSet<Name>) {
    let mut known = known.clone();
    let mut out = Vec::with_capacity(stmts.len());
    let forget = |stmt: &Stmt, known: &mut HashMap<Name, bool>| {
        let mut changed = Vec::new();
        written(stmt, &mut changed);
        for name in &changed {
            known.remove(name);
        }
    };
    for mut stmt in std::mem::take(stmts) {
        match &mut stmt {
            Stmt::If(cond, then, other) => {
                let test = tested(cond).map(|(name, holds)| (Rc::clone(name), holds));
                if let Some((name, holds)) = &test
                    && let Some(&value) = known.get(name)
                {
                    let mut taken = std::mem::take(if value == *holds { then } else { other });
                    decide(&mut taken, &known, captured);
                    for stmt in &taken {
                        forget(stmt, &mut known);
                    }
                    out.extend(taken);
                    continue;
                }
                match test.filter(|(name, _)| !captured.contains(name)) {
                    Some((name, holds)) => {
                        let mut inside = known.clone();
                        inside.insert(Rc::clone(&name), holds);
                        decide(then, &inside, captured);
                        inside.insert(name, !holds);
                        decide(other, &inside, captured);
                    }
                    None => {
                        decide(then, &known, captured);
                        decide(other, &known, captured);
                    }
                }
            }
            // A loop runs its body again after what it writes.
            Stmt::Loop(..) => {
                forget(&stmt, &mut known);
                for inner in nested_mut(&mut stmt) {
                    decide(inner, &known, captured);
                }
            }
            _ => {
                for inner in nested_mut(&mut stmt) {
                    decide(inner, &known, captured);
                }
            }
        }
        forget(&stmt, &mut known);
        out.push(stmt);
    }
    *stmts = out;
}

/// Statements that end both branches of an `if` go after it: the structure
/// copies code that two ways reach.
pub fn merge_tails(stmts: &mut Vec<Stmt>, loops: &Loops) {
    let names = HashMap::new();
    let mut renderer = Renderer::new(&names, loops);
    merge(stmts, &mut renderer);
}

fn merge(stmts: &mut Vec<Stmt>, renderer: &mut Renderer<'_>) {
    let mut out = Vec::with_capacity(stmts.len());
    for mut stmt in std::mem::take(stmts) {
        for inner in nested_mut(&mut stmt) {
            merge(inner, renderer);
        }
        let Stmt::If(cond, then, other) = &mut stmt else {
            out.push(stmt);
            continue;
        };
        let trim = |then: &mut Vec<Stmt>, other: &mut Vec<Stmt>| {
            for branch in [then, other] {
                while branch.pop_if(|stmt| stmt.is_blank()).is_some() {}
            }
        };
        let mut tail = Vec::new();
        trim(then, other);
        while let (Some(a), Some(b)) = (then.last(), other.last())
            && renderer.stmt(a, "") == renderer.stmt(b, "")
        {
            other.pop();
            tail.push(then.pop().expect("checked above"));
            trim(then, other);
        }
        // A branch that only leaves stays: `if c then break end` shapes loops.
        if (then.is_empty() || other.is_empty())
            && tail
                .first()
                .is_some_and(|last| is_terminal(std::slice::from_ref(last)))
        {
            then.extend(tail.iter().rev().cloned());
            other.extend(tail.drain(..).rev());
        }
        if then.is_empty() && !other.is_empty() {
            *cond = negate(cond);
            std::mem::swap(then, other);
        }
        if !then.is_empty() || calls(cond) {
            out.push(stmt);
        }
        out.extend(tail.into_iter().rev());
    }
    *stmts = out;
}

/// Takes a branch that always leaves out of the way of the other one:
/// `if c then return else ... end` as `if c then return end ...`.
pub fn flatten(stmts: &mut Vec<Stmt>) {
    let mut out = Vec::with_capacity(stmts.len());
    for mut stmt in std::mem::take(stmts) {
        for inner in nested_mut(&mut stmt) {
            flatten(inner);
        }
        let Stmt::If(cond, then, other) = &mut stmt else {
            out.push(stmt);
            continue;
        };
        if !is_terminal(then) && is_terminal(other) && other.len() == 1 {
            *cond = negate(cond);
            std::mem::swap(then, other);
        }
        let rest = if is_terminal(then) {
            std::mem::take(other)
        } else {
            Vec::new()
        };
        out.push(stmt);
        out.extend(rest);
    }
    *stmts = out;
}

/// `if a then if b then ... end end`: one condition.
pub fn join_branches(stmts: &mut [Stmt]) {
    for stmt in stmts {
        for inner in nested_mut(stmt) {
            join_branches(inner);
        }
        let Stmt::If(cond, then, other) = stmt else {
            continue;
        };
        if let [Stmt::If(_, _, last)] = &then[..]
            && other.is_empty()
            && last.is_empty()
            && let Some(Stmt::If(second, body, _)) = then.pop()
        {
            *cond = bin(Op::And, std::rc::Rc::clone(cond), second);
            *then = body;
        }
    }
}

/// `if c then ... continue end break` at the end of a loop:
/// `if not c then break end ...`.
pub fn early_breaks(stmts: &mut [Stmt]) {
    for stmt in stmts {
        for inner in nested_mut(stmt) {
            early_breaks(inner);
        }
        let Stmt::Loop(_, body) = stmt else {
            continue;
        };
        let mut shown = (0..body.len()).rev().filter(|&at| !body[at].is_blank());
        let (Some(last), Some(at)) = (shown.next(), shown.next()) else {
            continue;
        };
        if matches!(body[last], Stmt::Break)
            && matches!(&body[at], Stmt::If(_, then, other)
                if other.is_empty() && matches!(then.last(), Some(Stmt::Continue)))
        {
            body.truncate(at + 1);
            let Some(Stmt::If(cond, mut then, _)) = body.pop() else {
                unreachable!("checked above");
            };
            then.pop();
            body.push(Stmt::If(negate(&cond), vec![Stmt::Break], Vec::new()));
            body.append(&mut then);
        }
    }
}

/// Is there a `not (a < b)` in a condition? Nobody writes that: the code had
/// the opposite, with an early exit.
fn is_awkward(cond: &E) -> bool {
    match &**cond {
        Expr::Un(UnOp::Not, inner) => matches!(
            **inner,
            Expr::Bin(Op::Lt | Op::Le | Op::Gt | Op::Ge | Op::And | Op::Or, ..)
        ),
        Expr::Bin(Op::And | Op::Or, a, b) => is_awkward(a) || is_awkward(b),
        _ => false,
    }
}

/// The `if` that ends these statements, if it may become an early exit.
fn tail_branch(stmts: &[Stmt]) -> Option<(&E, &[Stmt])> {
    match stmts.last()? {
        Stmt::If(cond, then, other) if other.is_empty() && !is_terminal(then) => Some((cond, then)),
        _ => None,
    }
}

/// Does a `not (a <= b)` end this chain of `if`s at the end of each other?
fn ends_awkward(stmts: &[Stmt]) -> bool {
    tail_branch(stmts).is_some_and(|(cond, then)| {
        is_awkward(cond) && !is_awkward(&negate(cond)) || ends_awkward(then)
    })
}

/// `if not (a <= b) then ... end` at the end of a function or an iteration:
/// `if a <= b then return end ...`. The `if`s around it at the end of each
/// other become early exits too.
pub fn guards(body: &mut Vec<Stmt>) {
    guard(body, &Stmt::Return(None));
}

fn guard(stmts: &mut Vec<Stmt>, exit: &Stmt) {
    while ends_awkward(stmts) {
        let Some(Stmt::If(cond, then, _)) = stmts.pop() else {
            unreachable!("checked above");
        };
        stmts.push(Stmt::If(negate(&cond), vec![exit.clone()], Vec::new()));
        stmts.extend(then);
    }
    let Some((last, before)) = stmts.split_last_mut() else {
        return;
    };
    before.iter_mut().for_each(inner_guards);
    // The branches of the last `if` end where the statements end. An
    // `elseif` stays.
    match last {
        Stmt::If(_, then, other) => {
            guard(then, exit);
            if let [Stmt::If(_, then, other)] = &mut other[..] {
                guard(then, exit);
                guard(other, exit);
            } else {
                guard(other, exit);
            }
        }
        last => inner_guards(last),
    }
}

/// The loops in a statement. A `continue` in `repeat` could skip a variable
/// that its condition reads, which Luau refuses.
fn inner_guards(stmt: &mut Stmt) {
    let repeats = matches!(stmt, Stmt::Loop(LoopKind::Repeat(_), _));
    let is_loop = matches!(stmt, Stmt::Loop(..));
    for inner in nested_mut(stmt) {
        if is_loop && !repeats {
            guard(inner, &Stmt::Continue);
        } else {
            inner.iter_mut().for_each(inner_guards);
        }
    }
}

/// A `continue` of the loop these statements are in?
fn has_continue(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|stmt| match stmt {
        Stmt::Continue => true,
        Stmt::If(_, then, other) => has_continue(then) || has_continue(other),
        _ => false,
    })
}

fn is_break(stmts: &[Stmt]) -> bool {
    matches!(stmts, [Stmt::Break])
}

/// Drops the blanks around a lone `break`.
fn trim_break(stmts: &mut Vec<Stmt>) {
    let mut shown = stmts.iter().filter(|stmt| !stmt.is_blank());
    if matches!((shown.next(), shown.next()), (Some(Stmt::Break), None)) {
        stmts.retain(|stmt| !stmt.is_blank());
    }
}

/// Gives endless loops their condition:
/// - `if c then break end ...` and `if c then ... else break end`: `while`;
/// - `if c then ... continue end break`: `while c`;
/// - `... if c then break end`: `repeat ... until c`.
pub fn while_cond(stmts: &mut [Stmt]) {
    for stmt in stmts {
        for inner in nested_mut(stmt) {
            while_cond(inner);
        }
        let Stmt::Loop(kind @ LoopKind::Forever, body) = stmt else {
            continue;
        };
        let Some(first) = body.iter().position(|stmt| !stmt.is_blank()) else {
            continue;
        };
        if let Stmt::If(_, then, other) = &mut body[first] {
            trim_break(then);
            trim_break(other);
        }
        let last = body
            .iter()
            .rposition(|stmt| !stmt.is_blank())
            .unwrap_or(first);
        let shown = body.iter().filter(|stmt| !stmt.is_blank()).count();
        let before =
            matches!(&body[first], Stmt::If(_, then, other) if is_break(then) || is_break(other));
        let rerun = shown == 2
            && matches!(body[last], Stmt::Break)
            && matches!(&body[first], Stmt::If(_, then, other)
                if other.is_empty() && matches!(then.last(), Some(Stmt::Continue)));
        let after = shown >= 2
            && matches!(&body[last], Stmt::If(_, then, other) if other.is_empty() && is_break(then))
            && !has_continue(&body[..last]);
        if !(before || rerun || after) {
            continue;
        }
        body.retain(|stmt| !stmt.is_blank());
        let test = if before || rerun {
            body.remove(0)
        } else {
            body.remove(shown - 1)
        };
        let Stmt::If(cond, mut then, other) = test else {
            unreachable!("checked above");
        };
        *kind = if rerun && !before {
            then.pop();
            *body = then;
            LoopKind::While(cond)
        } else if !before {
            LoopKind::Repeat(cond)
        } else if is_break(&then) {
            body.splice(0..0, other);
            LoopKind::While(negate(&cond))
        } else {
            body.splice(0..0, then);
            LoopKind::While(cond)
        };
    }
}

/// Removes a `continue` that ends an iteration anyway.
pub fn strip_trailing_continue(stmts: &mut [Stmt]) {
    fn strip(body: &mut Vec<Stmt>) {
        match body.last_mut() {
            Some(Stmt::Continue) => {
                body.pop();
            }
            Some(Stmt::If(_, then, other)) => {
                strip(then);
                strip(other);
            }
            _ => {}
        }
    }
    for stmt in stmts {
        if let Stmt::Loop(_, body) = stmt {
            strip(body);
        }
        for inner in nested_mut(stmt) {
            strip_trailing_continue(inner);
        }
    }
}

/// Removes a bare `return` at the end of a function.
/// A `return` with no values where the function ends anyway: last, or last
/// in a branch of the `if` that ends it. A branch keeps its only statement.
pub fn strip_trailing_return(body: &mut Vec<Stmt>) {
    strip_return(body, 0);
}

fn strip_return(stmts: &mut Vec<Stmt>, keep: usize) {
    let bare = |stmt: &Stmt| matches!(stmt, Stmt::Return(values) if values.as_ref().is_none_or(Multi::is_empty));
    if stmts.len() > keep && stmts.last().is_some_and(bare) {
        stmts.pop();
    }
    match stmts.last_mut() {
        Some(Stmt::If(_, then, other)) => {
            strip_return(then, 1);
            strip_return(other, 1);
        }
        Some(Stmt::Do(inner)) => strip_return(inner, 1),
        _ => {}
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

    fn call(name: &str) -> Stmt {
        let none = Multi {
            items: Vec::new(),
            tail: None,
        };
        Stmt::Call(Rc::new(Expr::Call(global(name), none)))
    }

    fn set(name: &str, value: i64) -> Stmt {
        Stmt::assign(local(name), Rc::new(Expr::Const(Val::Int(value))))
    }

    fn le(a: &str, b: &str) -> E {
        bin(Op::Le, local(a), local(b))
    }

    fn not(expr: E) -> E {
        Rc::new(Expr::Un(UnOp::Not, expr))
    }

    #[test]
    fn takes_an_exit_out_of_the_way() {
        let mut body = vec![Stmt::If(
            local("c"),
            vec![Stmt::Return(None)],
            vec![set("x", 1)],
        )];
        flatten(&mut body);
        assert_eq!(show(&body), "if c then\n\treturn\nend\nx = 1");
    }

    #[test]
    fn writes_a_loop_that_tests_at_its_end() {
        // while true do n += 1; if n > 5 then break else if not f() then continue end break end end
        let more = bin(Op::Gt, local("n"), Rc::new(Expr::Const(Val::Int(5))));
        let test = Stmt::If(not(local("f")), vec![Stmt::Continue], Vec::new());
        let body = vec![
            set("n", 1),
            Stmt::If(more, vec![Stmt::Break], vec![test, Stmt::Break]),
        ];
        let mut stmts = vec![Stmt::Loop(LoopKind::Forever, body)];
        flatten(&mut stmts);
        early_breaks(&mut stmts);
        while_cond(&mut stmts);
        assert_eq!(
            show(&stmts),
            "repeat\n\tn = 1\n\tif n > 5 then\n\t\tbreak\n\tend\nuntil f"
        );
    }

    #[test]
    fn turns_awkward_tests_into_early_exits() {
        // if a then if not (b <= c) then f() end end, at the end of a loop
        let inner = Stmt::If(not(le("b", "c")), vec![call("f")], Vec::new());
        let body = vec![Stmt::If(local("a"), vec![set("x", 1), inner], Vec::new())];
        let mut stmts = vec![Stmt::Loop(LoopKind::Forever, body)];
        guards(&mut stmts);
        assert_eq!(
            show(&stmts),
            "while true do\n\tif not a then\n\t\tcontinue\n\tend\n\tx = 1\n\tif b <= c then\n\t\tcontinue\n\tend\n\tf()\nend"
        );
        // A plain test stays, and `repeat` gets no `continue`.
        let mut plain = vec![Stmt::If(local("a"), vec![call("f")], Vec::new())];
        guards(&mut plain);
        assert_eq!(show(&plain), "if a then\n\tf()\nend");
        let body = vec![Stmt::If(not(le("b", "c")), vec![call("f")], Vec::new())];
        let mut repeats = vec![Stmt::Loop(LoopKind::Repeat(local("d")), body)];
        guards(&mut repeats);
        assert!(!show(&repeats).contains("continue"));
    }

    #[test]
    fn moves_common_tails_after_the_branches() {
        let mut stmts = vec![Stmt::If(
            local("c"),
            vec![set("a", 1), call("f")],
            vec![set("b", 2), call("f")],
        )];
        merge_tails(&mut stmts, &Vec::new());
        assert_eq!(show(&stmts), "if c then\n\ta = 1\nelse\n\tb = 2\nend\nf()");
        // `if c then break end` keeps its exit.
        let mut exits = vec![Stmt::If(
            local("c"),
            vec![Stmt::Break],
            vec![call("g"), Stmt::Break],
        )];
        merge_tails(&mut exits, &Vec::new());
        assert_eq!(
            show(&exits),
            "if c then\n\tbreak\nelse\n\tg()\n\tbreak\nend"
        );
    }

    #[test]
    fn drops_tests_that_are_already_decided() {
        // if v then if v then f() end else if w then v = 1 elseif v then g() end end
        let again = Stmt::If(local("v"), vec![call("f")], Vec::new());
        let other = Stmt::If(
            local("w"),
            vec![set("v", 1)],
            vec![Stmt::If(local("v"), vec![call("g")], Vec::new())],
        );
        let mut stmts = vec![Stmt::If(local("v"), vec![again], vec![other])];
        decided(&mut stmts, &Vec::new());
        assert_eq!(
            show(&stmts),
            "if v then\n\tf()\nelseif w then\n\tv = 1\nend"
        );
        // Not after a write, nor in a loop that writes it.
        let written = vec![
            set("v", 2),
            Stmt::If(local("v"), vec![call("f")], Vec::new()),
        ];
        let looped = Stmt::Loop(
            LoopKind::Forever,
            vec![
                Stmt::If(not(local("v")), vec![call("g")], Vec::new()),
                set("v", 3),
            ],
        );
        let mut stmts = vec![Stmt::If(local("v"), written, vec![looped])];
        let before = show(&stmts);
        decided(&mut stmts, &Vec::new());
        assert_eq!(show(&stmts), before);
    }

    #[test]
    fn drops_returns_where_the_function_ends() {
        let tail = Stmt::If(
            local("c"),
            vec![call("f"), Stmt::Return(None)],
            vec![Stmt::Return(None)],
        );
        let mut stmts = vec![call("g"), tail, Stmt::Return(None)];
        strip_trailing_return(&mut stmts);
        assert_eq!(show(&stmts), "g()\nif c then\n\tf()\nelse\n\treturn\nend");
        // Not before other statements.
        let early = Stmt::If(local("c"), vec![call("f"), Stmt::Return(None)], Vec::new());
        let mut stmts = vec![early, call("g")];
        strip_trailing_return(&mut stmts);
        assert!(show(&stmts).contains("return"));
    }

    #[test]
    fn joins_nested_conditions() {
        let inner = Stmt::If(local("b"), vec![call("f")], Vec::new());
        let mut stmts = vec![Stmt::If(local("a"), vec![inner], Vec::new())];
        join_branches(&mut stmts);
        assert_eq!(show(&stmts), "if a and b then\n\tf()\nend");
    }
}
