//! Runs the VM's own code on known and symbolic values.

use super::ast::{self, Function, Item, Kind, Local, Node, Stat, StatKind};
use super::builtins::{arith, to_number};
use super::code::Branch;
use super::facts::ordered;
use super::lifter::Lifter;
use super::model::Special;
use super::value::*;
use crate::lower::{Name, Op, UnOp};
use std::rc::Rc;

const STEPS: u32 = 2_000_000;
const PASSES: u32 = 100_000;
const COUNTED_PASSES: u32 = 1_000_000;

/// Where an assignment goes.
enum Place {
    Local(&'static Local),
    Field(Val, Val),
    Global(Name),
}

/// What a loop does after a pass of its body.
fn goes_on(result: Run<()>) -> Run<bool> {
    match result {
        Ok(()) | Err(Stop::Continue) => Ok(true),
        Err(Stop::Break) => Ok(false),
        Err(stop) => Err(stop),
    }
}

impl Lifter<'_, '_> {
    /// Takes a side of a branch that only the running script can decide.
    fn decide(&mut self, condition: &E) -> bool {
        let at = self.branches.len();
        let taken = match self.decisions.get(at) {
            Some(taken) => *taken,
            None => {
                self.decisions.push(true);
                true
            }
        };
        self.branches.push(Branch {
            at: self.out.len(),
            condition: Rc::clone(condition),
            taken,
        });
        taken
    }

    pub fn truth(&mut self, value: &Val) -> Run<bool> {
        let Val::Expr(expr) = value else {
            return Ok(value.truthy());
        };
        let mut base = expr;
        let mut negated = false;
        while let Expr::Un(UnOp::Not, inner) = &**base {
            base = inner;
            negated = !negated;
        }
        let address = Rc::as_ptr(base) as usize;
        if let Some((_, truth)) = self.seen.get(&address) {
            return Ok(*truth != negated);
        }
        if expr.is_missing() {
            return unsupported("needs a constant that is not decoded yet");
        }
        let taken = self.decide(expr);
        self.seen
            .insert(address, (Rc::clone(base), taken != negated));
        Ok(taken)
    }

    // ---- variables

    fn read_local(&mut self, scope: &Scope, local: &Local) -> Run<Val> {
        if !self.special.is_empty()
            && let Some(special) = self.special.get(&local.decl).cloned()
        {
            return self.read_special(&special);
        }
        if let Some(value) = scope.get(local.decl) {
            return Ok(value);
        }
        match self.fallback.get(&*local.name) {
            Some(value)
                if value.is_captured() && !matches!(&*local.name, "self" | "__maker" | "__seq") =>
            {
                Ok(value.clone())
            }
            _ if self.model.v14 => {
                let name = format!("outer:{}@{}", local.name, local.at);
                Ok(Val::expr(Expr::Missing(Some(text_key(&name)))))
            }
            _ => unsupported(format!("unbound local {}@{}", local.name, local.at)),
        }
    }

    fn write_local(&mut self, scope: &Scope, local: &Local, value: Val) -> Run<()> {
        if !self.special.is_empty()
            && let Some(special) = self.special.get(&local.decl).cloned()
        {
            return self.write_special(&special, value);
        }
        scope.set(local.decl, value);
        Ok(())
    }

    fn declare(&mut self, scope: &Scope, local: &Local, value: Val) -> Run<()> {
        scope.declare(local.decl, value.clone());
        if let Some(special @ Special::Reg(_)) = self.special.get(&local.decl).cloned() {
            self.write_special(&special, value)?;
        }
        Ok(())
    }

    // ---- statements

    pub fn block(&mut self, stats: &'static [Stat], scope: &Rc<Scope>) -> Run<()> {
        stats.iter().try_for_each(|stat| self.stat(stat, scope))
    }

    fn inner_block(&mut self, stats: &'static [Stat], scope: &Rc<Scope>) -> Run<()> {
        self.block(stats, &Scope::new(Some(scope)))
    }

    pub fn stat(&mut self, stat: &'static Stat, scope: &Rc<Scope>) -> Run<()> {
        self.steps += 1;
        if self.steps > STEPS {
            return unsupported("interpreter step limit");
        }
        match &stat.kind {
            StatKind::Block(body) => self.inner_block(body, scope)?,
            StatKind::Local(vars, values) => {
                if let ([var], [value]) = (&vars[..], &values[..])
                    && !value.get().is_open()
                {
                    let value = self.eval(value.get(), scope)?;
                    return self.declare(scope, var, value);
                }
                let values = self.list(&ast::read(values), scope)?.adjust(vars.len());
                for (var, value) in vars.iter().zip(values) {
                    self.declare(scope, var, value)?;
                }
            }
            StatKind::Assign(vars, values) => {
                let mut places = Vec::with_capacity(vars.len());
                for var in vars {
                    places.push(self.place(var.get(), scope)?);
                }
                let mut values = self.list(&ast::read(values), scope)?.adjust(vars.len());
                if places.len() > 1 {
                    self.separate(&places, &mut values)?;
                }
                for (place, value) in places.into_iter().zip(values) {
                    self.store(place, value, scope)?;
                }
            }
            StatKind::Compound(op, var, value) => {
                let place = self.place(var, scope)?;
                let before = match &place {
                    Place::Local(local) => self.read_local(scope, local)?,
                    Place::Field(object, key) => self.index(object, key)?,
                    Place::Global(_) => return unsupported("read global lvalue"),
                };
                let value = self.eval(value, scope)?;
                let value = self.binop(*op, &before, &value)?;
                self.store(place, value, scope)?;
            }
            StatKind::If(condition, body, other) => {
                let condition = self.eval(condition, scope)?;
                if self.truth(&condition)? {
                    self.inner_block(body, scope)?;
                } else if let Some(other) = other {
                    self.stat(other, scope)?;
                }
            }
            StatKind::While(condition, body) => {
                if self.model.is_dispatch(stat) {
                    return Err(Stop::Yield);
                }
                for _ in 0..=PASSES {
                    let condition = self.eval(condition, scope)?;
                    if !self.truth(&condition)? || !goes_on(self.inner_block(body, scope))? {
                        return Ok(());
                    }
                }
                return unsupported("while loop limit");
            }
            StatKind::Repeat(condition, body) => {
                for _ in 0..=PASSES {
                    let inner = Scope::new(Some(scope));
                    if !goes_on(self.block(body, &inner))? {
                        return Ok(());
                    }
                    let condition = self.eval(condition, &inner)?;
                    if self.truth(&condition)? {
                        return Ok(());
                    }
                }
                return unsupported("repeat loop limit");
            }
            StatKind::For(var, header, body) => self.counted(var, header, body, scope)?,
            StatKind::ForIn(vars, values, body) => self.iterate(vars, values, body, scope)?,
            StatKind::Return(values) => return Err(Stop::Return(self.list(values, scope)?)),
            StatKind::Break => return Err(Stop::Break),
            StatKind::Continue => return Err(Stop::Continue),
            StatKind::Expr(node) => {
                if !matches!(node.kind, Kind::Call { .. }) {
                    return unsupported("expression statement");
                }
                self.call_node(node, scope)?;
            }
            StatKind::LocalFunction(local, node) => {
                let value = self.eval(node, scope)?;
                scope.declare(local.decl, value);
            }
            StatKind::Other(tag, _) => return unsupported(format!("statement {tag}")),
        }
        Ok(())
    }

    fn counted(
        &mut self,
        var: &Local,
        header: &[Option<Node>; 3],
        body: &'static [Stat],
        scope: &Rc<Scope>,
    ) -> Run<()> {
        let mut bounds = Vec::with_capacity(3);
        for node in header {
            bounds.push(match node {
                Some(node) => self.eval(node, scope)?,
                None => Val::Num(1.0),
            });
        }
        if bounds.iter().any(|value| value.is_sym()) {
            self.need_stack(&bounds.iter().collect::<Vec<_>>());
            return unsupported("numeric for with symbolic bounds");
        }
        let [from, to, step] = &bounds[..] else {
            unreachable!("three parts of a loop header")
        };
        if from.is_nil() || to.is_nil() || step.is_nil() {
            if self.model.v14 {
                return unsupported("numeric for with unresolved bounds");
            }
            // A bound that the dump does not know: like a false condition.
            return Ok(());
        }
        let (Some(from), Some(to), Some(step)) = (to_number(from), to_number(to), to_number(step))
        else {
            return unsupported("numeric for with other bounds than numbers");
        };
        let mut value = from;
        let mut passes = 0;
        while if step > 0.0 { value <= to } else { value >= to } {
            passes += 1;
            if passes > COUNTED_PASSES {
                return unsupported("for loop limit");
            }
            let inner = Scope::new(Some(scope));
            inner.declare(var.decl, Val::Num(value));
            if !goes_on(self.block(body, &inner))? {
                break;
            }
            value += step;
        }
        Ok(())
    }

    fn iterate(
        &mut self,
        vars: &[&'static Local],
        values: &[Node],
        body: &'static [Stat],
        scope: &Rc<Scope>,
    ) -> Run<()> {
        let [next, state, mut control] =
            <[Val; 3]>::try_from(self.list(values, scope)?.adjust(3)).expect("three values");
        if matches!(next, Val::Nil | Val::OpenUps) {
            return Ok(());
        }
        for _ in 0..COUNTED_PASSES {
            let args = Multi::new(vec![state.clone(), control]);
            let values = self.call(&next, args)?.adjust(vars.len());
            if values[0].is_nil() {
                return Ok(());
            }
            if values[0].is_sym() {
                return unsupported("symbolic generic for");
            }
            control = values[0].clone();
            let inner = Scope::new(Some(scope));
            for (var, value) in vars.iter().zip(values) {
                inner.declare(var.decl, value);
            }
            if !goes_on(self.block(body, &inner))? {
                return Ok(());
            }
        }
        unsupported("for-in limit")
    }

    fn place(&mut self, node: Node, scope: &Rc<Scope>) -> Run<Place> {
        Ok(match &node.kind {
            Kind::Local(local) => Place::Local(local),
            Kind::Global(name) => Place::Global(Rc::clone(name)),
            Kind::Index(object, key) => {
                let object = self.eval(object, scope)?;
                Place::Field(object, self.eval(key, scope)?)
            }
            Kind::Field(object, name) => {
                Place::Field(self.eval(object, scope)?, Val::Str(Rc::clone(name)))
            }
            _ => return unsupported("assignment to an expression"),
        })
    }

    fn store(&mut self, place: Place, value: Val, scope: &Rc<Scope>) -> Run<()> {
        match place {
            Place::Local(local) => self.write_local(scope, local, value),
            Place::Field(object, key) => self.write(&object, &key, value),
            Place::Global(name) => {
                let value = self.value_of(value)?;
                self.assign(Rc::new(Expr::Global(name)), value);
                Ok(())
            }
        }
    }

    /// `a, b = b, a`: Luau evaluates all values before it assigns, but the
    /// emitted assignments run in order. Values that read what an earlier one
    /// writes are copied first.
    fn separate(&mut self, places: &[Place], values: &mut [Val]) -> Run<()> {
        let mut written = Vec::new();
        let mut stored = false;
        for (place, value) in places.iter().zip(values) {
            let reads = |expr: &E| {
                expr.any(&mut |part| match part {
                    Expr::Reg(reg) => written.contains(&reg.n),
                    Expr::Index(..) | Expr::Pseudo(..) => stored,
                    _ => false,
                })
            };
            if (stored || !written.is_empty()) && value.sym().is_some_and(reads) {
                let copy = reg(self.new_scratch());
                let before = self.value_of(value.clone())?;
                self.assign(Rc::clone(&copy), before);
                *value = Val::Expr(copy);
            }
            match place {
                Place::Local(local) => {
                    if let Some(Special::Reg(reg)) = self.special.get(&local.decl) {
                        written.push(*reg);
                    }
                }
                Place::Field(Val::Regs, key) => written.extend(key.as_int()),
                Place::Field(object, _) => {
                    stored |= object.is_sym() || super::lifter::is_jit_frame(object);
                }
                Place::Global(_) => {}
            }
        }
        Ok(())
    }

    // ---- expressions

    /// The values of an expression list: the last one may give many.
    fn list(&mut self, nodes: &[Node], scope: &Rc<Scope>) -> Run<Multi> {
        let Some((last, nodes)) = nodes.split_last() else {
            return Ok(Multi::default());
        };
        let mut items = Vec::with_capacity(nodes.len() + 1);
        for node in nodes {
            items.push(self.eval(node, scope)?);
        }
        let mut tail = None;
        if last.is_open() {
            let rest = self.open(last, scope)?;
            items.extend(rest.items);
            tail = rest.tail;
        } else {
            items.push(self.eval(last, scope)?);
        }
        Ok(Multi { items, tail })
    }

    fn open(&mut self, node: Node, scope: &Rc<Scope>) -> Run<Multi> {
        match node.kind {
            Kind::Call { .. } => self.call_node(node, scope),
            Kind::Varargs => match scope.varargs() {
                Some(values) => Ok(values),
                None => unsupported("varargs outside vararg function"),
            },
            _ => Ok(Multi::new(vec![self.eval(node, scope)?])),
        }
    }

    pub fn eval(&mut self, node: Node, scope: &Rc<Scope>) -> Run<Val> {
        Ok(match &node.kind {
            Kind::Nil => Val::Nil,
            Kind::Bool(value) => Val::Bool(*value),
            Kind::Num(value) => Val::Num(*value),
            Kind::Str(text) => Val::Str(Rc::clone(text)),
            Kind::Local(local) => return self.read_local(scope, local),
            Kind::Global(name) => self.global(name),
            Kind::Group(inner) | Kind::Assert(inner) => return self.eval(inner, scope),
            Kind::Index(object, key) => {
                let object = self.eval(object, scope)?;
                if object.is_nil() && !self.model.v14 {
                    return unsupported(format!("index nil @{}", node.at));
                }
                let key = self.eval(key, scope)?;
                return self.index(&object, &key);
            }
            Kind::Field(object, name) => {
                let object = self.eval(object, scope)?;
                if object.is_nil() {
                    return unsupported(format!("index nil @{}", node.at));
                }
                return self.index(&object, &Val::Str(Rc::clone(name)));
            }
            Kind::Call { .. } | Kind::Varargs => self.open(node, scope)?.first(),
            Kind::Binary(Op::And, a, b) => {
                let a = self.eval(a, scope)?;
                if !self.truth(&a)? {
                    return Ok(a);
                }
                return self.eval(b, scope);
            }
            Kind::Binary(Op::Or, a, b) => {
                let a = self.eval(a, scope)?;
                if self.truth(&a)? {
                    return Ok(a);
                }
                return self.eval(b, scope);
            }
            Kind::Binary(op, a, b) => {
                let a = self.eval(a, scope)?;
                let b = self.eval(b, scope)?;
                return self.binop(*op, &a, &b);
            }
            Kind::Unary(op, value) => {
                let value = self.eval(value, scope)?;
                return self.unop(*op, &value);
            }
            Kind::IfElse(condition, a, b) => {
                let condition = self.eval(condition, scope)?;
                let node = if self.truth(&condition)? { a } else { b };
                return self.eval(node, scope);
            }
            Kind::Table(items) => return self.table(items, scope),
            Kind::Function(function) => Val::Func(Rc::new(Func {
                node: function,
                env: Rc::clone(scope),
            })),
            Kind::Other(tag, _) => return unsupported(format!("expression {tag}")),
        })
    }

    fn table(&mut self, items: &[Item], scope: &Rc<Scope>) -> Run<Val> {
        let table = Table::empty();
        let mut next = 1;
        for (at, item) in items.iter().enumerate() {
            let (key, node) = match item {
                Item::List(node) => {
                    if at + 1 == items.len() && node.is_open() {
                        let rest = self.open(node, scope)?;
                        if rest.tail.is_some() {
                            let mut values: Vec<_> =
                                (1..next).map(|index| table.int(index)).collect();
                            values.extend(rest.items);
                            return Ok(Val::List(List::new(values, rest.tail, None)));
                        }
                        for value in rest.items {
                            table.set(Key::Int(next), value);
                            next += 1;
                        }
                        continue;
                    }
                    next += 1;
                    (Some(Key::Int(next - 1)), node)
                }
                Item::Record(name, node) => (Some(Key::Str(Rc::clone(name))), node),
                Item::General(key, node) => {
                    let key = self.eval(key, scope)?;
                    (Key::of(&key)?, node)
                }
            };
            let value = self.eval(node, scope)?;
            let Some(key) = key else {
                return unsupported("nil as a table key");
            };
            table.set(key, value);
        }
        Ok(Val::Table(table))
    }

    pub fn binop(&mut self, op: Op, a: &Val, b: &Val) -> Run<Val> {
        let symbolic = |value: &Val| matches!(value, Val::Expr(_) | Val::List(_) | Val::Regs);
        if symbolic(a) || symbolic(b) {
            return self.binary(op, a, b);
        }
        Ok(match op {
            Op::Add | Op::Sub | Op::Mul | Op::Div | Op::FloorDiv | Op::Mod | Op::Pow => {
                if self.model.v14 && (a.is_nil() || b.is_nil()) {
                    let known = |value: &Val, side: &str| match value {
                        Val::Nil => Val::expr(Expr::Missing(Some(text_key(side)))),
                        value => value.clone(),
                    };
                    return self.binary(op, &known(a, "arith-left"), &known(b, "arith-right"));
                }
                let (Some(a), Some(b)) = (to_number(a), to_number(b)) else {
                    return unsupported(format!("arith on {} {}", val_text(a), val_text(b)));
                };
                Val::Num(arith(op, a, b))
            }
            Op::Concat => {
                let text = |value: &Val| match value {
                    Val::Str(text) => Some(text.to_vec()),
                    Val::Num(value) => Some(number_text(*value).into_bytes()),
                    _ => None,
                };
                let (Some(mut a), Some(b)) = (text(a), text(b)) else {
                    return unsupported("concat");
                };
                a.extend(b);
                Val::Str(a.into())
            }
            Op::Eq => Val::Bool(a.same(b)),
            Op::Ne => Val::Bool(!a.same(b)),
            _ => {
                let order = match (a, b) {
                    (Val::Num(a), Val::Num(b)) => a.partial_cmp(b),
                    (Val::Str(a), Val::Str(b)) => Some(a.cmp(b)),
                    _ => {
                        return unsupported(format!("compare {} {}", val_text(a), val_text(b)));
                    }
                };
                Val::Bool(ordered(op, order))
            }
        })
    }

    fn unop(&mut self, op: UnOp, value: &Val) -> Run<Val> {
        if matches!(value, Val::Expr(_) | Val::List(_)) {
            return self.unary(op, value);
        }
        Ok(match (op, value) {
            (UnOp::Not, value) => Val::Bool(!value.truthy()),
            (UnOp::Minus, value) => match to_number(value) {
                Some(value) => Val::Num(0.0 - value),
                None => return unsupported("unm"),
            },
            (UnOp::Len, Val::Str(text)) => Val::int(text.len() as i64),
            (UnOp::Len, Val::Table(table)) => Val::int(table.length()),
            (UnOp::Len, value) => return unsupported(format!("len of {}", val_text(value))),
        })
    }

    // ---- calls

    fn call_node(&mut self, node: Node, scope: &Rc<Scope>) -> Run<Multi> {
        let Kind::Call { func, args, method } = &node.kind else {
            unreachable!("not a call")
        };
        if *method && let Kind::Field(object, name) = &func.kind {
            let object = self.eval(object, scope)?;
            let func = self.index(&object, &Val::Str(Rc::clone(name)))?;
            let mut args = self.list(args, scope)?;
            args.items.insert(0, object);
            return self.call(&func, args);
        }
        let func = self.eval(func, scope)?;
        let args = self.list(args, scope)?;
        self.call(&func, args)
    }

    pub fn call(&mut self, func: &Val, args: Multi) -> Run<Multi> {
        match func {
            Val::Func(function) => self.call_lua(function, args),
            Val::Builtin(name) => self.call_builtin(name, args),
            _ => self.call_value(func, args),
        }
    }

    pub fn call_lua(&mut self, function: &Func, args: Multi) -> Run<Multi> {
        let node: &'static Function = function.node;
        let scope = Scope::new(Some(&function.env));
        let count = node.args.len();
        if node.vararg {
            let known = args.items.len();
            let rest = Multi {
                items: args.items.iter().skip(count).cloned().collect(),
                tail: args
                    .tail
                    .as_ref()
                    .map(|tail| tail.skip(count.saturating_sub(known) as i64)),
            };
            scope.varargs.replace(Some(rest));
        }
        for (arg, value) in node.args.iter().zip(args.adjust(count)) {
            scope.declare(arg.decl, value);
        }
        match self.block(&node.body, &scope) {
            Ok(()) => Ok(Multi::default()),
            Err(Stop::Return(values)) => Ok(values),
            Err(stop) => Err(stop),
        }
    }
}
