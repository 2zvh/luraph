//! Calls that the VM's code makes: library functions, its own runtime, and
//! functions of the script.

use super::builtins::{self, Access, access, decode};
use super::code::Stmt;
use super::lifter::Lifter;
use super::model::{Maker, Model, address};
use super::tables::write_list;
use super::value::*;
use sha2::{Digest, Sha256};
use std::rc::Rc;

fn exactly(mut items: Vec<Val>, count: i64) -> Multi {
    items.resize(count.max(0) as usize, Val::Nil);
    Multi::new(items)
}

/// The most registers or items that one instruction moves.
const MOVED: i64 = 1 << 16;

impl Lifter<'_, '_> {
    /// Leaves a call to the running script.
    fn defer(&mut self, name: &str, args: Multi) -> Run<Multi> {
        let args = self.arguments(args)?;
        Ok(self.emit_call(global(name), args))
    }

    pub fn call_builtin(&mut self, name: &str, args: Multi) -> Run<Multi> {
        let first = args.items.first();
        let one = |value: Val| Ok(Multi::new(vec![value]));
        match name {
            "table.create" if self.in_prologue => return one(Val::Regs),
            "table.create" => return one(Val::Table(Table::empty())),
            "getfenv" => return one(Val::Env),
            "setfenv" => return Ok(Multi::new(first.cloned().into_iter().collect())),
            "table.pack" => {
                return one(Val::List(List::new(
                    args.items,
                    args.tail,
                    Some(text_key("n")),
                )));
            }
            "unpack" | "table.unpack" => return self.unpack(args),
            "table.move" => return self.move_items(args),
            "select" => return select(args),
            "coroutine.wrap" => {
                if matches!(first, Some(Val::Expr(_))) {
                    return self.defer(name, args);
                }
                return one(Val::Iterator(Rc::default()));
            }
            "next" if matches!(first, Some(Val::OpenUps)) => return one(Val::Nil),
            "type" if args.items.len() == 1 && args.tail.is_none() => match first {
                Some(Val::Table(_)) => return one(Val::str("table")),
                Some(Val::Num(value)) if *value >= 16384.0 => return one(Val::str("number")),
                _ => {}
            },
            _ => {}
        }
        if let Some(Val::Buf(buf)) = first
            && self.overlaid
            && name.starts_with("buffer.")
            && let Some(result) = self.access_buffer(name, &Rc::clone(buf), &args.items[1..])
        {
            return result;
        }
        if !builtins::is_known(name) {
            return self.defer(name, args);
        }
        let values: Vec<_> = args
            .items
            .iter()
            .map(|value| self.known_operand(name, value))
            .collect();
        let packed = |value: &Val| matches!(value, Val::List(_));
        if args.tail.is_some() || values.iter().any(|value| value.is_sym() || packed(value)) {
            let pure = ["bit32.", "math.", "string.", "utf8."];
            let pure = name == "tonumber" || pure.iter().any(|library| name.starts_with(library));
            if !pure || args.tail.is_some() || values.iter().any(packed) {
                return unsupported(format!("builtin {name} on symbolic values"));
            }
            return self.defer(name, Multi::new(values));
        }
        builtins::call(name, &values)
    }

    /// The operand of a library function, as a number if it is known here.
    fn known_operand(&self, name: &str, value: &Val) -> Val {
        if let Val::Expr(expr) = value
            && let Some(reg) = expr.reg()
        {
            if self.carriers.contains(&reg)
                && let Some(fact) = self.facts.get(&super::facts::Var::Reg(reg))
                && let Some(known) = fact.value()
            {
                return known.clone();
            }
            if name == "bit32.bxor"
                && let Some(known) = self.resolve(expr)
            {
                return Val::int(known);
            }
        }
        value.clone()
    }

    /// Reads and writes of the VM's buffers, seen through this path's writes.
    fn access_buffer(&mut self, name: &str, buf: &Rc<Buf>, args: &[Val]) -> Option<Run<Multi>> {
        let data = buf.data.borrow();
        let access = match access(name, args, data.len())? {
            Ok(access) => access,
            Err(stop) => return Some(Err(stop)),
        };
        match access {
            Access::Read { at, size } => {
                let bytes = (at..at + size)
                    .map(|at| self.read_byte(buf, &data, at))
                    .collect();
                Some(Ok(Multi::new(vec![decode(name, bytes)])))
            }
            Access::Write { at, bytes } => {
                let writes = self.writes.get_or_insert_default();
                let places = (at..).map(|at| (buf.id, at));
                writes.bytes.extend(places.zip(bytes));
                Some(Ok(Multi::default()))
            }
        }
    }

    /// A position that may be known although the code reads it from a
    /// register. A stack machine keeps its positions in the state instead.
    fn position(&self, value: &Val) -> Val {
        match value {
            Val::Expr(expr) if self.stack_base.is_none() => match self.resolve(expr) {
                Some(known) => Val::int(known),
                None => value.clone(),
            },
            _ => value.clone(),
        }
    }

    fn registers(&self, from: i64, to: i64) -> Run<Vec<Val>> {
        if to - from > MOVED {
            return unsupported("too many registers in one instruction");
        }
        let register = |n| match self.jumps.get(&n) {
            Some(Val::Regs) => Val::expr(Expr::FrameArg),
            _ => Val::Expr(reg(n)),
        };
        Ok((from..to).map(register).collect())
    }

    fn unpack(&mut self, args: Multi) -> Run<Multi> {
        let get = |index: usize| args.items.get(index).cloned().unwrap_or(Val::Nil);
        let table = get(0);
        let from = match args.items.get(1) {
            Some(from) => self.position(from),
            None => Val::Num(1.0),
        };
        let to = self.position(&get(2));
        match &table {
            Val::Regs => {
                if let (Some(from), Val::List(rest)) = (from.as_int(), &to)
                    && let Some(Key::Int(start)) = rest.count
                {
                    let tail = rest.tail.as_ref();
                    if from <= start {
                        return Ok(Multi {
                            items: self.registers(from, start)?,
                            tail: tail.cloned(),
                        });
                    }
                    return Ok(Multi {
                        items: Vec::new(),
                        tail: tail.map(|tail| tail.skip(from - start)),
                    });
                }
                let (Some(from), Some(to)) = (from.as_int(), to.as_int()) else {
                    self.need_stack(&[&from, &to]);
                    return unsupported("unpack registers with symbolic range");
                };
                Ok(Multi::new(self.registers(from, to + 1)?))
            }
            Val::List(list) => {
                let items = list.items.borrow();
                let skipped = from.as_int().map(|from| from - 1);
                let Some(skipped) =
                    skipped.filter(|skipped| (0..=items.len() as i64).contains(skipped))
                else {
                    return unsupported(format!("unpack packed list from {}", val_text(&from)));
                };
                let rest = items[skipped as usize..].to_vec();
                match to.as_int().map(|to| to - skipped) {
                    Some(count) if list.tail.is_none() || count < rest.len() as i64 => {
                        if count > MOVED {
                            return unsupported("too many values in one instruction");
                        }
                        Ok(exactly(rest, count))
                    }
                    _ => Ok(Multi {
                        items: rest,
                        tail: list.tail.clone(),
                    }),
                }
            }
            Val::Table(table) if table.is_open() && to.as_int().is_none() => {
                unsupported("unpack a table of unknown length")
            }
            Val::Table(table) => {
                let to = if to.is_nil() {
                    Some(table.length())
                } else {
                    to.as_int()
                };
                let (Some(from), Some(to)) = (from.as_int(), to) else {
                    return unsupported("unpack a table with symbolic range");
                };
                if to - from > MOVED {
                    return unsupported("too many values in one instruction");
                }
                Ok(Multi::new(
                    (from..=to).map(|index| table.int(index)).collect(),
                ))
            }
            Val::Expr(_) => self.defer("table.unpack", args),
            _ => unsupported(format!("unpack {}", val_text(&table))),
        }
    }

    fn move_items(&mut self, args: Multi) -> Run<Multi> {
        let deferred = args.items.clone();
        let [source, from, to, at, target] =
            <[Val; 5]>::try_from(args.adjust(5)).expect("five values");
        let target = if target.is_nil() {
            source.clone()
        } else {
            target
        };
        let (from, to, at) = (self.position(&from), self.position(&to), self.position(&at));
        let result = Multi::new(vec![target.clone()]);
        if let (Val::List(list), Val::List(other)) = (&source, &target)
            && Rc::ptr_eq(list, other)
        {
            // Makes room at the start of the list.
            if from.as_int() == Some(1)
                && let Some(at @ 1..=4097) = at.as_int()
            {
                let room = vec![Val::Nil; at as usize - 1];
                list.items.borrow_mut().splice(0..0, room);
                return Ok(result);
            }
            return unsupported("in-place move of packed list");
        }
        let (Some(from), Some(at)) = (from.as_int(), at.as_int()) else {
            self.need_stack(&[&from, &at]);
            return unsupported("table.move with symbolic positions");
        };
        let Some(to) = to.as_int() else {
            return self
                .move_open(&source, from, &to, at, &target, deferred)
                .map(|()| result);
        };
        let count = to - from + 1;
        if !(0..=4096).contains(&count) {
            return unsupported(format!("table.move count out of range: {count}"));
        }
        for index in 0..count {
            let value = match &source {
                Val::Regs => Val::Expr(reg(from + index)),
                Val::List(list) => self.read_list(list, &Val::int(from + index))?,
                Val::Table(table) => table.int(from + index),
                _ => return unsupported(format!("move from {}", val_text(&source))),
            };
            self.put(&target, at + index, value)?;
        }
        Ok(result)
    }

    /// `table.move` up to an end that is not known.
    fn move_open(
        &mut self,
        source: &Val,
        from: i64,
        to: &Val,
        at: i64,
        target: &Val,
        args: Vec<Val>,
    ) -> Run<()> {
        match (source, target, to.sym().map(|to| &**to)) {
            (Val::List(list), Val::Regs, Some(Expr::Count(_))) if from == 1 => {
                let items = list.items.borrow().clone();
                let next = at + items.len() as i64;
                for (reg, value) in (at..).zip(items) {
                    self.put(target, reg, value)?;
                }
                // The assignment of the stack's top that follows holds the rest.
                self.pending_tail = list.tail.clone().map(|tail| (next, tail));
            }
            // A table that the instruction made: `local t = {}` and the varargs.
            (Val::List(list), Val::Table(table), Some(Expr::Count(_) | Expr::Bin(..)))
                if from == 1 && table.tid.is_none() && table.jit.is_none() && !table.is_open() =>
            {
                table.append(at, list);
            }
            (Val::List(list), Val::Expr(table), Some(_)) if from == 1 => {
                let values = Multi {
                    items: list.items.borrow().clone(),
                    tail: list.tail.clone(),
                };
                let values = self.arguments(values)?;
                self.out.push(Stmt::SetList {
                    table: Rc::clone(table),
                    start: at,
                    values,
                });
            }
            (Val::Expr(_), Val::Expr(_), Some(_)) => {
                self.defer("table.move", Multi::new(args))?;
            }
            _ => {
                self.need_stack(&[to]);
                return unsupported("table.move with symbolic end");
            }
        }
        Ok(())
    }

    fn put(&mut self, target: &Val, index: i64, value: Val) -> Run<()> {
        match target {
            Val::Regs => {
                let value = self.value_of(value)?;
                self.assign(reg(index), value);
            }
            Val::Expr(table) => {
                let value = self.value_of(value)?;
                let key = constant(Val::int(index));
                self.assign(Rc::new(Expr::Index(Rc::clone(table), key)), value);
            }
            Val::List(list) => {
                if list.tail.is_some() && index > list.items.borrow().len() as i64 {
                    return unsupported("store past a packed list's tail");
                }
                write_list(list, &Val::int(index), value)?;
            }
            Val::Table(table) => table.set(Key::Int(index), value),
            _ => return unsupported(format!("move into {}", val_text(target))),
        }
        Ok(())
    }

    // ---- functions that are not known as Luau

    pub fn call_value(&mut self, func: &Val, args: Multi) -> Run<Multi> {
        match func {
            Val::Iterator(cell) => {
                cell.replace(Some(args));
                return Ok(Multi::default());
            }
            Val::RuntimeMaker => {
                let proto = args.items.get(self.model.proto_index);
                return Ok(Multi::new(vec![proto.cloned().unwrap_or(Val::Nil)]));
            }
            Val::Native(native) => {
                if let Some(proto) = native.proto.get().and_then(|id| self.dump.table(id)) {
                    return self.call_runtime(&proto, args);
                }
                if let Some(node) = native.node.get() {
                    let is_own = self
                        .model
                        .maker
                        .is_some_and(|maker| std::ptr::eq(maker, node));
                    if is_own {
                        return self.make_closure(args, self.model);
                    }
                    let makers = self.model.source.makers.borrow();
                    if let Some(model) = makers.get(&address(node)).copied() {
                        drop(makers);
                        return self.make_closure(args, model);
                    }
                    drop(makers);
                    let function = Func {
                        node,
                        env: Scope::new(None),
                    };
                    if !self.model.v14 {
                        return self.call_lua(&function, args);
                    }
                    let result = self.call_lua(&function, args.clone());
                    if let Err(Stop::Unsupported(_)) = result
                        && let Some(source) = self.native_source(node)
                    {
                        let args = self.arguments(args)?;
                        return Ok(self.emit_call(source, args));
                    }
                    return result;
                }
                if self.model.v14
                    && let Some(closure) = self.factory(&args.items)
                {
                    return Ok(self.new_closure(&closure));
                }
                // A function that the capture never saw being made: the call
                // stays, to a stub.
            }
            Val::Expr(expr) if self.walk_only && expr.is_missing() => {
                return Ok(Multi::new(vec![Val::expr(Expr::Missing(None))]));
            }
            _ => {}
        }
        let func = self.as_expr(func)?;
        let args = self.arguments(args)?;
        Ok(self.emit_call(func, args))
    }

    /// v14: a function that gets a prototype and a list of upvalues makes a
    /// closure, whatever it is.
    fn factory(&self, args: &[Val]) -> Option<Rc<Closure>> {
        args.windows(2).find_map(|pair| {
            let [Val::Table(proto), upvalues @ Val::Table(_)] = pair else {
                return None;
            };
            self.dump.capture_of(proto.tid)?;
            let proto = Proto::Table(Rc::clone(proto));
            Some(Closure::new(
                proto,
                list_items(upvalues),
                Some(self.model),
                None,
            ))
        })
    }

    /// A function of the VM that Luraph virtualized itself: decoders of
    /// operands and constants, and the makers of closures.
    fn call_runtime(&mut self, proto: &Rc<Table>, args: Multi) -> Run<Multi> {
        let values = &args.items;
        let code = |value: &Val| match value {
            Val::Table(table) if self.arrays.contains(&table.id) => Some(Rc::clone(table)),
            _ => None,
        };
        if let [operands, masks, start, count] = &values[..]
            && let (Some(operands), Some(masks)) = (code(operands), code(masks))
            && let (Some(start), Some(count)) = (start.as_int(), count.as_int())
        {
            let fields = Table::empty();
            for index in 0..count.min(MOVED) {
                let key = Key::Int(start + index);
                let (a, b) = (self.slot(&operands, &key), self.slot(&masks, &key));
                let (Some(a), Some(b)) = (a.as_int(), b.as_int()) else {
                    return unsupported("encrypted superinstruction operand");
                };
                let parts = [
                    a.div_euclid(16384),
                    a.rem_euclid(16384),
                    b.div_euclid(32),
                    b.rem_euclid(32),
                ];
                for (at, part) in (index * 4 + 1..).zip(parts) {
                    fields.set(Key::Int(at), Val::int(part));
                }
            }
            return Ok(Multi::new(vec![Val::Table(fields)]));
        }
        if let [pool, index, key] = &values[..]
            && let (Some(index), Some(key)) = (index.as_int(), key.as_int())
        {
            let pool = match pool {
                Val::Table(pool) => Val::Table(Rc::clone(pool)),
                _ => self.proto.int(12),
            };
            if let Val::Table(pool) = pool
                && let (Val::Buf(text), Val::Table(offsets)) = (pool.int(6), pool.int(7))
            {
                self.unseal(&pool, &text, &offsets, index, key);
                return Ok(Multi::new(vec![Val::Bool(true)]));
            }
        }
        if let [only] = &values[..]
            && only.as_int().is_some()
            && !self.model.curried
        {
            return Ok(Multi::new(vec![Val::Nil]));
        }
        let capture = self.dump.capture_of(proto.tid);
        let model = capture.and_then(|capture| self.dump.model_of(&capture).ok());
        let upvalues = values.iter().find(|value| matches!(value, Val::Table(_)));
        let closure = Closure::new(
            Proto::Table(Rc::clone(proto)),
            upvalues.map(list_items).unwrap_or_default(),
            Some(model.unwrap_or(self.model)),
            None,
        );
        Ok(self.new_closure(&closure))
    }

    fn new_closure(&mut self, closure: &Rc<Closure>) -> Multi {
        for upvalue in &closure.upvalues {
            match upvalue {
                Val::RegBox(reg) => {
                    self.captured.insert(*reg);
                }
                upvalue => self
                    .captured
                    .extend(register_box(upvalue).into_iter().flatten()),
            }
        }
        self.add_child(closure);
        Multi::new(vec![Val::expr(Expr::Closure(Rc::clone(closure)))])
    }

    /// A call of the function that makes a model's interpreters: a closure of
    /// the script.
    fn make_closure(&mut self, args: Multi, model: &'static Model) -> Run<Multi> {
        let values = &args.items;
        let first = values.first().and_then(Val::table);
        if model.kind == Maker::Inside
            && let Some(state) = first
        {
            // The maker takes the state of the new function, which is in a
            // capture if the function ran.
            let capture = self.dump.capture_of_state(state.tid);
            let own = capture.and_then(|capture| capture.get("self")?.table().cloned());
            let closure = Closure::new(
                Proto::Table(own.unwrap_or_else(|| Rc::clone(state))),
                Vec::new(),
                Some(model),
                Some(Rc::clone(state)),
            );
            return Ok(self.new_closure(&closure));
        }
        let mut proto = values.get(model.proto_index);
        let mut upvalues = values.get(model.upvalues_index);
        let mut state = None;
        let is_state = matches!((&self.state, first), (Val::Table(a), Some(b)) if a.id == b.id);
        if proto.and_then(Val::table).is_none()
            && let Some(first) = first.filter(|_| !is_state)
        {
            // v14.9 calls the maker as (prototype, upvalues): the prototype
            // holds the state too.
            proto = values.first();
            upvalues = values.get(1);
            state = Some(Rc::clone(first));
        }
        match proto {
            Some(Val::Table(proto)) => {
                let closure = Closure::new(
                    Proto::Table(Rc::clone(proto)),
                    upvalues.map(list_items).unwrap_or_default(),
                    Some(model),
                    state,
                );
                Ok(self.new_closure(&closure))
            }
            Some(Val::Expr(expr)) if self.walk_only && expr.is_missing() => {
                Ok(Multi::new(vec![Val::expr(Expr::Missing(None))]))
            }
            _ => unsupported("closure of non-proto"),
        }
    }

    /// Decrypts a constant that is sealed with a key of the dump: the offset
    /// of its plain text goes into `offsets`, as the script's own function
    /// leaves it.
    fn unseal(&mut self, pool: &Table, text: &Rc<Buf>, offsets: &Rc<Table>, index: i64, key: i64) {
        if self.dump.sealed.borrow().done.contains(&(pool.tid, index)) {
            return;
        }
        let Some(raw) = self.slot(offsets, &Key::Int(index)).as_int() else {
            return;
        };
        let start = if raw < 134_217_728 {
            raw
        } else {
            raw ^ 529_901_011
        };
        let sealed = usize::try_from(start).ok().and_then(|start| {
            let data = text.data.borrow();
            let sealed = Sealed::read(&data, start)?;
            let keys = self.dump.keys();
            let plain = keys
                .iter()
                .find_map(|secret| sealed.open(secret, index as u32, key as u32))?;
            Some((sealed.at, plain))
        });
        let Some((at, plain)) = sealed else {
            return;
        };
        self.dump.sealed.borrow_mut().done.insert((pool.tid, index));
        text.data.borrow_mut()[at..at + plain.len()].copy_from_slice(&plain);
        offsets.set(Key::Int(index), Val::int(start));
        self.dump.decrypt(text, at, &plain, offsets, index, start);
        self.mutated = true;
    }
}

fn list_items(table: &Val) -> Vec<Val> {
    match table {
        Val::Table(table) => (1..=table.length()).map(|index| table.int(index)).collect(),
        _ => Vec::new(),
    }
}

fn select(args: Multi) -> Run<Multi> {
    let Multi { mut items, tail } = args;
    if items.is_empty() {
        return unsupported("select without a position");
    }
    let position = items.remove(0);
    if matches!(&position, Val::Str(text) if **text == *b"#") {
        let list = List::new(items, tail, None);
        return Ok(Multi::new(vec![list.length()]));
    }
    let Some(skipped @ 0..) = position.as_int().map(|position| position - 1) else {
        return unsupported(format!("select with {}", val_text(&position)));
    };
    let known = items.len() as i64;
    Ok(Multi {
        tail: tail.map(|tail| tail.skip((skipped - known).max(0))),
        items: items.split_off(skipped.min(known) as usize),
    })
}

// ---- sealed constants

/// An encrypted constant: its length, ciphertext, nonce and tag.
struct Sealed<'a> {
    at: usize,
    header: &'a [u8],
    cipher: &'a [u8],
    nonce: &'a [u8],
    tag: &'a [u8],
}

fn hmac(key: &[u8], parts: &[&[u8]]) -> [u8; 32] {
    let mut block = [0; 64];
    block[..key.len()].copy_from_slice(key);
    let mut inner = Sha256::new_with_prefix(block.map(|byte| byte ^ 0x36));
    for part in parts {
        inner.update(part);
    }
    let mut outer = Sha256::new_with_prefix(block.map(|byte| byte ^ 0x5c));
    outer.update(inner.finalize());
    outer.finalize().into()
}

fn quarter(words: &mut [u32; 16], [a, b, c, d]: [usize; 4]) {
    let mut step = |a: usize, b: usize, d: usize, left: u32| {
        words[a] = words[a].wrapping_add(words[b]);
        words[d] = (words[d] ^ words[a]).rotate_left(left);
    };
    step(a, b, d, 16);
    step(c, d, b, 12);
    step(a, b, d, 8);
    step(c, d, b, 7);
}

/// The ChaCha20 key stream with a zero nonce.
fn key_stream(key: &[u8; 32], block: u32) -> [u8; 64] {
    let mut state = [0; 16];
    state[..4].copy_from_slice(&[0x6170_7865, 0x3320_646e, 0x7962_2d32, 0x6b20_6574]);
    for (word, bytes) in state[4..12].iter_mut().zip(key.as_chunks().0) {
        *word = u32::from_le_bytes(*bytes);
    }
    state[12] = block;
    let mut words = state;
    for _ in 0..10 {
        for at in 0..4 {
            quarter(&mut words, [at, at + 4, at + 8, at + 12]);
        }
        for at in 0..4 {
            let turn = |row: usize| row * 4 + (at + row) % 4;
            quarter(&mut words, [turn(0), turn(1), turn(2), turn(3)]);
        }
    }
    let mut out = [0; 64];
    for (bytes, (word, start)) in out
        .as_chunks_mut()
        .0
        .iter_mut()
        .zip(words.iter().zip(state))
    {
        *bytes = word.wrapping_add(start).to_le_bytes();
    }
    out
}

impl<'a> Sealed<'a> {
    /// A length in 7-bit groups follows the first byte.
    fn read(data: &'a [u8], start: usize) -> Option<Self> {
        let first = start + 1;
        let byte = |at: usize| data.get(first + at).copied().map(i64::from);
        let (a, b) = (byte(0)?, byte(1)?);
        let (size, width) = if a < 128 {
            (a, 1)
        } else if b < 128 {
            (a * 128 + b - 16384, 2)
        } else {
            let c = byte(2)?;
            if c < 128 {
                (a * 16384 + b + c * 128 - 2_097_280, 3)
            } else {
                let d = byte(3)?;
                let last = if d >= 128 { 266_338_304 } else { 0 };
                let size = a + b * 2_097_152 + c * 128 + d * 16384 - 268_451_968 + last;
                (size, 4)
            }
        };
        let at = first + width;
        let end = at.checked_add(usize::try_from(size).ok().filter(|size| *size > 0)?)?;
        Some(Self {
            at,
            header: data.get(start..end.checked_add(16)?)?,
            cipher: data.get(at..end)?,
            nonce: data.get(end..end + 16)?,
            tag: data.get(end + 16..end.checked_add(48)?)?,
        })
    }

    /// The plain text, if `secret` is the key it was sealed with.
    fn open(&self, secret: &[u8], index: u32, key: u32) -> Option<Vec<u8>> {
        const MAC: &[u8] = b"\xe9\xf3\xe2\xdb\xb9\xd8\xaf\xca\x1c\xdf\xbd\x40\xc1\xb4\xe9\xef";
        const TAG: &[u8] = b"\xda\xce\xa7\x98\x68\xcf\xeb\x28\x21\xf6\x3a\xb3\x4c\xe8\x46\x3e";
        const STREAM: &[u8] = b"\x34\x34\xf4\x9d\xdb\xbd\x66\x43\xe2\x74\xe6\x12\xeb\x48\xff\x65";
        let context = [index, key, 3].map(u32::to_le_bytes).concat();
        let mac = hmac(secret, &[MAC, &context]);
        if hmac(&mac, &[TAG, &context, self.header]) != *self.tag {
            return None;
        }
        let stream = hmac(secret, &[STREAM, &context, self.nonce]);
        let mut plain = self.cipher.to_vec();
        for (block, chunk) in (1..).zip(plain.chunks_mut(64)) {
            for (byte, mask) in chunk.iter_mut().zip(key_stream(&stream, block)) {
                *byte ^= mask;
            }
        }
        Some(plain)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn authenticates_and_decrypts() {
        // RFC 4231, test case 2.
        let mac = hmac(b"Jefe", &[b"what do ya want ", b"for nothing?"]);
        assert_eq!(mac[..4], [0x5b, 0xdc, 0xc1, 0x46]);
        // The first ChaCha20 block of a zero key and nonce.
        assert_eq!(key_stream(&[0; 32], 0)[..4], [0x76, 0xb8, 0xe0, 0xad]);

        let secret = [7; 32];
        let context = [5_u32, 9, 3].map(u32::to_le_bytes).concat();
        let mut data = vec![0, 5];
        let nonce = [1; 16];
        let stream = hmac(
            &secret,
            &[
                b"\x34\x34\xf4\x9d\xdb\xbd\x66\x43\xe2\x74\xe6\x12\xeb\x48\xff\x65",
                &context,
                &nonce,
            ],
        );
        let mask = key_stream(&stream, 1);
        data.extend(b"hello".iter().zip(mask).map(|(byte, mask)| byte ^ mask));
        data.extend(nonce);
        let mac = hmac(
            &secret,
            &[
                b"\xe9\xf3\xe2\xdb\xb9\xd8\xaf\xca\x1c\xdf\xbd\x40\xc1\xb4\xe9\xef",
                &context,
            ],
        );
        let tag = hmac(
            &mac,
            &[
                b"\xda\xce\xa7\x98\x68\xcf\xeb\x28\x21\xf6\x3a\xb3\x4c\xe8\x46\x3e",
                &context,
                &data,
            ],
        );
        data.extend(tag);
        let sealed = Sealed::read(&data, 0).unwrap();
        assert_eq!(sealed.at, 2);
        assert_eq!(sealed.open(&secret, 5, 9).unwrap(), b"hello");
        assert!(sealed.open(&[8; 32], 5, 9).is_none());
    }
}
