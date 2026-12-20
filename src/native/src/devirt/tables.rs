//! Reads and writes of fields, as the VM's code does them: on the dump's
//! tables, on registers, and on values only the script knows.

use super::dump::Dump;
use super::lifter::{Lifter, Overlay, jit_variable};
use super::value::*;
use crate::lower::{Name, Up};
use std::rc::Rc;

/// Whether both expressions surely name the same value.
fn same_source(a: &E, b: &E) -> bool {
    Rc::ptr_eq(a, b)
        || match (&**a, &**b) {
            (Expr::Reg(a), Expr::Reg(b)) => a.n == b.n,
            (Expr::Upval(a), Expr::Upval(b)) => a == b,
            (Expr::Pseudo(a, depth), Expr::Pseudo(b, depth2)) => a == b && depth == depth2,
            _ => false,
        }
}

/// `t[t[k]]`, with a constant `k`: the prototype's own way to its parts.
fn is_prototype_slot(key: &Expr) -> bool {
    let Expr::Index(object, inner) = key else {
        return false;
    };
    matches!(&**inner, Expr::Index(object2, name)
        if same_source(object, object2) && name.constant().is_some())
}

fn field_name(key: &Val) -> Option<Name> {
    match key {
        Val::Str(text) => Some(
            text.iter()
                .copied()
                .map(char::from)
                .collect::<String>()
                .into(),
        ),
        _ => None,
    }
}

impl Lifter<'_, '_> {
    pub fn index(&mut self, object: &Val, key: &Val) -> Run<Val> {
        let indexed = |object: E, key: E| Ok(Val::expr(Expr::Index(object, key)));
        match object {
            Val::Regs => self.read_register(key),
            Val::Env => match field_name(key) {
                Some(name) => Ok(Val::expr(Expr::Global(name))),
                None => indexed(global("_ENV"), self.as_expr(key)?),
            },
            Val::Ups(frames) => match key.as_int() {
                Some(index) if frames.contains(&index) => Ok(Val::Frame(index)),
                Some(index) => Ok(Val::Boxed(index)),
                None => unsupported(format!("upvalue index {}", val_text(key))),
            },
            Val::Frame(frame) => {
                let Some(reg) = key.as_int() else {
                    return unsupported("symbolic index into a captured frame");
                };
                self.frame_uses.insert((*frame, reg));
                Ok(Val::expr(Expr::Upval(Up(*frame, Some(reg)))))
            }
            Val::OpenUps => match key.as_int() {
                Some(reg) => Ok(Val::RegBox(reg)),
                None => unsupported(format!("open upvalue index {}", val_text(key))),
            },
            Val::RegBox(_) if self.model.v14 => {
                unsupported("read through an unresolved open upvalue box")
            }
            Val::RegBox(_) => Ok(Val::Nil),
            Val::Nil if self.model.v14 => {
                let key = self.unresolved_key(key)?;
                Ok(match self.unresolved.get(&key) {
                    Some(value) => value.clone(),
                    None => Val::expr(Expr::Unresolved(key.1)),
                })
            }
            Val::Boxed(index) => {
                if key.is_sym() {
                    let object = self.as_expr(object)?;
                    return indexed(object, self.as_expr(key)?);
                }
                match Key::of(key)? {
                    Some(key) => Ok(Val::expr(Expr::BoxPart(*index, key))),
                    None => unsupported("index an upvalue with nil"),
                }
            }
            Val::Table(table) => self.read_table(table, key),
            Val::List(list) => self.read_list(list, key),
            Val::Expr(expr) => {
                if let Expr::BoxPart(index, _) = &**expr
                    && let Val::Expr(key) = key
                    && let Expr::BoxPart(index2, _) = &**key
                    && index == index2
                {
                    return Ok(Val::expr(Expr::Upval(Up(*index, None))));
                }
                let object = self.as_expr(object)?;
                indexed(object, self.as_expr(key)?)
            }
            Val::Nil => unsupported("index nil"),
            _ => unsupported(format!("index {}", val_text(object))),
        }
    }

    fn unresolved_key(&mut self, key: &Val) -> Run<(Option<Key>, Name)> {
        if key.is_sym() {
            let key = self.as_expr(key)?;
            return Ok((None, expr_text(&key).into()));
        }
        Ok((Key::of(key)?, val_text(key).into()))
    }

    /// The value a slot has after the writes of this path.
    fn overlaid_slot(&self, table: &Table, key: &Key, base: Val) -> Val {
        let Some(id) = table.tid.filter(|_| self.overlaid) else {
            return base;
        };
        let find = |overlay: &Overlay| {
            if overlay.slots.is_empty() {
                return None;
            }
            overlay.slots.get(&(id, key.clone())).cloned()
        };
        self.writes
            .as_ref()
            .and_then(find)
            .or_else(|| find(&self.decoded))
            .unwrap_or(base)
    }

    pub fn slot(&self, table: &Table, key: &Key) -> Val {
        self.overlaid_slot(table, key, table.get(key))
    }

    pub fn read_byte(&self, buf: &Buf, data: &[u8], offset: usize) -> u8 {
        if !self.overlaid {
            return data[offset];
        }
        let find = |overlay: &Overlay| {
            if overlay.bytes.is_empty() {
                return None;
            }
            overlay.bytes.get(&(buf.id, offset)).copied()
        };
        self.writes
            .as_ref()
            .and_then(find)
            .or_else(|| find(&self.decoded))
            .unwrap_or(data[offset])
    }

    fn read_table(&mut self, table: &Rc<Table>, key: &Val) -> Run<Val> {
        let mut key = key.clone();
        if let Val::Expr(expr) = &key {
            let is_state = matches!(&self.state, Val::Table(state) if state.id == table.id);
            if is_state && is_prototype_slot(expr) {
                return Ok(Val::RuntimeMaker);
            }
            let mut known = None;
            if self.arrays.contains(&table.id) {
                known = self.resolve(expr);
                if known.is_none() {
                    self.need_registers(expr);
                }
            }
            match known {
                Some(value) => key = Val::int(value),
                None if self.walk_only && expr.is_missing() => {
                    return Ok(Val::expr(Expr::Missing(None)));
                }
                None => {
                    return unsupported(format!(
                        "symbolic index into a concrete VM table (key {})",
                        expr_text(expr)
                    ));
                }
            }
        }
        let Some(key) = Key::of(&key)? else {
            return Ok(Val::Nil);
        };
        let mut value = table.get(&key);
        if table.tid.is_none() {
            return Ok(value);
        }
        value = self.overlaid_slot(table, &key, value);
        if value.is_nil()
            && let Some(late) = self.dump.late(table, &key)
        {
            return Ok(late);
        }
        if !self.dump.is_lazy(table) {
            return Ok(value);
        }
        // The walk decrypted the operand of this constant: it is another one
        // than the dump has.
        let operands = key
            .int()
            .and_then(|_| Dump::operands_of(table, &self.arrays));
        if self.overlaid
            && let Some(operands) = &operands
        {
            let base = operands.get(&key);
            let operand = self.overlaid_slot(operands, &key, base.clone());
            if !operand.same(&base) {
                return Ok(self
                    .decode(table, &key, &operand)
                    .unwrap_or_else(|| Val::expr(Expr::Missing(Some(key)))));
            }
        }
        let is_state = matches!(&self.state, Val::Table(state) if state.id == table.id);
        if !value.is_nil() || is_state || !matches!(key, Key::Int(_) | Key::Str(_)) {
            return Ok(value);
        }
        if let Some(value) = self.decode_plain(table, &key, operands.as_deref()) {
            return Ok(value);
        }
        if self.is_making() {
            return Ok(Val::Nil);
        }
        Ok(Val::expr(Expr::Missing(Some(key))))
    }

    /// A lazy constant whose operand changed.
    fn decode(&mut self, table: &Table, key: &Key, operand: &Val) -> Option<Val> {
        if !self.can_decode(table, operand) {
            return None;
        }
        let path = self.dump.path(table.tid?)?;
        let operand = number_text(operand.num()?);
        let request = format!("{path},{}@{operand}", key.int()?);
        self.dump.constant(table, request, Some(&operand))
    }

    /// A lazy constant that the script had not read yet.
    fn decode_plain(&mut self, table: &Table, key: &Key, operands: Option<&Table>) -> Option<Val> {
        let path = self.dump.path(table.tid?)?;
        let request = match key {
            Key::Int(key) => format!("{path},{key}"),
            Key::Str(text) => {
                let name: String = text.iter().copied().map(char::from).collect();
                let is_number = !name.is_empty() && name.bytes().all(|byte| byte.is_ascii_digit());
                if is_number || name.contains([',', ';']) {
                    return None;
                }
                format!("{path},{name}")
            }
            _ => return None,
        };
        if let Some(value) = self.dump.known(&request) {
            return Some(value);
        }
        let operand = operands.map_or(Val::Nil, |operands| self.slot(operands, key));
        if key.int().is_some() && !self.can_decode(table, &operand) {
            return None;
        }
        let operand = operand.num().map(number_text);
        self.dump.constant(table, request, operand.as_deref())
    }

    /// Whether an operand can name a constant: not while it is encrypted.
    fn can_decode(&self, table: &Table, operand: &Val) -> bool {
        let Some(operand) = operand.num() else {
            return true;
        };
        if !(0.0..=1_000_000.0).contains(&operand) {
            return false;
        }
        let slots = [0, -1, -2, -3, -4].into_iter();
        slots
            .filter_map(|slot| table.int(slot).table().cloned())
            .all(|pool| {
                let (text, offsets) = match (pool.int(5), pool.int(6), pool.int(7)) {
                    (Val::Buf(text), Val::Table(offsets), _)
                    | (_, Val::Buf(text), Val::Table(offsets)) => (text, offsets),
                    _ => return true,
                };
                let offset = self.slot(&offsets, &Key::number(operand)).num();
                let length = text.data.borrow().len() as f64;
                offset.is_none_or(|offset| (0.0..length).contains(&offset))
            })
    }

    pub fn read_list(&mut self, list: &Rc<List>, key: &Val) -> Run<Val> {
        if key.is_sym() {
            let object = Rc::new(Expr::List(Rc::clone(list)));
            return Ok(Val::expr(Expr::Index(object, self.as_expr(key)?)));
        }
        let Some(key) = Key::of(key)? else {
            return Ok(Val::Nil);
        };
        if is_count(list, &key) {
            return Ok(list.length());
        }
        if let Key::Int(index) = key
            && index >= 1
        {
            let items = list.items.borrow();
            if let Some(value) = items.get(index as usize - 1) {
                return Ok(value.clone());
            }
            let rest = index - items.len() as i64;
            return Ok(list.tail.as_ref().map_or(Val::Nil, |tail| tail.at(rest)));
        }
        let extra = list.extra.borrow();
        match extra.iter().find(|(name, _)| *name == key) {
            Some((_, value)) => Ok(value.clone()),
            None => unsupported("packed list index"),
        }
    }

    pub fn write(&mut self, object: &Val, key: &Val, value: Val) -> Run<()> {
        let (target, value) = match object {
            Val::Regs => return self.write_register(key, value),
            Val::Frame(frame) => {
                let Some(reg) = key.as_int() else {
                    return unsupported("symbolic store into a captured frame");
                };
                self.frame_uses.insert((*frame, reg));
                (Expr::Upval(Up(*frame, Some(reg))), value)
            }
            Val::Env => match field_name(key) {
                Some(name) => (Expr::Global(name), value),
                None => (Expr::Index(global("_ENV"), self.as_expr(key)?), value),
            },
            Val::OpenUps => {
                if let (Val::Nil, Some(reg)) = (value, key.as_int()) {
                    self.out.push(super::code::Stmt::Close(reg));
                }
                return Ok(());
            }
            Val::RegBox(_) if self.model.v14 => {
                return unsupported("write through an unresolved open upvalue box");
            }
            Val::Nil if self.model.v14 => {
                let key = self.unresolved_key(key)?;
                self.unresolved.insert(key, value);
                return Ok(());
            }
            // Part of a table that never was there when the dump was made.
            Val::RegBox(_) | Val::Nil => return Ok(()),
            Val::Boxed(_) => {
                let object = self.as_expr(object)?;
                (Expr::Index(object, self.as_expr(key)?), value)
            }
            Val::Table(table) => return self.write_table(table, key, value),
            Val::List(list) => {
                write_list(list, key, value)?;
                return Ok(());
            }
            Val::Expr(expr) => {
                if let Expr::BoxPart(index, _) = &**expr
                    && let Val::Expr(key) = key
                    && let Expr::BoxPart(index2, _) = &**key
                    && index == index2
                {
                    (Expr::Upval(Up(*index, None)), value)
                } else {
                    let object = self.as_expr(object)?;
                    (Expr::Index(object, self.as_expr(key)?), value)
                }
            }
            _ => return unsupported(format!("store into {}", val_text(object))),
        };
        let value = self.value_of(value)?;
        self.assign(Rc::new(target), value);
        Ok(())
    }

    fn write_table(&mut self, table: &Rc<Table>, key: &Val, value: Val) -> Run<()> {
        if let Some(Jit::Frame { link, depth: 1.. }) = &table.jit {
            let Some(key) = Key::of(key)? else {
                return unsupported("store at nil into an LPH_JIT loop stack");
            };
            if link.as_ref() == Some(&key) {
                return unsupported("store into an LPH_JIT loop stack link");
            }
            let depth = table.depth().unwrap_or_default();
            let variable = Rc::new(Expr::Pseudo(jit_variable(&key), depth));
            let value = self.value_of(value)?;
            self.assign(Rc::clone(&variable), value);
            table.set(key, Val::Expr(variable));
            return Ok(());
        }
        let is_code = self.arrays.contains(&table.id);
        let mut known = |value: Val| match &value {
            Val::Expr(expr) if is_code => match self.resolve(expr) {
                Some(number) => Val::int(number),
                None => {
                    self.need_registers(expr);
                    value
                }
            },
            _ => value,
        };
        let (key, value) = (known(key.clone()), known(value));
        if key.is_sym() {
            return unsupported("symbolic key store into a concrete VM table");
        }
        if is_code {
            if value.is_sym() {
                self.out.clear();
                return unsupported("symbolic value store into proto array");
            }
            self.mutated = true;
        }
        let Some(key) = Key::of(&key)? else {
            return unsupported("store at nil");
        };
        match table.tid.filter(|_| self.overlaid) {
            Some(id) => {
                let writes = self.writes.get_or_insert_default();
                writes.slots.insert((id, key), value);
            }
            None => table.set(key, value),
        }
        Ok(())
    }
}

fn is_count(list: &List, key: &Key) -> bool {
    match &list.count {
        Some(count) => count == key,
        None => *key == text_key("n"),
    }
}

/// Stores into a packed list; its length stays as it is.
pub fn write_list(list: &List, key: &Val, value: Val) -> Run<()> {
    let Some(key) = Key::of(key)? else {
        return unsupported("store at nil");
    };
    if is_count(list, &key) {
        return Ok(());
    }
    if let Key::Int(index) = key
        && index >= 1
    {
        let mut items = list.items.borrow_mut();
        let at = index as usize - 1;
        if at >= items.len() && list.tail.is_none() && at < 1 << 20 {
            items.resize(at + 1, Val::Nil);
        }
        if let Some(slot) = items.get_mut(at) {
            *slot = value;
            return Ok(());
        }
    }
    let mut extra = list.extra.borrow_mut();
    match extra.iter_mut().find(|(name, _)| *name == key) {
        Some((_, slot)) => *slot = value,
        None => extra.push((key, value)),
    }
    Ok(())
}
