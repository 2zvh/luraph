//! The captured state of the VMs: tables, prototypes and constants, and the
//! requests for constants that the script decodes only when it needs them.

use super::model::{Capture, Model};
use super::value::*;
use anyhow::{Context, Result};
use indexmap::IndexMap;
use serde::de::{Deserialize, Deserializer, Error, IgnoredAny, MapAccess, Visitor};
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt;
use std::rc::Rc;

// ---- JSON

/// A value as the harness writes it.
enum Raw<'a> {
    Nil,
    Bool(bool),
    Num(f64),
    Str(&'a str),
    Table(i64),
    Builtin(&'a str),
    Native(i64, Option<i64>),
    Buf(&'a str),
    Global(&'a str),
    Vector([f64; 3]),
    Opaque(&'a str, &'a str),
}

struct RawVisitor;

impl<'de> Visitor<'de> for RawVisitor {
    type Value = Raw<'de>;

    fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("a captured value")
    }

    fn visit_unit<E>(self) -> Result<Self::Value, E> {
        Ok(Raw::Nil)
    }

    fn visit_bool<E>(self, value: bool) -> Result<Self::Value, E> {
        Ok(Raw::Bool(value))
    }

    fn visit_i64<E>(self, value: i64) -> Result<Self::Value, E> {
        Ok(Raw::Num(value as f64))
    }

    fn visit_u64<E>(self, value: u64) -> Result<Self::Value, E> {
        Ok(Raw::Num(value as f64))
    }

    fn visit_f64<E>(self, value: f64) -> Result<Self::Value, E> {
        Ok(Raw::Num(value))
    }

    fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Self::Value, A::Error> {
        let mut value = None;
        let mut proto = None;
        let mut source = "";
        while let Some(key) = map.next_key::<&str>()? {
            match key {
                "s" => value = Some(Raw::Str(map.next_value()?)),
                "t" => value = Some(Raw::Table(map.next_value()?)),
                "f" => value = Some(Raw::Builtin(map.next_value()?)),
                "lf" => value = Some(Raw::Native(map.next_value()?, None)),
                "pf" => {
                    if let Raw::Table(id) = map.next_value()? {
                        proto = Some(id);
                    }
                }
                "num" => {
                    value = Some(Raw::Num(match map.next_value()? {
                        "inf" => f64::INFINITY,
                        "-inf" => f64::NEG_INFINITY,
                        "nan" => f64::NAN,
                        "-0" => -0.0,
                        other => return Err(A::Error::custom(format!("unknown number {other}"))),
                    }));
                }
                "b" => value = Some(Raw::Buf(map.next_value()?)),
                "g" => value = Some(Raw::Global(map.next_value()?)),
                "vec" => {
                    let parts: Vec<Raw<'_>> = map.next_value()?;
                    let mut vector = [0.0; 3];
                    for (to, from) in vector.iter_mut().zip(parts) {
                        if let Raw::Num(from) = from {
                            *to = from;
                        }
                    }
                    value = Some(Raw::Vector(vector));
                }
                "u" => value = Some(Raw::Opaque(map.next_value()?, "")),
                "src" => source = map.next_value::<Option<&str>>()?.unwrap_or_default(),
                _ => {
                    map.next_value::<IgnoredAny>()?;
                }
            }
        }
        Ok(match value {
            Some(Raw::Native(id, _)) => Raw::Native(id, proto),
            Some(Raw::Opaque(kind, _)) => Raw::Opaque(kind, source),
            Some(value) => value,
            None => Raw::Opaque("", source),
        })
    }
}

impl<'de: 'a, 'a> Deserialize<'de> for Raw<'a> {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        deserializer.deserialize_any(RawVisitor)
    }
}

#[derive(serde::Deserialize)]
struct RawTable<'a> {
    #[serde(borrow)]
    arr: Vec<Raw<'a>>,
    #[serde(borrow)]
    kv: Vec<(Raw<'a>, Raw<'a>)>,
    /// The table has a metatable: missing fields may appear when read.
    #[serde(default)]
    mt: bool,
    /// Its `__index`, which decodes the constants.
    #[serde(default)]
    mtf: serde_json::Value,
    /// Slots that were decoded from an operand the dump has no longer.
    #[serde(borrow, default)]
    late: Vec<Raw<'a>>,
}

type RawTables<'a> = IndexMap<&'a str, RawTable<'a>>;
type RawCaptures<'a> = IndexMap<&'a str, IndexMap<&'a str, Raw<'a>>>;

#[derive(serde::Deserialize)]
struct RawDump<'a> {
    #[serde(borrow)]
    tables: RawTables<'a>,
    #[serde(borrow)]
    protos: RawCaptures<'a>,
    #[serde(borrow, default)]
    overrides: Vec<(&'a str, Raw<'a>)>,
    #[serde(borrow, default)]
    pid_of_table: IndexMap<&'a str, serde_json::Value>,
    #[serde(borrow, default)]
    proto_arg1: Option<IndexMap<&'a str, Raw<'a>>>,
    #[serde(default)]
    root_callee: serde_json::Value,
    #[serde(default)]
    root_candidates: Option<Vec<serde_json::Value>>,
}

#[derive(serde::Deserialize)]
struct RawAnswer<'a> {
    /// How long it took, in seconds.
    #[serde(default)]
    t: f64,
    #[serde(borrow, default)]
    values: Option<Vec<(&'a str, Raw<'a>)>>,
    #[serde(borrow, default)]
    tables: Option<RawTables<'a>>,
    #[serde(borrow, default)]
    new_protos: Option<RawCaptures<'a>>,
}

fn unhex(text: &str) -> Vec<u8> {
    let digit = |c: u8| char::from(c).to_digit(16).unwrap_or_default() as u8;
    let pairs = text.as_bytes().as_chunks::<2>().0;
    pairs
        .iter()
        .map(|[a, b]| digit(*a) << 4 | digit(*b))
        .collect()
}

fn label(value: &serde_json::Value) -> String {
    match value {
        serde_json::Value::String(text) => text.clone(),
        value => value.to_string(),
    }
}

// ---- patches

/// Changes the walk made in the script's buffers and tables, by path.
#[derive(Clone, Debug, Default)]
pub struct Patches {
    bytes: BTreeMap<String, BTreeMap<usize, u8>>,
    numbers: BTreeMap<String, BTreeMap<i64, f64>>,
}

impl Patches {
    fn is_empty(&self) -> bool {
        self.bytes.is_empty() && self.numbers.is_empty()
    }

    fn bytes_at(&mut self, holder: String) -> &mut BTreeMap<usize, u8> {
        self.bytes.entry(holder).or_default()
    }
}

/// `path,key/offset:hex/...;path/=key:value/...`
impl fmt::Display for Patches {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut separator = "";
        for (holder, bytes) in &self.bytes {
            write!(f, "{separator}{holder}")?;
            separator = ";";
            let mut next = None;
            for (&offset, byte) in bytes {
                if next != Some(offset) {
                    write!(f, "/{offset}:")?;
                }
                write!(f, "{byte:02x}")?;
                next = Some(offset + 1);
            }
        }
        for (path, numbers) in &self.numbers {
            write!(f, "{separator}{path}")?;
            separator = ";";
            for (key, value) in numbers {
                write!(f, "/={key}:{}", number_text(*value))?;
            }
        }
        Ok(())
    }
}

// ---- constants by operand

/// What decodes the constants of a table: tables with the same one share
/// their constant pool.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
enum Decoder {
    Shared(Rc<str>),
    Own(i64),
}

/// Scalars, and flat tables of them.
fn is_flat(value: &Val) -> bool {
    match value {
        Val::Table(table) => !table
            .values()
            .iter()
            .any(|value| matches!(value, Val::Table(_) | Val::Native(_) | Val::Buf(_))),
        Val::Nil => false,
        value => value.is_plain(),
    }
}

fn same_constant(a: &Val, b: &Val) -> bool {
    let (Val::Table(a), Val::Table(b)) = (a, b) else {
        return a.identical(b);
    };
    let (a, b) = (a.entries(), b.entries());
    a.len() == b.len() && {
        let b: Map<_, _> = b.into_iter().collect();
        a.iter()
            .all(|(key, value)| b.get(key).is_some_and(|other| value.identical(other)))
    }
}

// ---- the dump

/// The live session replaced the capture that this walk reads.
#[derive(Debug)]
pub struct Replaced;

impl fmt::Display for Replaced {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("the capture was replaced")
    }
}

impl std::error::Error for Replaced {}

/// Asks the live session for constants: the request, then the patches.
pub type Fetch<'a> = &'a mut dyn FnMut(&str, &str) -> Result<String>;

/// A request that takes this many seconds and gives nothing is not tried again.
const LOST_AFTER: f64 = 1.0;

/// What the live session told, for the next walk over the same capture.
#[derive(Default)]
pub struct Memory {
    answers: Vec<String>,
    /// The changes that the session has, and how many they are.
    sent: (Patches, usize),
    lost: HashSet<String>,
}

impl Memory {
    /// Forgets what only holds for one capture.
    pub fn restart(&mut self) {
        self.answers.clear();
        self.sent = Default::default();
    }
}

struct Holder {
    buf: Rc<Buf>,
    table: i64,
    key: i64,
}

#[derive(Default)]
struct Writes {
    bytes: Map<(u32, usize), u8>,
    numbers: Map<(i64, i64), f64>,
    /// Those the live session has not got yet.
    new_bytes: Vec<(u32, usize)>,
    new_numbers: Vec<(i64, i64)>,
}

/// Constants decrypted here, and the keys for that.
#[derive(Default)]
pub struct Sealed {
    pub done: HashSet<(Option<i64>, i64)>,
    pub keys: Option<Vec<Bytes>>,
}

pub struct Dump<'f> {
    pub models: IndexMap<String, &'static Model>,
    by_position: HashMap<String, String>,
    state_names: HashSet<Name>,
    tables: RefCell<Map<i64, Rc<Table>>>,
    natives: RefCell<Map<i64, Rc<Native>>>,
    /// Functions of Luraph's runtime that the script uses, in that order.
    runtime: RefCell<Map<i64, usize>>,
    holders: RefCell<Map<u32, Holder>>,
    lazy: RefCell<Set<i64>>,
    decoders: RefCell<Map<i64, Decoder>>,
    pub constants: RefCell<IndexMap<String, Val>>,
    late: RefCell<Map<(i64, Key), Val>>,
    by_operand: RefCell<HashMap<(Decoder, String), Option<Val>>>,
    labels: HashMap<i64, String>,
    pub first_arguments: HashMap<i64, f64>,
    pub root: Option<String>,
    /// v14: other functions that may be the script, the likeliest first.
    pub candidates: Vec<String>,
    pub captures: RefCell<IndexMap<String, Rc<Capture>>>,
    by_proto: RefCell<HashMap<i64, Rc<Capture>>>,
    by_state: RefCell<HashMap<i64, Rc<Capture>>>,
    /// What all captures agree on.
    pub shared: Rc<Capture>,
    paths: RefCell<Option<Map<i64, Rc<str>>>>,
    writes: RefCell<Writes>,
    pub memory: RefCell<Memory>,
    decrypted: RefCell<Patches>,
    pub sealed: RefCell<Sealed>,
    fetch: RefCell<Option<Fetch<'f>>>,
    asked: RefCell<HashSet<String>>,
    fetched: Cell<bool>,
    replaced: Cell<bool>,
    pub requests: RefCell<BTreeSet<String>>,
}

use crate::lower::Name;

fn tag_position(tag: &str) -> &str {
    tag.rsplit_once('@').map_or(tag, |(_, position)| position)
}

/// The tag of the interpreter that ran a captured prototype.
pub fn tag_of(capture: &Capture) -> Option<String> {
    match capture.get("__maker")? {
        Val::Str(text) => Some(text.iter().copied().map(char::from).collect()),
        _ => None,
    }
}

pub fn sequence(capture: &Capture) -> Option<i64> {
    capture.get("__seq")?.as_int()
}

impl<'f> Dump<'f> {
    pub fn read(
        json: &str,
        models: Vec<&'static Model>,
        fetch: Option<Fetch<'f>>,
        memory: Memory,
    ) -> Result<Self> {
        let raw: RawDump<'_> = serde_json::from_str(json).context("invalid prototype capture")?;
        let models: IndexMap<_, _> = models
            .into_iter()
            .map(|model| (model.tag.clone(), model))
            .collect();
        let by_position = models
            .keys()
            .map(|tag| (tag_position(tag).to_owned(), tag.clone()))
            .collect();
        let state_names = models.values().flat_map(|model| model.state_names());
        let number = |(key, value): (&str, Raw<'_>)| match value {
            Raw::Num(value) => Some((key.parse().ok()?, value)),
            _ => None,
        };
        let mut dump = Self {
            state_names: state_names.cloned().collect(),
            models,
            by_position,
            tables: RefCell::default(),
            natives: RefCell::default(),
            runtime: RefCell::default(),
            holders: RefCell::default(),
            lazy: RefCell::default(),
            decoders: RefCell::default(),
            constants: RefCell::default(),
            late: RefCell::default(),
            by_operand: RefCell::default(),
            labels: raw
                .pid_of_table
                .iter()
                .filter_map(|(id, pid)| Some((id.parse().ok()?, label(pid))))
                .collect(),
            first_arguments: raw
                .proto_arg1
                .unwrap_or_default()
                .into_iter()
                .filter_map(number)
                .collect(),
            root: (!raw.root_callee.is_null()).then(|| label(&raw.root_callee)),
            candidates: raw.root_candidates.iter().flatten().map(label).collect(),
            captures: RefCell::default(),
            by_proto: RefCell::default(),
            by_state: RefCell::default(),
            shared: Rc::default(),
            paths: RefCell::default(),
            writes: RefCell::default(),
            memory: RefCell::new(memory),
            decrypted: RefCell::default(),
            sealed: RefCell::default(),
            fetch: RefCell::new(fetch),
            asked: RefCell::default(),
            fetched: Cell::new(false),
            replaced: Cell::new(false),
            requests: RefCell::default(),
        };
        dump.load_tables(&raw.tables);
        for (path, value) in &raw.overrides {
            let value = dump.value(value);
            dump.constants
                .borrow_mut()
                .insert((*path).to_owned(), value);
        }
        dump.load_captures(&raw.protos);
        dump.shared = Rc::new(dump.common());
        dump.load_operands();
        let answers = std::mem::take(&mut dump.memory.borrow_mut().answers);
        for answer in &answers {
            dump.take_answer(answer)?;
        }
        dump.fetched.set(!answers.is_empty());
        dump.memory.borrow_mut().answers = answers;
        dump.bind_functions();
        Ok(dump)
    }

    /// Whether it makes no sense to go on with this capture.
    pub fn is_replaced(&self) -> bool {
        self.replaced.get()
    }

    /// Whether the live session still answers.
    pub fn is_live(&self) -> bool {
        self.fetch.borrow().is_some()
    }

    fn value(&self, raw: &Raw<'_>) -> Val {
        match raw {
            Raw::Nil => Val::Nil,
            Raw::Bool(value) => Val::Bool(*value),
            Raw::Num(value) => Val::Num(*value),
            Raw::Str(hex) => Val::Str(unhex(hex).into()),
            Raw::Table(id) => Val::Table(self.make_table(*id)),
            Raw::Builtin(name) => Val::Builtin((*name).into()),
            Raw::Native(id, proto) => {
                let mut natives = self.natives.borrow_mut();
                let native = natives.entry(*id).or_insert_with(|| {
                    Rc::new(Native {
                        id: *id,
                        node: Cell::default(),
                        proto: Cell::default(),
                    })
                });
                if proto.is_some() {
                    native.proto.set(*proto);
                }
                Val::Native(Rc::clone(native))
            }
            Raw::Buf(hex) => Val::Buf(Buf::new(unhex(hex))),
            Raw::Global("ENV") => Val::Env,
            Raw::Global(name) => Val::Builtin((*name).into()),
            Raw::Vector(parts) => Val::expr(Expr::Vector(*parts)),
            Raw::Opaque(kind, source) => Val::expr(Expr::Opaque(
                (*kind).into(),
                String::from_utf8_lossy(&unhex(source)).into(),
            )),
        }
    }

    fn make_table(&self, id: i64) -> Rc<Table> {
        let mut tables = self.tables.borrow_mut();
        let table = tables
            .entry(id)
            .or_insert_with(|| Table::new(Some(id), None));
        Rc::clone(table)
    }

    fn hold(&self, value: &Val, table: i64, key: i64) {
        if let Val::Buf(buf) = value {
            let holder = Holder {
                buf: Rc::clone(buf),
                table,
                key,
            };
            self.holders.borrow_mut().insert(buf.id, holder);
        }
    }

    fn load_tables(&self, raw: &RawTables<'_>) {
        for (id, raw) in raw {
            let Ok(id) = id.parse() else {
                continue;
            };
            let table = self.make_table(id);
            let list: Vec<_> = raw.arr.iter().map(|value| self.value(value)).collect();
            for (key, value) in (1..).zip(&list) {
                self.hold(value, id, key);
            }
            table.fill(list);
            for (key, value) in &raw.kv {
                let (key, value) = (self.value(key), self.value(value));
                if value.is_nil() {
                    continue;
                }
                let key = match &key {
                    Val::Expr(expr) => Key::Ref(Rc::as_ptr(expr) as usize),
                    key => match Key::of(key) {
                        Ok(Some(key)) => key,
                        _ => continue,
                    },
                };
                if let Key::Int(key) = key {
                    self.hold(&value, id, key);
                }
                table.set(key, value);
            }
            for key in &raw.late {
                if let Ok(Some(key)) = Key::of(&self.value(key)) {
                    let value = table.get(&key);
                    if !value.is_nil() {
                        table.set(key.clone(), Val::Nil);
                        self.late.borrow_mut().insert((id, key), value);
                    }
                }
            }
            if raw.mt {
                self.lazy.borrow_mut().insert(id);
            }
            if !raw.mtf.is_null() {
                let decoder = Decoder::Shared(raw.mtf.to_string().into());
                self.decoders.borrow_mut().insert(id, decoder);
            }
        }
    }

    fn load_captures(&self, raw: &RawCaptures<'_>) {
        for (key, raw) in raw {
            let mut capture: Capture = raw
                .iter()
                .map(|(name, value)| ((*name).to_owned(), self.value(value)))
                .collect();
            // The harness may name a chunk otherwise: its position tells.
            if let Some(tag) = tag_of(&capture)
                && !self.models.contains_key(&tag)
                && let Some(known) = self.by_position.get(tag_position(&tag))
            {
                capture.insert("__maker".to_owned(), Val::str(known));
            }
            let capture = Rc::new(capture);
            let id = |value: Option<&Val>| value.and_then(Val::table).and_then(|table| table.tid);
            if let Some(proto) = id(capture.get("self")) {
                self.by_proto
                    .borrow_mut()
                    .insert(proto, Rc::clone(&capture));
            }
            let model = tag_of(&capture).and_then(|tag| self.models.get(&tag));
            let first = model
                .and_then(|model| model.maker)
                .and_then(|maker| maker.args.first());
            if let Some(state) = first.and_then(|arg| id(capture.get(&*arg.name))) {
                self.by_state
                    .borrow_mut()
                    .insert(state, Rc::clone(&capture));
            }
            self.captures
                .borrow_mut()
                .insert((*key).to_owned(), capture);
        }
    }

    /// The variables that have the same value in every capture: helpers and
    /// tables of the whole VM.
    fn common(&self) -> Capture {
        let captures = self.captures.borrow();
        let captures: Vec<_> = captures
            .values()
            .filter(|capture| tag_of(capture).is_some())
            .collect();
        let Some((first, rest)) = captures.split_first() else {
            return Capture::default();
        };
        first
            .iter()
            .filter(|(name, value)| {
                !matches!(name.as_str(), "self" | "__maker" | "__seq")
                    && value.is_captured()
                    && rest.iter().all(|other| {
                        let other = other.get(*name).unwrap_or(&Val::Nil);
                        other.identical(value)
                    })
            })
            .map(|(name, value)| (name.clone(), value.clone()))
            .collect()
    }

    /// Finds the source of the functions in captured tables.
    fn bind_functions(&self) {
        for capture in self.captures.borrow().values() {
            let Ok(model) = self.model_of(capture) else {
                continue;
            };
            for (name, value) in capture.iter() {
                let Val::Table(table) = value else {
                    continue;
                };
                for (key, value) in table.entries() {
                    let Val::Native(native) = value else {
                        continue;
                    };
                    if native.node.get().is_some() {
                        continue;
                    }
                    let source = &model.source;
                    let assigned = || {
                        let name = name.chars().map(|c| c as u8).collect();
                        source.assigned.get(&(name, key.clone())).copied()
                    };
                    if let Some(node) = source.functions.get(&key).copied().or_else(assigned) {
                        native.node.set(Some(node));
                    }
                }
            }
        }
    }

    pub fn model_of(&self, capture: &Capture) -> Run<&'static Model> {
        let tag = tag_of(capture).unwrap_or_default();
        match self.models.get(&tag) {
            Some(model) => Ok(model),
            None => super::model::no_source(&tag),
        }
    }

    pub fn capture_of(&self, proto: Option<i64>) -> Option<Rc<Capture>> {
        self.by_proto.borrow().get(&proto?).cloned()
    }

    pub fn capture_of_state(&self, state: Option<i64>) -> Option<Rc<Capture>> {
        self.by_state.borrow().get(&state?).cloned()
    }

    pub fn table(&self, id: i64) -> Option<Rc<Table>> {
        self.tables.borrow().get(&id).cloned()
    }

    /// How messages name a prototype.
    pub fn name_of(&self, proto: &Table) -> String {
        let id = proto.tid.unwrap_or_default();
        match self.labels.get(&id) {
            Some(label) => format!("#{label}"),
            None => format!("t{id}"),
        }
    }

    /// The number of a runtime function the script uses.
    pub fn runtime_number(&self, native: &Native) -> usize {
        let mut runtime = self.runtime.borrow_mut();
        let next = runtime.len() + 1;
        *runtime.entry(native.id).or_insert(next)
    }

    pub fn runtime_count(&self) -> usize {
        self.runtime.borrow().len()
    }

    pub fn is_lazy(&self, table: &Table) -> bool {
        table.tid.is_some_and(|id| self.lazy.borrow().contains(&id))
    }

    pub fn late(&self, table: &Table, key: &Key) -> Option<Val> {
        let late = self.late.borrow();
        if late.is_empty() {
            return None;
        }
        late.get(&(table.tid?, key.clone())).cloned()
    }

    // ---- paths

    /// The shortest path to a table from a captured prototype: its sequence
    /// number, the variable, then keys.
    pub fn path(&self, id: i64) -> Option<Rc<str>> {
        let mut paths = self.paths.borrow_mut();
        paths
            .get_or_insert_with(|| self.find_paths())
            .get(&id)
            .cloned()
    }

    fn find_paths(&self) -> Map<i64, Rc<str>> {
        let mut paths = Map::default();
        let mut queue = Vec::new();
        for capture in self.captures.borrow().values() {
            let Some(seq) = sequence(capture) else {
                continue;
            };
            for (name, value) in capture.iter() {
                if let Val::Table(table) = value
                    && let Some(id) = table.tid
                    && !paths.contains_key(&id)
                {
                    paths.insert(id, format!("{seq},{name}").into());
                    if !self.state_names.contains(name.as_str()) {
                        queue.push(Rc::clone(table));
                    }
                }
            }
        }
        for (path, value) in self.constants.borrow().iter() {
            if let Val::Table(table) = value
                && let Some(id) = table.tid
                && !path.starts_with('!')
                && !paths.contains_key(&id)
            {
                paths.insert(id, path.as_str().into());
                queue.push(Rc::clone(table));
            }
        }
        follow(queue, &mut paths);
        paths
    }

    /// The table that a path names, perhaps of an earlier run.
    fn resolve(&self, path: &str) -> Option<Rc<Table>> {
        if let Some(Val::Table(table)) = self.constants.borrow().get(path) {
            return Some(Rc::clone(table));
        }
        let (parent, last) = path.rsplit_once(',')?;
        if !parent.contains(',') {
            let captures = self.captures.borrow();
            let capture = captures
                .values()
                .rfind(|capture| sequence(capture).is_some_and(|seq| parent.parse() == Ok(seq)))?;
            return capture.get(last)?.table().cloned();
        }
        let key = last.parse().ok()?;
        self.resolve(parent)?.int(key).table().cloned()
    }

    // ---- constants decoded on demand

    /// The table with the operands that the constants of a lazy one are
    /// decoded from.
    fn operands(table: &Table, accept: impl Fn(&Table) -> bool) -> Option<Rc<Table>> {
        if let Val::Table(operands) = table.int(0) {
            return Some(operands);
        }
        (1..=4).find_map(|slot| match table.int(-slot) {
            Val::Table(operands) if accept(&operands) => Some(operands),
            _ => None,
        })
    }

    pub fn operands_of(table: &Table, arrays: &Set<u32>) -> Option<Rc<Table>> {
        Self::operands(table, |operands| arrays.contains(&operands.id))
    }

    fn load_operands(&self) {
        let constants: Vec<_> = {
            let constants = self.constants.borrow();
            let decoded = constants.iter().filter(|(path, _)| path.contains('@'));
            decoded
                .map(|(path, value)| (path.clone(), value.clone()))
                .collect()
        };
        for (path, value) in constants {
            if let Some((parent, last)) = path.rsplit_once(',')
                && let Some((_, operand)) = last.split_once('@')
                && let Some(id) = self.resolve(parent).and_then(|table| table.tid)
            {
                self.add_operand(id, operand, &value);
            }
        }
        let lazy: Vec<_> = self.lazy.borrow().iter().copied().collect();
        for id in lazy {
            let Some(table) = self.table(id) else {
                continue;
            };
            let has_items = |operands: &Table| {
                let mut keys = operands.entries().into_iter().map(|(key, _)| key);
                keys.any(|key| key.int().is_some_and(|key| key >= 1))
            };
            let Some(operands) = Self::operands(&table, has_items) else {
                continue;
            };
            for (key, value) in table.entries() {
                if let Some(key) = key.int()
                    && key >= 1
                    && let Val::Num(operand) = operands.int(key)
                {
                    self.add_operand(id, &number_text(operand), &value);
                }
            }
        }
    }

    fn decoder(&self, id: i64) -> Decoder {
        let decoders = self.decoders.borrow();
        decoders.get(&id).cloned().unwrap_or(Decoder::Own(id))
    }

    fn add_operand(&self, id: i64, operand: &str, value: &Val) {
        if !is_flat(value) {
            return;
        }
        let key = (self.decoder(id), operand.to_owned());
        let mut known = self.by_operand.borrow_mut();
        let entry = known.entry(key).or_insert_with(|| Some(value.clone()));
        if entry
            .as_ref()
            .is_some_and(|other| !same_constant(other, value))
        {
            // Not a function of the operand.
            *entry = None;
        }
    }

    /// A constant that another table with the same decoder has for the same
    /// operand.
    fn same_operand(&self, table: &Table, operand: &str) -> Option<Val> {
        let key = (self.decoder(table.tid?), operand.to_owned());
        self.by_operand.borrow().get(&key).cloned().flatten()
    }

    /// A constant that an earlier request gave.
    pub fn known(&self, request: &str) -> Option<Val> {
        let constants = self.constants.borrow();
        let value = constants.get(request).filter(|value| !value.is_nil());
        value.cloned()
    }

    /// The value of a constant of `table`: from an earlier request, from the
    /// operand it is decoded from, or from the live session. If none has it,
    /// notes the request for the next run of the script.
    pub fn constant(&self, table: &Table, request: String, operand: Option<&str>) -> Option<Val> {
        self.known(&request)
            .or_else(|| self.same_operand(table, operand?))
            .or_else(|| self.request(request))
    }

    pub fn request(&self, request: String) -> Option<Val> {
        let value = self.known(&request).or_else(|| self.ask(&request));
        if value.is_none() && !self.memory.borrow().lost.contains(&request) {
            self.requests.borrow_mut().insert(request);
        }
        value
    }

    fn ask(&self, request: &str) -> Option<Val> {
        let mut fetch = self.fetch.borrow_mut();
        let ask = fetch.as_mut()?;
        if self.memory.borrow().lost.contains(request)
            || !self.asked.borrow_mut().insert(request.to_owned())
        {
            return None;
        }
        let patches = self.take_patches();
        let patches = if patches.is_empty() {
            "=".to_owned()
        } else {
            format!("+{patches}")
        };
        let answer = if self.fetched.replace(true) {
            ask(request, &patches)
        } else {
            ask(&format!("*{request}"), &patches)
        };
        let result = answer.and_then(|answer| {
            let (value, time) = self.take_answer(&answer)?;
            let memory = &mut *self.memory.borrow_mut();
            if value.is_none() && time > LOST_AFTER {
                memory.lost.insert(request.to_owned());
            }
            memory.answers.push(answer);
            Ok(value)
        });
        result.unwrap_or_else(|error| {
            *fetch = None;
            if error.is::<Replaced>() {
                self.replaced.set(true);
                return None;
            }
            let error = format!("{error:#}");
            let end = error
                .char_indices()
                .nth(200)
                .map_or(error.len(), |(at, _)| at);
            progress!(
                "[!] live constant request failed ({}): back to constant rounds",
                &error[..end]
            );
            None
        })
    }

    /// Keeps what an answer has. Gives the last value, and how long it took.
    fn take_answer(&self, json: &str) -> Result<(Option<Val>, f64)> {
        let answer: RawAnswer<'_> = serde_json::from_str(json).context("invalid answer")?;
        if let Some(mut tables) = answer.tables {
            tables.retain(|id, _| {
                let id = id.parse().unwrap_or_default();
                !self.tables.borrow().contains_key(&id)
            });
            self.load_tables(&tables);
        }
        if let Some(captures) = answer.new_protos.filter(|captures| !captures.is_empty()) {
            self.load_captures(&captures);
            *self.paths.borrow_mut() = None;
        }
        let mut last = None;
        for (path, raw) in answer.values.unwrap_or_default() {
            let value = self.value(&raw);
            last = (!value.is_nil()).then(|| value.clone());
            if value.is_nil() {
                continue;
            }
            let mut constants = self.constants.borrow_mut();
            constants.insert(path.to_owned(), value.clone());
            drop(constants);
            if path.starts_with('!') {
                continue;
            }
            let (parent, name) = path.rsplit_once(',').unwrap_or(("", path));
            if let Some(table) = self.resolve(parent) {
                match (name.split_once('@'), name.parse()) {
                    (Some((_, operand)), _) => {
                        self.add_operand(table.tid.unwrap_or_default(), operand, &value);
                    }
                    (None, Ok(key)) => table.set(Key::Int(key), value.clone()),
                    (None, Err(_)) => table.set(text_key(name), value.clone()),
                }
            }
            if let Val::Table(table) = &value
                && let Some(id) = table.tid
                && let Some(paths) = &mut *self.paths.borrow_mut()
                && !paths.contains_key(&id)
            {
                paths.insert(id, path.into());
                follow(vec![Rc::clone(table)], paths);
            }
        }
        Ok((last, answer.t))
    }

    // ---- patches

    /// Notes a byte that the walk wrote into a buffer of the dump.
    pub fn write_byte(&self, buf: u32, offset: usize, value: u8) {
        if self.holders.borrow().contains_key(&buf) {
            let mut writes = self.writes.borrow_mut();
            writes.bytes.insert((buf, offset), value);
            writes.new_bytes.push((buf, offset));
        }
    }

    pub fn write_number(&self, table: i64, key: i64, value: f64) {
        let mut writes = self.writes.borrow_mut();
        writes.numbers.insert((table, key), value);
        writes.new_numbers.push((table, key));
    }

    fn holder_path(&self, buf: u32) -> Option<String> {
        let (table, key) = {
            let holders = self.holders.borrow();
            let holder = holders.get(&buf)?;
            (holder.table, holder.key)
        };
        Some(format!("{},{key}", self.path(table)?))
    }

    fn add_byte(&self, patches: &mut Patches, (buf, offset): (u32, usize), value: u8) {
        let holders = self.holders.borrow();
        let Some(holder) = holders.get(&buf) else {
            return;
        };
        if holder.buf.data.borrow().get(offset) != Some(&value)
            && let Some(path) = self.path(holder.table)
        {
            let path = format!("{path},{}", holder.key);
            patches.bytes_at(path).insert(offset, value);
        }
    }

    fn add_number(&self, patches: &mut Patches, (table, key): (i64, i64), value: f64) {
        let before = self.table(table).map(|table| table.int(key));
        if before.and_then(|before| before.num()) != Some(value)
            && let Some(path) = self.path(table)
        {
            let numbers = patches.numbers.entry(path.to_string()).or_default();
            numbers.insert(key, value);
        }
    }

    /// A constant pool entry that was decrypted here.
    pub fn decrypt(&self, buf: &Buf, at: usize, plain: &[u8], offsets: &Table, key: i64, to: i64) {
        let mut decrypted = self.decrypted.borrow_mut();
        if let Some(path) = self.holder_path(buf.id) {
            let bytes = plain.iter().enumerate();
            let bytes = bytes.map(|(index, byte)| (at + index, *byte));
            decrypted.bytes_at(path).extend(bytes);
        }
        if let Some(path) = offsets.tid.and_then(|id| self.path(id)) {
            let numbers = decrypted.numbers.entry(path.to_string()).or_default();
            numbers.insert(key, to as f64);
        }
    }

    /// Changes that the live session does not have.
    fn take_patches(&self) -> Patches {
        const REMEMBERED: usize = 50_000;
        let mut patches = self.decrypted.take();
        let (bytes, numbers) = {
            let mut writes = self.writes.borrow_mut();
            let bytes = std::mem::take(&mut writes.new_bytes);
            let numbers = std::mem::take(&mut writes.new_numbers);
            let bytes: Vec<_> = bytes
                .into_iter()
                .map(|at| (at, writes.bytes[&at]))
                .collect();
            let numbers: Vec<_> = numbers
                .into_iter()
                .map(|at| (at, writes.numbers[&at]))
                .collect();
            (bytes, numbers)
        };
        for (at, value) in bytes {
            self.add_byte(&mut patches, at, value);
        }
        for (at, value) in numbers {
            self.add_number(&mut patches, at, value);
        }
        let (sent, count) = &mut self.memory.borrow_mut().sent;
        for (holder, bytes) in &mut patches.bytes {
            let known = sent.bytes.get(holder);
            bytes.retain(|offset, value| known.and_then(|known| known.get(offset)) != Some(value));
        }
        for (path, numbers) in &mut patches.numbers {
            let known = sent.numbers.get(path);
            numbers.retain(|key, value| known.and_then(|known| known.get(key)) != Some(value));
        }
        patches.bytes.retain(|_, bytes| !bytes.is_empty());
        patches.numbers.retain(|_, numbers| !numbers.is_empty());
        if *count < REMEMBERED {
            for (holder, bytes) in &patches.bytes {
                *count += bytes.len();
                sent.bytes_at(holder.clone()).extend(bytes);
            }
            for (path, numbers) in &patches.numbers {
                *count += numbers.len();
                let known = sent.numbers.entry(path.clone()).or_default();
                known.extend(numbers);
            }
        }
        patches
    }

    /// All changes of the walk, for the next run of the script.
    pub fn patches(&self) -> String {
        let mut patches = Patches::default();
        let writes = self.writes.borrow();
        for (at, value) in &writes.bytes {
            self.add_byte(&mut patches, *at, *value);
        }
        for (at, value) in &writes.numbers {
            self.add_number(&mut patches, *at, *value);
        }
        patches.to_string()
    }

    /// Whether patches of an earlier run, with its paths, are the same.
    pub fn same_patches(&self, old: &str, new: &str) -> bool {
        if old == new {
            return true;
        }
        let current = |path: &str| {
            let id = self.resolve(path).and_then(|table| table.tid);
            id.and_then(|id| self.path(id)).unwrap_or(path.into())
        };
        let mut renamed: Vec<_> = old
            .split(';')
            .filter(|spec| !spec.is_empty())
            .map(|spec| {
                let (head, rest) = spec.split_once('/').unwrap_or((spec, ""));
                if rest.starts_with('=') {
                    return format!("{}/{rest}", current(head));
                }
                let (path, key) = head.rsplit_once(',').unwrap_or(("", head));
                format!("{},{key}/{rest}", current(path))
            })
            .collect();
        let mut wanted: Vec<_> = new.split(';').filter(|spec| !spec.is_empty()).collect();
        renamed.sort_unstable();
        wanted.sort_unstable();
        renamed == wanted
    }

    /// Strings of 32 bytes in the dump: constants may be sealed with one.
    pub fn keys(&self) -> Vec<Bytes> {
        let mut sealed = self.sealed.borrow_mut();
        let keys = sealed.keys.get_or_insert_with(|| {
            let mut seen = HashSet::new();
            let tables = self.tables.borrow();
            let values = tables.values().flat_map(|table| table.values());
            values
                .filter_map(|value| match value {
                    Val::Str(text) if text.len() == 32 => Some(text),
                    _ => None,
                })
                .filter(|text| seen.insert(Rc::clone(text)))
                .collect()
        });
        keys.clone()
    }
}

impl Drop for Dump<'_> {
    /// Tables refer to each other in cycles.
    fn drop(&mut self) {
        for table in self.tables.get_mut().values() {
            table.clear();
        }
    }
}

/// Extends the paths of `queue` to the tables inside.
fn follow(queue: Vec<Rc<Table>>, paths: &mut Map<i64, Rc<str>>) {
    let mut at = 0;
    let mut queue = queue;
    while let Some(table) = queue.get(at).cloned() {
        at += 1;
        let Some(path) = table.tid.and_then(|id| paths.get(&id)).cloned() else {
            continue;
        };
        for (key, inner) in table.tables() {
            if let (Key::Int(key), Some(id)) = (key, inner.tid)
                && !paths.contains_key(&id)
            {
                paths.insert(id, format!("{path},{key}").into());
                queue.push(inner);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const DUMP: &str = r#"{"root_callee":null,"overrides":[["1,P,9@7",{"s":"6869"}]],
        "protos":{"4":{"__seq":1,"self":{"t":1},"P":{"t":1},"b":{"b":"00ff10"}}},
        "tables":{"1":{"arr":[5,null,{"t":2}],"kv":[[{"s":"61"},{"num":"inf"}],[0,{"t":3}]],"mt":true},
                  "2":{"arr":[{"b":"0102030405"},{"lf":7,"pf":{"t":1}}],"kv":[]},
                  "3":{"arr":[7],"kv":[[9,8]]}},
        "pid_of_table":{"1":4},"proto_arg1":{"4":12}}"#;

    #[test]
    fn reads_a_dump_and_finds_paths() {
        let dump = Dump::read(DUMP, Vec::new(), None, Memory::default()).unwrap();
        let table = dump.table(1).unwrap();
        assert_eq!(table.int(1).num(), Some(5.0));
        assert!(table.int(2).is_nil());
        assert_eq!(table.get(&text_key("a")).num(), Some(f64::INFINITY));
        assert_eq!(dump.path(2).as_deref(), Some("1,self,3"));
        assert_eq!(dump.resolve("1,P,3").unwrap().tid, Some(2));
        assert_eq!(dump.name_of(&table), "#4");
        // Slot 1 was decoded from operand 7, and so was the override.
        assert!(dump.same_operand(&table, "7").is_none());
        assert_eq!(dump.first_arguments[&4], 12.0);
    }

    #[test]
    fn writes_patches() {
        let dump = Dump::read(DUMP, Vec::new(), None, Memory::default()).unwrap();
        let Val::Buf(buf) = dump.table(2).unwrap().int(1) else {
            panic!()
        };
        for (offset, byte) in [(0, 1), (1, 9), (2, 10), (4, 255)] {
            dump.write_byte(buf.id, offset, byte);
        }
        dump.write_number(3, 1, 8.0);
        dump.write_number(3, 9, 8.0);
        let patches = dump.patches();
        assert_eq!(patches, "1,self,3,1/1:090a/4:ff;1,self,0/=1:8");
        assert!(dump.same_patches("1,P,0/=1:8;1,P,3,1/1:090a/4:ff", &patches));
        assert_eq!(dump.take_patches().to_string(), patches);
        assert!(dump.take_patches().is_empty());
    }
}
