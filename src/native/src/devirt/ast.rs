//! Typed syntax trees of VM source files, read from luau-ast's JSON.
//!
//! A tree is built once per source file and lives as long as the program, so
//! nodes are plain `&'static` references and their address is their identity.

use crate::lower::{Name, Op, UnOp};
use anyhow::{Context, Result, bail};
use std::cell::{Cell, OnceCell};
use std::collections::{HashMap, HashSet};
use std::fmt;
use std::rc::Rc;
use std::sync::atomic::{AtomicU32, Ordering};

/// Identity of a local: one number per declaration, over all source files.
pub type Decl = u32;
pub type Node = &'static Expr;
/// Expression lists that `step::strip_save_restore` edits in place.
pub type Slots = Vec<Cell<Node>>;

#[derive(Clone, Copy, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Loc {
    pub line: u32,
    pub col: u32,
    pub end_line: u32,
    pub end_col: u32,
}

impl fmt::Display for Loc {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Self {
            line,
            col,
            end_line,
            end_col,
        } = self;
        write!(f, "{line},{col} - {end_line},{end_col}")
    }
}

#[derive(Debug)]
pub struct Local {
    pub name: Name,
    pub at: Loc,
    pub decl: Decl,
}

#[derive(Debug)]
pub struct Function {
    pub at: Loc,
    pub args: Vec<&'static Local>,
    pub vararg: bool,
    pub body: Vec<Stat>,
    own: OnceCell<Vec<&'static Local>>,
    all: OnceCell<HashSet<Decl>>,
}

#[derive(Debug)]
pub struct Stat {
    pub at: Loc,
    pub kind: StatKind,
}

#[derive(Debug)]
pub enum StatKind {
    Block(Vec<Stat>),
    Local(Vec<&'static Local>, Slots),
    Assign(Slots, Slots),
    Compound(Op, Node, Node),
    /// The else part is a block or another `if`.
    If(Node, Vec<Stat>, Option<&'static Stat>),
    While(Node, Vec<Stat>),
    Repeat(Node, Vec<Stat>),
    For(&'static Local, [Option<Node>; 3], Vec<Stat>),
    ForIn(Vec<&'static Local>, Vec<Node>, Vec<Stat>),
    Return(Vec<Node>),
    Break,
    Continue,
    Expr(Node),
    LocalFunction(&'static Local, Node),
    Other(String, Vec<Node>),
}

#[derive(Debug)]
pub struct Expr {
    pub at: Loc,
    pub kind: Kind,
}

#[derive(Debug)]
pub enum Kind {
    Nil,
    Bool(bool),
    Num(f64),
    Str(Rc<[u8]>),
    Varargs,
    Local(&'static Local),
    Global(Name),
    Group(Node),
    Index(Node, Node),
    /// A field by name, as `a.b` or `a:b`.
    Field(Node, Rc<[u8]>),
    Call {
        func: Node,
        args: Vec<Node>,
        method: bool,
    },
    Function(Function),
    Table(Vec<Item>),
    Binary(Op, Node, Node),
    Unary(UnOp, Node),
    IfElse(Node, Node, Node),
    Assert(Node),
    Other(String, Vec<Node>),
}

#[derive(Debug)]
pub enum Item {
    List(Node),
    Record(Rc<[u8]>, Node),
    General(Node, Node),
}

impl Item {
    pub fn value(&self) -> Node {
        match self {
            Self::List(value) | Self::Record(_, value) | Self::General(_, value) => value,
        }
    }
}

impl Expr {
    pub fn local(&self) -> Option<&'static Local> {
        match self.kind {
            Kind::Local(local) => Some(local),
            _ => None,
        }
    }

    pub fn function(&'static self) -> Option<&'static Function> {
        match &self.kind {
            Kind::Function(function) => Some(function),
            _ => None,
        }
    }

    /// The expression without parentheses around it.
    pub fn unwrap(&'static self) -> Node {
        let mut node = self;
        while let Kind::Group(inner) = node.kind {
            node = inner;
        }
        node
    }

    /// May give any number of values when it ends a list.
    pub fn is_open(&self) -> bool {
        matches!(self.kind, Kind::Call { .. } | Kind::Varargs)
    }
}

impl Function {
    /// The declarations of the function itself, not of functions inside.
    pub fn own_locals(&'static self) -> &'static [&'static Local] {
        self.own.get_or_init(|| {
            let mut seen = HashMap::new();
            let mut found = self.args.clone();
            for stat in &self.body {
                visit(Any::Stat(stat), &mut |node| {
                    found.extend(declared(node));
                    !matches!(
                        node,
                        Any::Expr(Expr {
                            kind: Kind::Function(_),
                            ..
                        })
                    )
                });
            }
            found.retain(|local| seen.insert(local.decl, ()).is_none());
            found
        })
    }

    /// Everything declared anywhere inside, parameters included.
    pub fn declares(&'static self, decl: Decl) -> bool {
        self.all
            .get_or_init(|| {
                let mut found: HashSet<_> = self.args.iter().map(|arg| arg.decl).collect();
                for stat in &self.body {
                    visit(Any::Stat(stat), &mut |node| {
                        found.extend(declared(node).iter().map(|local| local.decl));
                        if let Any::Expr(Expr {
                            kind: Kind::Function(function),
                            ..
                        }) = node
                        {
                            found.extend(function.args.iter().map(|arg| arg.decl));
                        }
                        true
                    });
                }
                found
            })
            .contains(&decl)
    }
}

/// What a statement declares in its own function.
fn declared(node: Any) -> Vec<&'static Local> {
    let Any::Stat(stat) = node else {
        return Vec::new();
    };
    match &stat.kind {
        StatKind::Local(vars, _) | StatKind::ForIn(vars, ..) => vars.clone(),
        StatKind::For(local, ..) | StatKind::LocalFunction(local, _) => vec![local],
        _ => Vec::new(),
    }
}

#[derive(Clone, Copy)]
pub enum Any {
    Stat(&'static Stat),
    Expr(Node),
}

/// Visits a tree in source order; `action` tells whether to go into a node.
pub fn visit(node: Any, action: &mut impl FnMut(Any) -> bool) {
    if !action(node) {
        return;
    }
    match node {
        Any::Stat(stat) => {
            let mut exprs = |nodes: &[Node]| {
                for &node in nodes {
                    visit(Any::Expr(node), action);
                }
            };
            match &stat.kind {
                StatKind::Block(_) | StatKind::Break | StatKind::Continue => {}
                StatKind::Local(_, values) => exprs(&read(values)),
                StatKind::Assign(vars, values) => {
                    exprs(&read(vars));
                    exprs(&read(values));
                }
                StatKind::Compound(_, var, value) => exprs(&[var, value]),
                StatKind::If(cond, ..) | StatKind::While(cond, _) | StatKind::Repeat(cond, _) => {
                    exprs(&[cond]);
                }
                StatKind::For(_, header, _) => {
                    header.iter().flatten().for_each(|&node| exprs(&[node]));
                }
                StatKind::ForIn(_, values, _)
                | StatKind::Return(values)
                | StatKind::Other(_, values) => exprs(values),
                StatKind::Expr(node) | StatKind::LocalFunction(_, node) => exprs(&[node]),
            }
            for stat in blocks(stat).into_iter().flatten() {
                visit(Any::Stat(stat), action);
            }
            if let StatKind::If(_, _, Some(other)) = &stat.kind {
                visit(Any::Stat(other), action);
            }
        }
        Any::Expr(expr) => {
            let mut exprs = |nodes: &[Node]| {
                for &node in nodes {
                    visit(Any::Expr(node), action);
                }
            };
            match &expr.kind {
                Kind::Group(a) | Kind::Field(a, _) | Kind::Unary(_, a) | Kind::Assert(a) => {
                    exprs(&[a]);
                }
                Kind::Index(a, b) | Kind::Binary(_, a, b) => exprs(&[a, b]),
                Kind::IfElse(a, b, c) => exprs(&[a, b, c]),
                Kind::Call { func, args, .. } => {
                    exprs(&[func]);
                    exprs(args);
                }
                Kind::Function(function) => {
                    for stat in &function.body {
                        visit(Any::Stat(stat), action);
                    }
                }
                Kind::Table(items) => {
                    for item in items {
                        if let Item::General(key, _) = item {
                            exprs(&[key]);
                        }
                        exprs(&[item.value()]);
                    }
                }
                Kind::Other(_, nodes) => exprs(nodes),
                Kind::Nil
                | Kind::Bool(_)
                | Kind::Num(_)
                | Kind::Str(_)
                | Kind::Varargs
                | Kind::Local(_)
                | Kind::Global(_) => {}
            }
        }
    }
}

/// Visits every node of a function, the function's own node excepted.
pub fn visit_function(function: &'static Function, action: &mut impl FnMut(Any) -> bool) {
    for stat in &function.body {
        visit(Any::Stat(stat), action);
    }
}

pub fn read(slots: &Slots) -> Vec<Node> {
    slots.iter().map(Cell::get).collect()
}

/// The statement list a statement holds, its else part excepted.
pub fn blocks(stat: &'static Stat) -> Option<&'static [Stat]> {
    match &stat.kind {
        StatKind::Block(body)
        | StatKind::If(_, body, _)
        | StatKind::While(_, body)
        | StatKind::Repeat(_, body)
        | StatKind::For(_, _, body)
        | StatKind::ForIn(_, _, body) => Some(body),
        _ => None,
    }
}

// ---- reader

static NEXT_DECL: AtomicU32 = AtomicU32::new(0);

/// Reads the output of luau-ast. With `plain`, parentheses and type
/// assertions are dropped and `repeat ... until false` becomes `while true`,
/// which is how the v14 engine wants its sources.
pub fn parse(json: &[u8], plain: bool) -> Result<&'static [Stat]> {
    let mut reader = Reader {
        text: json,
        at: 0,
        plain,
        locals: HashMap::new(),
        names: HashMap::new(),
    };
    let mut body = None;
    reader.object(|reader, key| {
        if key == b"root" {
            let Some(stat) = reader.stat()? else {
                bail!("missing syntax tree");
            };
            let StatKind::Block(stats) = stat.kind else {
                bail!("the syntax tree is not a block");
            };
            body = Some(stats);
            Ok(())
        } else {
            reader.skip()
        }
    })?;
    Ok(Box::leak(
        body.context("missing syntax tree")?.into_boxed_slice(),
    ))
}

struct Reader<'a> {
    text: &'a [u8],
    at: usize,
    plain: bool,
    locals: HashMap<Loc, &'static Local>,
    names: HashMap<Vec<u8>, Name>,
}

fn latin1(bytes: &[u8]) -> String {
    bytes.iter().copied().map(char::from).collect()
}

fn binary(name: &[u8]) -> Result<Op> {
    Op::parse(std::str::from_utf8(name)?)
}

impl<'a> Reader<'a> {
    fn peek(&mut self) -> Result<u8> {
        while let Some(&byte) = self.text.get(self.at) {
            if !byte.is_ascii_whitespace() {
                return Ok(byte);
            }
            self.at += 1;
        }
        bail!("truncated syntax tree")
    }

    fn take(&mut self, byte: u8) -> Result<bool> {
        let found = self.peek()? == byte;
        self.at += usize::from(found);
        Ok(found)
    }

    fn expect(&mut self, byte: u8) -> Result<()> {
        if !self.take(byte)? {
            bail!("malformed syntax tree at byte {}", self.at);
        }
        Ok(())
    }

    /// The text of a string without escapes.
    fn word(&mut self) -> Result<&'a [u8]> {
        self.expect(b'"')?;
        let rest = &self.text[self.at..];
        let length = memchr::memchr(b'"', rest).context("unterminated string")?;
        self.at += length + 1;
        Ok(&rest[..length])
    }

    fn string(&mut self) -> Result<Vec<u8>> {
        self.expect(b'"')?;
        let mut out = Vec::new();
        loop {
            let rest = &self.text[self.at..];
            let length = memchr::memchr2(b'"', b'\\', rest).context("unterminated string")?;
            out.extend_from_slice(&rest[..length]);
            self.at += length + 1;
            if rest[length] == b'"' {
                return Ok(out);
            }
            let escape = *rest.get(length + 1).context("unterminated string")?;
            self.at += 1;
            out.push(match escape {
                b'n' => b'\n',
                b'r' => b'\r',
                b't' => b'\t',
                b'b' => 8,
                b'f' => 12,
                b'u' => {
                    let mut code = self.hex(4)?;
                    if code == 0xffff {
                        // A byte over 127, printed as a negative number.
                        code = self.hex(4)?;
                    }
                    code as u8
                }
                other => other,
            });
        }
    }

    fn hex(&mut self, count: usize) -> Result<u32> {
        let digits = self
            .text
            .get(self.at..self.at + count)
            .context("unterminated string")?;
        self.at += count;
        Ok(u32::from_str_radix(std::str::from_utf8(digits)?, 16)?)
    }

    fn atom(&mut self) -> Result<&'a str> {
        self.peek()?;
        let rest = &self.text[self.at..];
        let length = rest
            .iter()
            .position(|byte| matches!(byte, b',' | b'}' | b']' | b' ' | b'\n' | b'\r'))
            .unwrap_or(rest.len());
        self.at += length;
        Ok(std::str::from_utf8(&rest[..length])?)
    }

    fn number(&mut self) -> Result<f64> {
        Ok(match self.atom()? {
            "Infinity" => f64::INFINITY,
            "-Infinity" => f64::NEG_INFINITY,
            "NaN" => f64::NAN,
            text => text.parse()?,
        })
    }

    fn boolean(&mut self) -> Result<bool> {
        Ok(self.atom()? == "true")
    }

    fn skip(&mut self) -> Result<()> {
        match self.peek()? {
            b'"' => self.string().map(drop),
            b'{' => self.object(|reader, _| reader.skip()),
            b'[' => self.array(Self::skip),
            _ => self.atom().map(drop),
        }
    }

    fn object(&mut self, mut field: impl FnMut(&mut Self, &'a [u8]) -> Result<()>) -> Result<()> {
        self.expect(b'{')?;
        if self.take(b'}')? {
            return Ok(());
        }
        loop {
            let key = self.word()?;
            self.expect(b':')?;
            field(self, key)?;
            if !self.take(b',')? {
                return self.expect(b'}');
            }
        }
    }

    fn array(&mut self, mut item: impl FnMut(&mut Self) -> Result<()>) -> Result<()> {
        self.expect(b'[')?;
        if self.take(b']')? {
            return Ok(());
        }
        loop {
            item(self)?;
            if !self.take(b',')? {
                return self.expect(b']');
            }
        }
    }

    fn list<T>(&mut self, mut item: impl FnMut(&mut Self) -> Result<T>) -> Result<Vec<T>> {
        let mut out = Vec::new();
        self.array(|reader| {
            out.push(item(reader)?);
            Ok(())
        })?;
        Ok(out)
    }

    fn location(&mut self) -> Result<Loc> {
        let word = self.word()?;
        let mut parts = std::str::from_utf8(word)?
            .split([',', '-'])
            .map(|part| part.trim().parse());
        let mut next = || parts.next().context("malformed location");
        Ok(Loc {
            line: next()??,
            col: next()??,
            end_line: next()??,
            end_col: next()??,
        })
    }

    fn name(&mut self) -> Result<Name> {
        let text = self.string()?;
        if let Some(name) = self.names.get(&text) {
            return Ok(Rc::clone(name));
        }
        let name: Name = latin1(&text).into();
        self.names.insert(text, Rc::clone(&name));
        Ok(name)
    }

    fn local(&mut self) -> Result<&'static Local> {
        let (mut name, mut at) = (None, None);
        self.object(|reader, key| {
            match key {
                b"name" => name = Some(reader.name()?),
                b"location" => at = Some(reader.location()?),
                _ => reader.skip()?,
            }
            Ok(())
        })?;
        let (name, at) = name.zip(at).context("incomplete local")?;
        Ok(self.locals.entry(at).or_insert_with(|| {
            Box::leak(Box::new(Local {
                name,
                at,
                decl: NEXT_DECL.fetch_add(1, Ordering::Relaxed),
            }))
        }))
    }

    /// The start of a node: its type. Every node starts with it.
    fn open(&mut self) -> Result<&'a [u8]> {
        self.expect(b'{')?;
        if self.word()? != b"type" {
            bail!("syntax tree node without a type");
        }
        self.expect(b':')?;
        self.word()
    }

    /// The next key of an open node.
    fn key(&mut self) -> Result<Option<&'a [u8]>> {
        if self.take(b'}')? {
            return Ok(None);
        }
        self.expect(b',')?;
        let key = self.word()?;
        self.expect(b':')?;
        Ok(Some(key))
    }

    fn null(&mut self) -> Result<bool> {
        let null = self.peek()? == b'n';
        if null {
            self.atom()?;
        }
        Ok(null)
    }

    fn body(&mut self) -> Result<Vec<Stat>> {
        match self.stat()? {
            Some(Stat {
                kind: StatKind::Block(body),
                ..
            }) => Ok(body),
            _ => bail!("expected a block"),
        }
    }

    fn slots(&mut self) -> Result<Slots> {
        self.list(|reader| reader.expr().map(Cell::new))
    }

    fn stat(&mut self) -> Result<Option<Stat>> {
        if self.null()? {
            return Ok(None);
        }
        let tag = self.open()?;
        let mut at = Loc::default();
        let (mut exprs, mut op) = ([None; 4], None);
        let (mut locals, mut vars, mut values) = (Vec::new(), Slots::new(), Slots::new());
        let (mut body, mut other, mut list) = (Vec::new(), None, Vec::new());
        while let Some(key) = self.key()? {
            match (tag, key) {
                (_, b"location") => at = self.location()?,
                (b"AstStatBlock", b"body") => {
                    body = self.list(|reader| reader.stat()?.context("missing statement"))?;
                }
                (b"AstStatLocal" | b"AstStatForIn", b"vars") => {
                    locals = self.list(Self::local)?;
                }
                (b"AstStatFor", b"var") | (b"AstStatLocalFunction", b"name") => {
                    locals.push(self.local()?);
                }
                (b"AstStatAssign", b"vars") => vars = self.slots()?,
                (b"AstStatLocal" | b"AstStatAssign", b"values") => values = self.slots()?,
                (b"AstStatForIn", b"values") | (b"AstStatReturn", b"list") => {
                    list = self.list(Self::expr)?;
                }
                (_, b"op") => op = Some(binary(self.word()?)?),
                (_, b"condition" | b"var" | b"from" | b"expr" | b"func") => {
                    exprs[0] = Some(self.expr()?);
                }
                (b"AstStatFor", b"to") | (b"AstStatCompoundAssign", b"value") => {
                    exprs[1] = Some(self.expr()?);
                }
                (b"AstStatFor", b"step") => exprs[2] = self.optional()?,
                (b"AstStatFunction", b"name") => exprs[3] = Some(self.expr()?),
                (b"AstStatIf", b"thenbody")
                | (b"AstStatWhile" | b"AstStatRepeat" | b"AstStatFor" | b"AstStatForIn", b"body") => {
                    body = self.body()?
                }
                (_, b"elsebody") => other = self.stat()?,
                _ => self.skip()?,
            }
        }
        let first = || exprs[0].context("incomplete statement");
        let var = || locals.first().copied().context("incomplete statement");
        let kind = match tag {
            b"AstStatBlock" => StatKind::Block(body),
            b"AstStatLocal" => StatKind::Local(locals, values),
            b"AstStatAssign" => StatKind::Assign(vars, values),
            b"AstStatCompoundAssign" => StatKind::Compound(
                op.context("incomplete statement")?,
                first()?,
                exprs[1].context("incomplete statement")?,
            ),
            b"AstStatIf" => StatKind::If(
                first()?,
                body,
                other.map(|stat| &*Box::leak(Box::new(stat))),
            ),
            b"AstStatWhile" => StatKind::While(first()?, body),
            b"AstStatRepeat" => {
                let condition = first()?;
                if self.plain && matches!(condition.kind, Kind::Bool(false)) {
                    let kind = Kind::Bool(true);
                    let at = condition.at;
                    StatKind::While(Box::leak(Box::new(Expr { at, kind })), body)
                } else {
                    StatKind::Repeat(condition, body)
                }
            }
            b"AstStatFor" => StatKind::For(var()?, [exprs[0], exprs[1], exprs[2]], body),
            b"AstStatForIn" => StatKind::ForIn(locals, list, body),
            b"AstStatReturn" => StatKind::Return(list),
            b"AstStatBreak" => StatKind::Break,
            b"AstStatContinue" => StatKind::Continue,
            b"AstStatExpr" => StatKind::Expr(first()?),
            b"AstStatLocalFunction" => StatKind::LocalFunction(var()?, first()?),
            _ => {
                let nodes = [exprs[3], exprs[0]].into_iter().flatten().collect();
                StatKind::Other(latin1(tag), nodes)
            }
        };
        Ok(Some(Stat { at, kind }))
    }

    fn optional(&mut self) -> Result<Option<Node>> {
        if self.null()? {
            return Ok(None);
        }
        self.expr().map(Some)
    }

    fn expr(&mut self) -> Result<Node> {
        let tag = self.open()?;
        let mut at = Loc::default();
        let mut exprs: [Option<Node>; 3] = [None; 3];
        let (mut args, mut body, mut items, mut nodes) =
            (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        let (mut op, mut text, mut name, mut local) = (&b""[..], Vec::new(), None, None);
        let (mut flag, mut number) = (false, 0.0);
        while let Some(key) = self.key()? {
            match (tag, key) {
                (_, b"location") => at = self.location()?,
                (_, b"expr" | b"left" | b"condition" | b"func") => exprs[0] = Some(self.expr()?),
                (b"AstExprIndexExpr", b"index") | (_, b"right" | b"trueExpr") => {
                    exprs[1] = Some(self.expr()?);
                }
                (_, b"falseExpr") => exprs[2] = Some(self.expr()?),
                (_, b"op") => op = self.word()?,
                (b"AstExprConstantNumber", b"value") => number = self.number()?,
                (b"AstExprConstantBool", b"value") | (b"AstExprCall", b"self") | (_, b"vararg") => {
                    flag = self.boolean()?
                }
                (b"AstExprConstantString", b"value") | (_, b"index") => text = self.string()?,
                (_, b"global") => name = Some(self.name()?),
                (_, b"local") => local = Some(self.local()?),
                (b"AstExprFunction", b"args") => args = self.list(Self::local)?,
                (b"AstExprFunction", b"body") => body = self.body()?,
                (_, b"args" | b"expressions") => nodes = self.list(Self::expr)?,
                (_, b"items") => items = self.list(Self::item)?,
                _ => self.skip()?,
            }
        }
        let part = |index: usize| exprs[index].context("incomplete expression");
        let kind = match tag {
            b"AstExprGroup" if self.plain => return part(0),
            b"AstExprTypeAssertion" if self.plain => return part(0),
            b"AstExprConstantNil" => Kind::Nil,
            b"AstExprConstantBool" => Kind::Bool(flag),
            b"AstExprConstantNumber" => Kind::Num(number),
            b"AstExprConstantString" => Kind::Str(text.into()),
            b"AstExprVarargs" => Kind::Varargs,
            b"AstExprLocal" => Kind::Local(local.context("incomplete expression")?),
            b"AstExprGlobal" => Kind::Global(name.context("incomplete expression")?),
            b"AstExprGroup" => Kind::Group(part(0)?),
            b"AstExprIndexExpr" => Kind::Index(part(0)?, part(1)?),
            b"AstExprIndexName" => Kind::Field(part(0)?, text.into()),
            b"AstExprCall" => Kind::Call {
                func: part(0)?,
                args: nodes,
                method: flag,
            },
            b"AstExprFunction" => Kind::Function(Function {
                at,
                args,
                vararg: flag,
                body,
                own: OnceCell::new(),
                all: OnceCell::new(),
            }),
            b"AstExprTable" => Kind::Table(items),
            b"AstExprBinary" => Kind::Binary(binary(op)?, part(0)?, part(1)?),
            b"AstExprUnary" => {
                let op = match op {
                    b"Not" => UnOp::Not,
                    b"Minus" => UnOp::Minus,
                    _ => UnOp::Len,
                };
                Kind::Unary(op, part(0)?)
            }
            b"AstExprIfElse" => Kind::IfElse(part(0)?, part(1)?, part(2)?),
            b"AstExprTypeAssertion" => Kind::Assert(part(0)?),
            _ => {
                nodes.extend(exprs.iter().flatten());
                Kind::Other(latin1(tag), nodes)
            }
        };
        Ok(Box::leak(Box::new(Expr { at, kind })))
    }

    fn item(&mut self) -> Result<Item> {
        self.open()?;
        let (mut kind, mut key, mut value) = (&b""[..], None, None);
        while let Some(field) = self.key()? {
            match field {
                b"kind" => kind = self.word()?,
                b"key" => key = self.optional()?,
                b"value" => value = Some(self.expr()?),
                _ => self.skip()?,
            }
        }
        let value = value.context("incomplete table item")?;
        Ok(match (kind, key) {
            (b"item", _) => Item::List(value),
            (
                b"record",
                Some(Expr {
                    kind: Kind::Str(name),
                    ..
                }),
            ) => Item::Record(Rc::clone(name), value),
            (_, Some(key)) => Item::General(key, value),
            _ => bail!("incomplete table item"),
        })
    }
}

/// A source file, for the text of functions that are kept as they are.
#[derive(Debug)]
pub struct Source {
    bytes: Vec<u8>,
    lines: Vec<usize>,
}

impl Source {
    pub fn new(bytes: Vec<u8>) -> Self {
        let mut lines = vec![0];
        lines.extend(memchr::memchr_iter(b'\n', &bytes).map(|at| at + 1));
        Self { bytes, lines }
    }

    pub fn offset(&self, line: u32, col: u32) -> Option<usize> {
        Some(self.lines.get(line as usize)? + col as usize)
    }

    /// The text at `at`, at most `limit` bytes of it.
    pub fn text(&self, at: Loc, limit: usize) -> Option<String> {
        let start = self.offset(at.line, at.col)?;
        let end = self.offset(at.end_line, at.end_col)?;
        let bytes = self.bytes.get(start..end)?;
        if bytes.len() > limit {
            return None;
        }
        Some(match std::str::from_utf8(bytes) {
            Ok(text) => text.to_owned(),
            Err(_) => latin1(bytes),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn local(name: &str, at: &str) -> String {
        format!(r#"{{"luauType":null,"name":"{name}","type":"AstLocal","location":"{at}"}}"#)
    }

    fn tree(body: &str) -> String {
        format!(
            r#"{{"root":{{"type":"AstStatBlock","location":"0,0 - 9,0","hasEnd":true,"body":[{body}]}},"commentLocations":[]}}"#
        )
    }

    #[test]
    fn reads_statements_and_declarations() {
        let (a, b) = (local("a", "0,6 - 0,7"), local("b", "0,9 - 0,10"));
        let json = tree(&format!(
            r#"{{"type":"AstStatLocal","location":"0,0 - 0,20","vars":[{a},{b}],"values":[{{"type":"AstExprConstantNumber","location":"0,12 - 0,13","value":Infinity}},{{"type":"AstExprConstantString","location":"0,14 - 0,15","value":"h\uffffffff\u0000\"x"}}]}},{{"type":"AstStatRepeat","location":"1,0 - 1,9","condition":{{"type":"AstExprConstantBool","location":"1,1 - 1,2","value":false}},"body":{{"type":"AstStatBlock","location":"1,3 - 1,4","body":[{{"type":"AstStatReturn","location":"1,3 - 1,4","list":[{{"type":"AstExprGroup","location":"1,3 - 1,4","expr":{{"type":"AstExprLocal","location":"1,3 - 1,4","local":{b}}}}}]}}]}}}}"#
        ));
        for plain in [false, true] {
            let body = parse(json.as_bytes(), plain).unwrap();
            let StatKind::Local(vars, values) = &body[0].kind else {
                panic!()
            };
            assert!(matches!(values[0].get().kind, Kind::Num(value) if value.is_infinite()));
            assert!(matches!(&values[1].get().kind, Kind::Str(text) if **text == *b"h\xff\0\"x"));
            let (condition, inner) = match &body[1].kind {
                StatKind::Repeat(condition, inner) if !plain => (condition, inner),
                StatKind::While(condition, inner) if plain => (condition, inner),
                _ => panic!(),
            };
            assert!(matches!(condition.kind, Kind::Bool(value) if value == plain));
            let StatKind::Return(list) = &inner[0].kind else {
                panic!()
            };
            assert_eq!(list[0].local().is_some(), plain);
            assert!(std::ptr::eq(list[0].unwrap().local().unwrap(), vars[1]));
            assert_eq!(inner[0].at.to_string(), "1,3 - 1,4");
        }
    }

    #[test]
    fn cuts_source_text() {
        let source = Source::new(b"one\ntwo three\nfour".to_vec());
        let at = |line, col, end_line, end_col| Loc {
            line,
            col,
            end_line,
            end_col,
        };
        assert_eq!(source.text(at(1, 4, 1, 9), 99).unwrap(), "three");
        assert_eq!(source.text(at(0, 2, 2, 1), 99).unwrap(), "e\ntwo three\nf");
        assert_eq!(source.text(at(0, 2, 2, 1), 5), None);
        assert_eq!(source.text(at(7, 0, 7, 1), 99), None);
    }
}
