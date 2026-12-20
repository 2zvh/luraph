use crate::capture::latin1_encode;
use crate::dump::{Capture, Scalar, number};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

type Slot = usize;

enum Expr {
    Scalar(Scalar),
    Read(Slot),
    Index(Box<Expr>, Box<Expr>),
    Unary(Unary, Box<Expr>),
    Binary(Binary, Box<Expr>, Box<Expr>),
}

#[derive(Clone, Copy)]
enum Unary {
    Not,
    Minus,
    Len,
}

#[derive(Clone, Copy)]
enum Binary {
    And,
    Or,
    Equal,
    Different,
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
    Add,
    Sub,
    Mul,
    Div,
    FloorDiv,
    Mod,
    Pow,
    Concat,
}

impl Binary {
    fn parse(value: &Value) -> Option<Self> {
        Some(match value.as_str()? {
            "And" => Self::And,
            "Or" => Self::Or,
            "CompareEq" => Self::Equal,
            "CompareNe" => Self::Different,
            "CompareLt" => Self::Less,
            "CompareLe" => Self::LessEqual,
            "CompareGt" => Self::Greater,
            "CompareGe" => Self::GreaterEqual,
            "Add" => Self::Add,
            "Sub" => Self::Sub,
            "Mul" => Self::Mul,
            "Div" => Self::Div,
            "FloorDiv" => Self::FloorDiv,
            "Mod" => Self::Mod,
            "Pow" => Self::Pow,
            "Concat" => Self::Concat,
            _ => return None,
        })
    }

    fn eval(self, left: Scalar, right: Scalar) -> Option<Scalar> {
        match self {
            Self::And | Self::Or => return Some(right),
            Self::Equal | Self::Different => {
                if matches!(left, Scalar::Table(_)) || matches!(right, Scalar::Table(_)) {
                    return None;
                }
                return Some(Scalar::Bool((left == right) == matches!(self, Self::Equal)));
            }
            Self::Concat => {
                let (Scalar::Bytes(left), Scalar::Bytes(right)) = (left, right) else {
                    return None;
                };
                return Some(Scalar::Bytes([&*left, &*right].concat().into()));
            }
            _ => {}
        }
        let comparison = match (&left, &right) {
            (Scalar::Number(left), Scalar::Number(right)) => left.partial_cmp(right),
            (Scalar::Bytes(left), Scalar::Bytes(right)) => Some(left.cmp(right)),
            _ => return None,
        };
        let compared = match self {
            Self::Less => comparison.is_some_and(|order| order.is_lt()),
            Self::LessEqual => comparison.is_some_and(|order| order.is_le()),
            Self::Greater => comparison.is_some_and(|order| order.is_gt()),
            Self::GreaterEqual => comparison.is_some_and(|order| order.is_ge()),
            _ => {
                let (Scalar::Number(left), Scalar::Number(right)) = (left, right) else {
                    return None;
                };
                return number(match self {
                    Self::Add => left + right,
                    Self::Sub => left - right,
                    Self::Mul => left * right,
                    Self::Div => left / right,
                    Self::FloorDiv => (left / right).floor(),
                    Self::Mod => {
                        let remainder = left % right;
                        if remainder != 0.0 && (remainder < 0.0) != (right < 0.0) {
                            remainder + right
                        } else {
                            remainder
                        }
                    }
                    Self::Pow => left.powf(right),
                    _ => return None,
                });
            }
        };
        Some(Scalar::Bool(compared))
    }
}

enum Stmt {
    Assign(Vec<Slot>, Vec<Expr>),
    Compound(Slot, Binary, Expr),
    Block(Vec<Stmt>),
    If(Expr, Box<Stmt>, Option<Box<Stmt>>),
    Loop {
        repeat: bool,
        condition: Expr,
        body: Box<Stmt>,
    },
    Emit(&'static str, Vec<Expr>),
    Return(Vec<Expr>),
    Break,
    Continue,
}

pub struct Program {
    maker: String,
    statements: Stmt,
    size: usize,
    captures: BTreeMap<Slot, String>,
    prototype: Slot,
}

impl Program {
    pub fn compile(
        maker: String,
        closure: &Value,
        prototype: &Value,
        captured_names: &BTreeSet<&str>,
    ) -> Option<Self> {
        if !array(closure, "args")?.is_empty() {
            return None;
        }
        let mut compiler = Compiler {
            declarations: BTreeMap::new(),
            captures: BTreeMap::new(),
            captured_names,
            parent_proto: prototype["location"].as_str()?,
            locals: BTreeSet::new(),
        };
        let prototype = compiler.id(prototype["location"].as_str()?);
        compiler.declare(&closure["body"])?;
        let statements = compiler.statement(&closure["body"])?;
        Some(Self {
            maker,
            statements,
            size: compiler.declarations.len(),
            captures: compiler.captures,
            prototype,
        })
    }

    fn lift(&self, capture: Capture, key: &str) -> Option<String> {
        let prototype @ Scalar::Table(_) = capture.field(key, "self")? else {
            return None;
        };
        let mut slots = vec![Scalar::Nil; self.size];
        slots[self.prototype] = prototype;
        for (&slot, name) in &self.captures {
            slots[slot] = capture.field(key, name)?;
        }
        let mut vm = Vm {
            capture,
            slots,
            output: String::new(),
            budget: 250_000,
        };
        match vm.execute(&self.statements)? {
            Flow::Next | Flow::Return => Some(vm.output),
            Flow::Break | Flow::Continue => None,
        }
    }
}

pub fn lift(programs: &[Program], json: &str) -> Option<String> {
    if programs.is_empty() {
        return None;
    }
    let (capture, key, maker) = Capture::one_prototype(json)?;
    programs
        .iter()
        .find(|program| program.maker.as_bytes() == &*maker)?
        .lift(capture, &key)
}

fn tag(node: &Value) -> &str {
    node["type"].as_str().unwrap_or_default()
}

fn array<'a>(node: &'a Value, name: &str) -> Option<&'a [Value]> {
    Some(node.get(name)?.as_array()?.as_slice())
}

struct Compiler<'a> {
    declarations: BTreeMap<String, Slot>,
    captures: BTreeMap<Slot, String>,
    captured_names: &'a BTreeSet<&'a str>,
    parent_proto: &'a str,
    locals: BTreeSet<Slot>,
}

impl Compiler<'_> {
    fn id(&mut self, declaration: &str) -> Slot {
        if let Some(&id) = self.declarations.get(declaration) {
            return id;
        }
        let id = self.declarations.len();
        self.declarations.insert(declaration.to_owned(), id);
        id
    }

    fn declare(&mut self, node: &Value) -> Option<()> {
        match node {
            Value::Object(object) => {
                if tag(node) == "AstStatLocal" {
                    for local in array(node, "vars")? {
                        let id = self.id(local["location"].as_str()?);
                        self.locals.insert(id);
                    }
                }
                for child in object.values() {
                    self.declare(child)?;
                }
            }
            Value::Array(values) => {
                for child in values {
                    self.declare(child)?;
                }
            }
            _ => {}
        }
        Some(())
    }

    fn slot(&mut self, node: &Value, write: bool) -> Option<Slot> {
        let position = node["location"].as_str()?;
        let slot = self.id(position);
        if self.locals.contains(&slot) || !write && position == self.parent_proto {
            return Some(slot);
        }
        if write {
            return None;
        }
        if self.captures.contains_key(&slot) {
            return Some(slot);
        }
        let name = node["name"].as_str()?;
        if !self.captured_names.contains(name) || self.captures.values().any(|prior| prior == name)
        {
            return None;
        }
        self.captures.insert(slot, name.to_owned());
        Some(slot)
    }

    fn expressions(&mut self, nodes: &[Value]) -> Option<Vec<Expr>> {
        nodes.iter().map(|node| self.expression(node)).collect()
    }

    fn expression(&mut self, node: &Value) -> Option<Expr> {
        Some(match tag(node) {
            "AstExprLocal" => Expr::Read(self.slot(&node["local"], false)?),
            "AstExprGroup" | "AstExprTypeAssertion" => return self.expression(&node["expr"]),
            "AstExprConstantNil" => Expr::Scalar(Scalar::Nil),
            "AstExprConstantBool" => Expr::Scalar(Scalar::Bool(node["value"].as_bool()?)),
            "AstExprConstantNumber" => Expr::Scalar(number(node["value"].as_f64()?)?),
            "AstExprConstantString" => {
                Expr::Scalar(Scalar::Bytes(latin1_encode(node["value"].as_str()?).into()))
            }
            "AstExprIndexExpr" => Expr::Index(
                Box::new(self.expression(&node["expr"])?),
                Box::new(self.expression(&node["index"])?),
            ),
            "AstExprIndexName" => Expr::Index(
                Box::new(self.expression(&node["expr"])?),
                Box::new(Expr::Scalar(Scalar::Bytes(
                    latin1_encode(node["index"].as_str()?).into(),
                ))),
            ),
            "AstExprUnary" => Expr::Unary(
                match node["op"].as_str()? {
                    "Not" => Unary::Not,
                    "Minus" => Unary::Minus,
                    "Len" => Unary::Len,
                    _ => return None,
                },
                Box::new(self.expression(&node["expr"])?),
            ),
            "AstExprBinary" => Expr::Binary(
                Binary::parse(&node["op"])?,
                Box::new(self.expression(&node["left"])?),
                Box::new(self.expression(&node["right"])?),
            ),
            _ => return None,
        })
    }

    fn statement(&mut self, node: &Value) -> Option<Stmt> {
        let kind = tag(node);
        Some(match kind {
            "AstStatBlock" => Stmt::Block(
                array(node, "body")?
                    .iter()
                    .map(|child| self.statement(child))
                    .collect::<Option<_>>()?,
            ),
            "AstStatLocal" | "AstStatAssign" => {
                let slots = array(node, "vars")?
                    .iter()
                    .map(|var| {
                        if kind == "AstStatLocal" {
                            self.slot(var, true)
                        } else if tag(var) == "AstExprLocal" {
                            self.slot(&var["local"], true)
                        } else {
                            None
                        }
                    })
                    .collect::<Option<_>>()?;
                Stmt::Assign(slots, self.expressions(array(node, "values")?)?)
            }
            "AstStatCompoundAssign" if tag(&node["var"]) == "AstExprLocal" => Stmt::Compound(
                self.slot(&node["var"]["local"], true)?,
                Binary::parse(&node["op"])?,
                self.expression(&node["value"])?,
            ),
            "AstStatIf" => Stmt::If(
                self.expression(&node["condition"])?,
                Box::new(self.statement(&node["thenbody"])?),
                if node["elsebody"].is_null() {
                    None
                } else {
                    Some(Box::new(self.statement(&node["elsebody"])?))
                },
            ),
            "AstStatWhile" | "AstStatRepeat" => Stmt::Loop {
                repeat: kind == "AstStatRepeat",
                condition: self.expression(&node["condition"])?,
                body: Box::new(self.statement(&node["body"])?),
            },
            "AstStatExpr" => {
                let call = &node["expr"];
                let target = &call["func"];
                if tag(call) != "AstExprCall"
                    || tag(target) != "AstExprGlobal"
                    || call["self"].as_bool()?
                {
                    return None;
                }
                let target = match target["global"].as_str()? {
                    "print" => "print",
                    "warn" => "warn",
                    _ => return None,
                };
                Stmt::Emit(target, self.expressions(array(call, "args")?)?)
            }
            "AstStatReturn" => Stmt::Return(self.expressions(array(node, "list")?)?),
            "AstStatBreak" => Stmt::Break,
            "AstStatContinue" => Stmt::Continue,
            _ => return None,
        })
    }
}

struct Vm {
    capture: Capture,
    slots: Vec<Scalar>,
    budget: usize,
    output: String,
}

#[derive(PartialEq, Eq)]
enum Flow {
    Next,
    Return,
    Break,
    Continue,
}

impl Vm {
    fn eval(&self, expr: &Expr) -> Option<Scalar> {
        Some(match expr {
            Expr::Scalar(value) => value.clone(),
            Expr::Read(slot) => self.slots[*slot].clone(),
            Expr::Index(base, key) => {
                let Scalar::Table(id) = self.eval(base)? else {
                    return None;
                };
                self.capture.at(id, &self.eval(key)?)?
            }
            Expr::Unary(op, operand) => match (op, self.eval(operand)?) {
                (Unary::Not, v) => Scalar::Bool(!v.truth()),
                (Unary::Minus, Scalar::Number(v)) => Scalar::Number(-v),
                (Unary::Len, Scalar::Bytes(v)) => Scalar::Number(v.len() as f64),
                _ => return None,
            },
            Expr::Binary(op, left, right) => {
                let left = self.eval(left)?;
                if matches!(op, Binary::And) && !left.truth()
                    || matches!(op, Binary::Or) && left.truth()
                {
                    left
                } else {
                    op.eval(left, self.eval(right)?)?
                }
            }
        })
    }

    fn values(&self, expressions: &[Expr]) -> Option<Vec<Scalar>> {
        expressions.iter().map(|expr| self.eval(expr)).collect()
    }

    fn execute(&mut self, stmt: &Stmt) -> Option<Flow> {
        self.budget = self.budget.checked_sub(1)?;
        match stmt {
            Stmt::Assign(slots, values) => {
                let mut values = self.values(values)?.into_iter();
                for slot in slots {
                    self.slots[*slot] = values.next().unwrap_or(Scalar::Nil);
                }
            }
            Stmt::Compound(slot, op, value) => {
                self.slots[*slot] = op.eval(self.slots[*slot].clone(), self.eval(value)?)?;
            }
            Stmt::Block(body) => {
                for stmt in body {
                    let flow = self.execute(stmt)?;
                    if flow != Flow::Next {
                        return Some(flow);
                    }
                }
            }
            Stmt::If(condition, then, otherwise) => {
                if self.eval(condition)?.truth() {
                    return self.execute(then);
                }
                if let Some(otherwise) = otherwise {
                    return self.execute(otherwise);
                }
            }
            Stmt::Loop {
                repeat,
                condition,
                body,
            } => {
                while *repeat || self.eval(condition)?.truth() {
                    match self.execute(body)? {
                        Flow::Return => return Some(Flow::Return),
                        Flow::Break => break,
                        _ => {}
                    }
                    if *repeat && self.eval(condition)?.truth() {
                        break;
                    }
                }
            }
            Stmt::Emit(target, arguments) => {
                let values = self.values(arguments)?;
                write!(self.output, "{target}(").ok()?;
                render(&values, &mut self.output)?;
                self.output.push_str(")\n");
            }
            Stmt::Return(values) => {
                if !values.is_empty() {
                    let values = self.values(values)?;
                    self.output.push_str("return ");
                    render(&values, &mut self.output)?;
                    self.output.push('\n');
                }
                return Some(Flow::Return);
            }
            Stmt::Break => return Some(Flow::Break),
            Stmt::Continue => return Some(Flow::Continue),
        }
        Some(Flow::Next)
    }
}

fn render(values: &[Scalar], out: &mut String) -> Option<()> {
    for (i, value) in values.iter().enumerate() {
        if i != 0 {
            out.push_str(", ");
        }
        match value {
            Scalar::Nil => out.push_str("nil"),
            Scalar::Bool(value) => write!(out, "{value}").ok()?,
            Scalar::Number(value) if value.is_nan() => out.push_str("(0/0)"),
            Scalar::Number(value) if value.is_infinite() => {
                out.push_str(if value.is_sign_negative() {
                    "(-1/0)"
                } else {
                    "(1/0)"
                });
            }
            Scalar::Number(value) => write!(out, "{value}").ok()?,
            Scalar::Bytes(data) => {
                out.push('"');
                for &byte in &**data {
                    match byte {
                        b'"' | b'\\' => {
                            out.push('\\');
                            out.push(char::from(byte));
                        }
                        b' '..=b'~' => out.push(char::from(byte)),
                        _ => write!(out, "\\{byte:03}").ok()?,
                    }
                }
                out.push('"');
            }
            Scalar::Table(_) => return None,
        }
    }
    Some(())
}
