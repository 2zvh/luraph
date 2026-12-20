//! Takes the keys out of calls: `fn(420825141, "Players")` is `fn("Players")`
//! in the script. Luraph's functions get numbers to decrypt with, and have no
//! use for them once that is done.

use crate::lower::is_random;
use crate::textpass::{Site, list, location, span, tag};
use serde_json::Value as Node;
use std::collections::{HashMap, HashSet};

/// A function, and what happens to the variable that holds it.
#[derive(Default)]
struct Function<'a> {
    node: Option<&'a Node>,
    calls: Vec<&'a Node>,
    /// Something else than the calls may call it, or it is not the only value.
    escapes: bool,
}

#[derive(Default)]
struct Survey<'a> {
    /// By the place that declares the variable.
    functions: HashMap<&'a str, Function<'a>>,
    /// Functions that are called where they are written.
    direct: Vec<Function<'a>>,
    /// The declarations of all variables that something mentions.
    used: HashSet<&'a str>,
}

fn variable(node: &Node) -> Option<&str> {
    (tag(node) == "AstExprLocal").then(|| location(&node["local"]))
}

impl<'a> Survey<'a> {
    fn assign(&mut self, variable: &'a str, value: Option<&'a Node>) {
        let function = self.functions.entry(variable).or_default();
        let value = value.filter(|value| tag(value) == "AstExprFunction");
        function.escapes |= value.is_none() || function.node.is_some();
        function.node = value;
    }

    fn visit(&mut self, node: &'a Node) {
        match tag(node) {
            "AstStatLocalFunction" => {
                self.assign(location(&node["name"]), Some(&node["func"]));
                self.visit(&node["func"]);
            }
            "AstStatLocal" => {
                let (variables, values) = (list(node, "vars"), list(node, "values"));
                if !values.is_empty() {
                    for (at, variable) in variables.iter().enumerate() {
                        self.assign(location(variable), values.get(at));
                    }
                }
                values.iter().for_each(|value| self.visit(value));
            }
            "AstStatAssign" => {
                let (targets, values) = (list(node, "vars"), list(node, "values"));
                for (at, target) in targets.iter().enumerate() {
                    match variable(target) {
                        Some(variable) => {
                            self.used.insert(variable);
                            self.assign(variable, values.get(at));
                        }
                        None => self.visit(target),
                    }
                }
                values.iter().for_each(|value| self.visit(value));
            }
            "AstExprCall" => {
                let function = &node["func"];
                let inner = &function["expr"];
                if let Some(variable) = variable(function) {
                    self.used.insert(variable);
                    self.functions.entry(variable).or_default().calls.push(node);
                } else if tag(function) == "AstExprGroup" && tag(inner) == "AstExprFunction" {
                    self.direct.push(Function {
                        node: Some(inner),
                        calls: vec![node],
                        escapes: false,
                    });
                    self.visit(inner);
                } else {
                    self.visit(function);
                }
                list(node, "args").iter().for_each(|arg| self.visit(arg));
            }
            "AstExprLocal" => {
                let variable = location(&node["local"]);
                self.used.insert(variable);
                self.functions.entry(variable).or_default().escapes = true;
            }
            _ => match node {
                Node::Object(fields) => fields.values().for_each(|value| self.visit(value)),
                Node::Array(values) => values.iter().for_each(|value| self.visit(value)),
                _ => {}
            },
        }
    }
}

fn is_key(arg: &Node) -> bool {
    tag(arg) == "AstExprConstantNumber" && arg["value"].as_f64().is_some_and(is_random)
}

/// Whether an argument at the end of a list may give any number of values.
fn expands(arg: &Node) -> bool {
    matches!(tag(arg), "AstExprCall" | "AstExprVarargs")
}

/// The parameters that only keys are passed for, and that the body ignores.
fn keys(function: &Function<'_>, used: &HashSet<&str>) -> Vec<bool> {
    let params = list(function.node.unwrap_or(&Node::Null), "args");
    let is_key = |(at, param): (usize, &Node)| {
        let mut given = 0;
        let only_keys = function.calls.iter().all(|call| {
            let args = list(call, "args");
            match args.get(at) {
                Some(arg) => {
                    given += usize::from(is_key(arg));
                    is_key(arg) || tag(arg) == "AstExprConstantNil"
                }
                None => !args.last().is_some_and(expands),
            }
        });
        !used.contains(location(param)) && only_keys && given > 0
    };
    params.iter().enumerate().map(is_key).collect()
}

/// The text to cut so that a list loses some of its items, with their commas.
fn cuts(items: &[(Site, Site)], drop: &dyn Fn(usize) -> bool, found: &mut Vec<(Site, Site)>) {
    let Some(last) = (0..items.len()).rev().find(|&at| !drop(at)) else {
        if let ([first, ..], [.., last]) = (items, items) {
            found.push((first.0, last.1));
        }
        return;
    };
    let inner = (0..last).filter(|&at| drop(at));
    found.extend(inner.map(|at| (items[at].0, items[at + 1].0)));
    if last + 1 < items.len() {
        found.push((items[last].1, items[items.len() - 1].1));
    }
}

/// The source without the keys. None if there are none.
pub fn drop(source: &str, root: &Node) -> Option<String> {
    let mut survey = Survey::default();
    survey.visit(root);
    let Survey {
        functions,
        direct,
        used,
    } = survey;
    let mut found = Vec::new();
    for function in functions.values().chain(&direct) {
        let Some(node) = function.node.filter(|_| !function.escapes) else {
            continue;
        };
        let keys = keys(function, &used);
        let spans =
            |items: &[Node]| -> Vec<_> { items.iter().map(|item| span(location(item))).collect() };
        let mut params = spans(list(node, "args"));
        let rest = node["vararg"].as_bool() == Some(true);
        if rest {
            params.push(span(node["varargLocation"].as_str().unwrap_or_default()));
        }
        let is_dropped = |at: usize| keys.get(at) == Some(&true);
        cuts(&params, &is_dropped, &mut found);
        for call in &function.calls {
            let args = list(call, "args");
            // What nothing takes, from the end.
            let extra = args
                .iter()
                .rev()
                .take_while(|arg| !rest && is_key(arg))
                .count();
            let extra = (args.len() - extra).max(keys.len());
            cuts(
                &spans(args),
                &|at| is_dropped(at) || at >= extra,
                &mut found,
            );
        }
    }
    if found.is_empty() {
        return None;
    }
    let mut starts = vec![0];
    starts.extend(source.match_indices('\n').map(|(at, _)| at + 1));
    let offset = |(line, column): Site| starts.get(line).map(|start| start + column);
    let mut ranges = Vec::new();
    for (start, end) in found {
        ranges.push((offset(start)?, offset(end)?));
    }
    ranges.sort_unstable();
    let mut output = String::with_capacity(source.len());
    let mut done = 0;
    for (start, end) in ranges {
        output.push_str(source.get(done..start)?);
        done = end;
    }
    output.push_str(source.get(done..)?);
    Some(output)
}
