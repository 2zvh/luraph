//! Whole-program passes over lifted Luau text: names, `local function`, blank
//! lines and the 200-local limit. They work on luau-ast locations, whose
//! columns are byte offsets in each line.

use crate::capture::latin1;
use crate::keyargs;
use crate::names;
use crate::process::{self, Limits};
use anyhow::{Context, Result, bail};
use serde::Deserialize;
use serde_json::Value as Node;
use std::cmp::Reverse;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::env;
use std::io::Write;
use std::path::Path;
use std::process::Command;
use std::rc::Rc;
use std::time::Duration;

pub type Site = (usize, usize);

/// Stands for a line break inside a long string while the code is kept as a
/// list of lines.
pub const LONG_NEWLINE: &str = "\u{e000}";
const LOCAL_LIMIT: usize = 190;
const STACK: usize = 256 * 1024 * 1024;

pub fn tag(node: &Node) -> &str {
    node["type"].as_str().unwrap_or_default()
}

pub fn list<'a>(node: &'a Node, field: &str) -> &'a [Node] {
    node[field].as_array().map_or(&[], Vec::as_slice)
}

pub fn text<'a>(node: &'a Node, field: &str) -> &'a str {
    node[field].as_str().unwrap_or_default()
}

pub fn location(node: &Node) -> &str {
    text(node, "location")
}

pub fn span(location: &str) -> (Site, Site) {
    fn point(part: &str) -> Option<Site> {
        let (line, column) = part.split_once(',')?;
        Some((line.parse().ok()?, column.parse().ok()?))
    }
    location
        .split_once(" - ")
        .and_then(|(a, b)| Some((point(a)?, point(b)?)))
        .unwrap_or_default()
}

/// Calls `visit` on every object below `node`, parents first.
pub fn walk<'a>(node: &'a Node, visit: &mut impl FnMut(&'a Node)) {
    match node {
        Node::Object(fields) => {
            visit(node);
            fields.values().for_each(|value| walk(value, visit));
        }
        Node::Array(values) => values.iter().for_each(|value| walk(value, visit)),
        _ => {}
    }
}

pub fn any(node: &Node, test: &mut impl FnMut(&Node) -> bool) -> bool {
    match node {
        Node::Object(fields) => test(node) || fields.values().any(|value| any(value, test)),
        Node::Array(values) => values.iter().any(|value| any(value, test)),
        _ => false,
    }
}

/// Runs luau-ast, remembering the last text: consecutive passes often leave it unchanged.
struct Parser<'a> {
    exe: &'a Path,
    last: Option<(String, Rc<Node>)>,
}

/// What luau-ast prints for a source file.
pub fn syntax_tree(exe: &Path, path: &Path) -> Result<Vec<u8>> {
    let run = process::collect(
        Command::new(exe).arg(path),
        Limits {
            hard: Duration::from_secs(120),
            idle: None,
            idle_on_stderr: false,
            forward_stderr: false,
            cancel: None,
            output_bytes: None,
        },
    )?;
    if let Some(reason) = run.interrupted {
        bail!("luau-ast: {reason}");
    }
    if !run.status.success() {
        let message = latin1(&run.stderr);
        let message: String = message.trim().chars().take(500).collect();
        bail!("not valid Luau: {message}");
    }
    Ok(run.stdout)
}

impl<'a> Parser<'a> {
    fn new(exe: &'a Path) -> Self {
        Self { exe, last: None }
    }

    fn parse(&mut self, source: &str) -> Result<Rc<Node>> {
        if let Some((known, root)) = &self.last
            && known == source
        {
            return Ok(Rc::clone(root));
        }
        self.last = None;
        let mut file = tempfile::Builder::new().suffix(".luau").tempfile()?;
        file.write_all(source.as_bytes())?;
        // Close the handle first: Windows may refuse to share it.
        let path = file.into_temp_path();
        let json = latin1(&syntax_tree(self.exe, &path)?);
        let mut input = serde_json::Deserializer::from_str(&json);
        input.disable_recursion_limit();
        let mut tree = Node::deserialize(&mut input).context("malformed Luau AST")?;
        let root = Rc::new(tree["root"].take());
        self.last = Some((source.to_owned(), Rc::clone(&root)));
        Ok(root)
    }
}

fn set(name: &str) -> bool {
    env::var_os(name).is_some_and(|value| !value.is_empty())
}

/// Flattened scripts nest deeply: works on a large stack.
pub fn deep<T: Send>(work: impl FnOnce() -> T + Send) -> Result<T> {
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(STACK)
            .spawn_scoped(scope, work)?
            .join()
            .map_err(|_| anyhow::anyhow!("internal error"))
    })
}

/// First names for a lifted program. A failed pass keeps its input.
pub fn polish(exe: &Path, source: &str) -> Result<String> {
    deep(|| {
        let mut parser = Parser::new(exe);
        let mut source = source.replace(LONG_NEWLINE, "\n");
        if let Ok(root) = parser.parse(&source)
            && let Some(new) = keyargs::drop(&source, &root)
        {
            source = new;
        }
        if !set("DEVIRT_NO_NAMES") {
            match parser.parse(&source) {
                Ok(root) => source = names::rename(&source, &root, false),
                Err(error) => progress!("[!] naming pass failed: {error:#}"),
            }
        }
        match parser.parse(&source) {
            Ok(root) => local_functions(&source, &root),
            Err(error) => {
                progress!("[!] local function pass failed: {error:#}");
                source
            }
        }
    })
}

/// Final layout, refined names and local spilling.
pub fn finish(exe: &Path, source: &str) -> Result<String> {
    deep(|| {
        let mut parser = Parser::new(exe);
        let mut source = match parser.parse(source) {
            Ok(root) => space(source, &root),
            Err(_) => source.to_owned(),
        };
        let limit = env::var("DEOB_REFINE_MAX")
            .ok()
            .and_then(|value| value.parse().ok())
            .unwrap_or(600_000);
        if !set("DEVIRT_NO_NAMES") && source.chars().count() <= limit {
            match refine(&mut parser, &source) {
                Ok(new) => source = new,
                Err(error) => progress!("[!] second naming pass failed: {error:#}"),
            }
        }
        if !set("DEVIRT_NO_SPILL") {
            match spill(&mut parser, &source) {
                Ok(Some((new, moved))) => {
                    progress!("[*] moved {moved} locals of over-limit functions into tables");
                    source = new;
                }
                Ok(None) => {}
                Err(error) => progress!("[!] local spill pass failed: {error:#}"),
            }
        }
        source
    })
}

fn refine(parser: &mut Parser<'_>, source: &str) -> Result<String> {
    let mut current = source.to_owned();
    for _ in 0..3 {
        let root = parser.parse(&current)?;
        let next = names::rename(&current, &root, true);
        if next == current {
            break;
        }
        current = next;
    }
    // Renamed text that does not parse: keep the first names.
    if parser.parse(&current).is_err() {
        return Ok(source.to_owned());
    }
    Ok(current)
}

/// `local f = function(` -> `local function f(`, unless the body refers to this f.
fn local_functions(source: &str, root: &Node) -> String {
    let mut hits = Vec::new();
    walk(root, &mut |node| {
        if tag(node) != "AstStatLocal" {
            return;
        }
        let ([variable], [function]) = (list(node, "vars"), list(node, "values")) else {
            return;
        };
        let declared = location(variable);
        if tag(function) == "AstExprFunction"
            && !any(function, &mut |node| {
                tag(node) == "AstExprLocal" && location(&node["local"]) == declared
            })
        {
            hits.push((span(location(node)).0, text(variable, "name")));
        }
    });
    let mut lines: Vec<String> = source.split('\n').map(str::to_owned).collect();
    let mut skipped = 0;
    for ((line, column), name) in &hits {
        let head = format!("local {name} = function(");
        match lines.get_mut(*line) {
            Some(line)
                if line
                    .get(*column..)
                    .is_some_and(|rest| rest.starts_with(&head)) =>
            {
                line.replace_range(
                    *column..column + head.len(),
                    &format!("local function {name}("),
                );
            }
            _ => skipped += 1,
        }
    }
    if skipped != 0 {
        progress!(
            "[!] local function pass: {skipped} of {} candidate(s) skipped (source offset drift)",
            hits.len()
        );
    }
    lines.join("\n")
}

#[derive(Clone, Copy, PartialEq)]
enum Size {
    Small,
    Guard,
    Big,
}

fn statement_size(statement: &Node, top: bool) -> Size {
    let ((first, _), (last, _)) = span(location(statement));
    if first == last {
        return Size::Small;
    }
    let body = list(&statement["thenbody"], "body");
    let guard = !top
        && tag(statement) == "AstStatIf"
        && statement["elsebody"].is_null()
        && body.len() <= 2
        && body.last().is_some_and(|last| {
            matches!(
                tag(last),
                "AstStatReturn" | "AstStatBreak" | "AstStatContinue"
            )
        })
        && last - first <= 4;
    if guard { Size::Guard } else { Size::Big }
}

/// Separates multi-line statements with blank lines.
fn space(source: &str, root: &Node) -> String {
    let mut after = HashSet::new();
    walk(root, &mut |node| {
        if tag(node) != "AstStatBlock" {
            return;
        }
        let top = std::ptr::eq(node, root);
        for pair in list(node, "body").windows(2) {
            let (a, b) = (statement_size(&pair[0], top), statement_size(&pair[1], top));
            if a == Size::Big || b == Size::Big || (a == Size::Guard && b == Size::Guard) {
                let end = span(location(&pair[0])).1.0;
                if end < span(location(&pair[1])).0.0 {
                    after.insert(end);
                }
            }
        }
    });
    let lines: Vec<_> = source.split('\n').collect();
    let mut output = Vec::with_capacity(lines.len() + after.len());
    for (index, line) in lines.iter().enumerate() {
        output.push(*line);
        if after.contains(&index)
            && lines
                .get(index + 1)
                .is_some_and(|next| !next.trim().is_empty())
        {
            output.push("");
        }
    }
    output.join("\n")
}

/// Blocks a statement opens with the locals each starts with, nested functions excluded.
fn child_blocks<'a>(statement: &'a Node, output: &mut Vec<(&'a Node, usize)>) {
    match tag(statement) {
        "AstStatBlock" => output.push((statement, 0)),
        "AstStatWhile" | "AstStatRepeat" => output.push((&statement["body"], 0)),
        "AstStatFor" => output.push((&statement["body"], 1)),
        "AstStatForIn" => output.push((&statement["body"], list(statement, "vars").len())),
        "AstStatIf" => {
            output.push((&statement["thenbody"], 0));
            let other = &statement["elsebody"];
            if tag(other) == "AstStatIf" {
                child_blocks(other, output);
            } else if other.is_object() {
                output.push((other, 0));
            }
        }
        _ => {}
    }
}

fn function_statements<'a>(block: &'a Node, output: &mut Vec<&'a Node>) {
    for statement in list(block, "body") {
        output.push(statement);
        let mut blocks = Vec::new();
        child_blocks(statement, &mut blocks);
        for (block, _) in blocks {
            function_statements(block, output);
        }
    }
}

/// Counts active locals; stops as soon as `target` of them are active.
struct Peak<'a, 'b> {
    spilled: &'b HashSet<*const Node>,
    target: usize,
    best: usize,
    stack: Vec<&'a Node>,
}

impl<'a, 'b> Peak<'a, 'b> {
    fn run(body: &'a Node, base: usize, spilled: &'b HashSet<*const Node>, target: usize) -> Self {
        let mut state = Self {
            spilled,
            target,
            best: base,
            stack: Vec::new(),
        };
        state.block(body, base);
        state
    }

    fn block(&mut self, block: &'a Node, mut active: usize) -> bool {
        let depth = self.stack.len();
        for statement in list(block, "body") {
            let mut blocks = Vec::new();
            child_blocks(statement, &mut blocks);
            for (child, extra) in blocks {
                if self.block(child, active + extra) {
                    return true;
                }
            }
            let declared = match tag(statement) {
                _ if self.spilled.contains(&std::ptr::from_ref(statement)) => 0,
                "AstStatLocal" => list(statement, "vars").len(),
                "AstStatLocalFunction" => 1,
                _ => 0,
            };
            if declared != 0 {
                active += declared;
                self.stack.push(statement);
                self.best = self.best.max(active);
                if active >= self.target {
                    return true;
                }
            }
        }
        self.stack.truncate(depth);
        false
    }
}

fn captured<'a>(node: &'a Node, output: &mut HashSet<&'a str>) {
    match node {
        Node::Object(_) if tag(node) == "AstExprFunction" => walk(&node["body"], &mut |node| {
            if tag(node) == "AstExprLocal" {
                output.insert(location(&node["local"]));
            }
        }),
        Node::Object(fields) => fields.values().for_each(|value| captured(value, output)),
        Node::Array(values) => values.iter().for_each(|value| captured(value, output)),
        _ => {}
    }
}

fn fresh(taken: &HashSet<&str>, base: &str) -> String {
    let mut name = base.to_owned();
    let mut number = 1;
    while taken.contains(name.as_str()) {
        number += 1;
        name = format!("{base}{number}");
    }
    name
}

struct Plan<'a> {
    body: &'a Node,
    table: String,
    fields: HashMap<&'a str, String>,
    chosen: Vec<&'a Node>,
}

/// Whole `local` statements that can move: not captured by a nested function
/// (a field would merge the bindings closures see) and not const.
fn movable(body: &Node) -> HashSet<*const Node> {
    let mut closed_over = HashSet::new();
    captured(body, &mut closed_over);
    let mut statements = Vec::new();
    function_statements(body, &mut statements);
    statements
        .into_iter()
        .filter(|statement| {
            let variables = list(statement, "vars");
            tag(statement) == "AstStatLocal"
                && variables
                    .last()
                    .is_some_and(|last| span(location(statement)).0.0 == span(location(last)).0.0)
                && !variables.iter().any(|variable| {
                    variable["isConst"].as_bool() == Some(true)
                        || !variable["luauType"].is_null()
                        || closed_over.contains(location(variable))
                })
        })
        .map(std::ptr::from_ref)
        .collect()
}

fn plan<'a>(root: &'a Node, source: &str) -> Vec<Plan<'a>> {
    let mut functions = vec![(root, 0)];
    walk(root, &mut |node| {
        if tag(node) == "AstExprFunction" {
            let implicit = usize::from(node["self"].is_object());
            functions.push((&node["body"], list(node, "args").len() + implicit));
        }
    });
    let mut plans: Vec<Plan<'_>> = Vec::new();
    let mut words: Option<HashSet<&str>> = None;
    for (body, parameters) in functions {
        let mut spilled = HashSet::new();
        let mut high = Peak::run(body, parameters, &spilled, usize::MAX).best;
        if high <= LOCAL_LIMIT {
            continue;
        }
        let movable = movable(body);
        let mut chosen = Vec::new();
        while high > LOCAL_LIMIT {
            let mut pick: Option<&Node> = None;
            for statement in Peak::run(body, parameters, &spilled, high).stack {
                let size = list(statement, "vars").len();
                if movable.contains(&std::ptr::from_ref(statement))
                    && !spilled.contains(&std::ptr::from_ref(statement))
                    && pick.is_none_or(|best| size > list(best, "vars").len())
                {
                    pick = Some(statement);
                }
            }
            let Some(statement) = pick else { break };
            spilled.insert(std::ptr::from_ref(statement));
            chosen.push(statement);
            high = Peak::run(body, parameters, &spilled, usize::MAX).best;
        }
        // Nothing movable, or not enough to compile: leave it alone.
        if chosen.is_empty() || high > LOCAL_LIMIT + 10 {
            continue;
        }
        let words = words.get_or_insert_with(|| {
            source
                .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                .map(|word| word.trim_start_matches(|c: char| c.is_ascii_digit()))
                .collect()
        });
        let mut table = fresh(words, "spill");
        if !plans.is_empty() {
            table = fresh(words, &format!("{table}_{}", plans.len() + 1));
        }
        let mut fields = HashMap::new();
        let mut used = HashSet::new();
        for variable in chosen.iter().flat_map(|statement| list(statement, "vars")) {
            let name = text(variable, "name");
            let mut field = name.to_owned();
            let mut number = 1;
            while !used.insert(field.clone()) {
                number += 1;
                field = format!("{name}_{number}");
            }
            fields.insert(location(variable), field);
        }
        plans.push(Plan {
            body,
            table,
            fields,
            chosen,
        });
    }
    plans
}

enum Expect<'a> {
    Nothing,
    Local,
    Name(&'a str),
}

type Edit<'a> = (usize, usize, Expect<'a>, String);

/// Moves locals of functions over Luau's limit into one table per function.
fn spill(parser: &mut Parser<'_>, source: &str) -> Result<Option<(String, usize)>> {
    let root = parser.parse(source)?;
    let plans = plan(&root, source);
    if plans.is_empty() {
        return Ok(None);
    }
    let mut edits: BTreeMap<usize, Vec<Edit<'_>>> = BTreeMap::new();
    let mut moved = 0;
    for Plan {
        body,
        table,
        fields,
        chosen,
    } in &plans
    {
        let (line, column) = span(location(body)).0;
        edits.entry(line).or_default().push((
            column,
            column,
            Expect::Nothing,
            format!(" local {table} = {{}};"),
        ));
        for statement in chosen {
            let variables = list(statement, "vars");
            let mut new = variables
                .iter()
                .map(|variable| format!("{table}.{}", fields[location(variable)]))
                .collect::<Vec<_>>()
                .join(", ");
            if list(statement, "values").is_empty() {
                // Keeps a re-run of the statement in a loop resetting the value.
                new.push_str(" = ");
                new.push_str(&vec!["nil"; variables.len()].join(", "));
            }
            let (line, start) = span(location(statement)).0;
            let end = variables
                .last()
                .map_or(start, |last| span(location(last)).1.1);
            edits
                .entry(line)
                .or_default()
                .push((start, end, Expect::Local, new));
            moved += variables.len();
        }
        walk(body, &mut |node| {
            if tag(node) == "AstExprLocal"
                && let Some(field) = fields.get(location(&node["local"]))
            {
                let ((line, start), (_, end)) = span(location(node));
                edits.entry(line).or_default().push((
                    start,
                    end,
                    Expect::Name(text(&node["local"], "name")),
                    format!("{table}.{field}"),
                ));
            }
        });
    }
    let mut lines: Vec<String> = source.split('\n').map(str::to_owned).collect();
    for (index, mut edits) in edits {
        edits.sort_by_key(|edit| Reverse((edit.0, edit.1)));
        let line = lines.get_mut(index).context("spill: line out of range")?;
        for (start, end, expect, new) in edits {
            let matches = line.get(start..end).is_some_and(|old| match expect {
                Expect::Nothing => true,
                Expect::Local => old.starts_with("local"),
                Expect::Name(name) => old == name,
            });
            if !matches {
                bail!("spill: source offsets drifted at line {}", index + 1);
            }
            line.replace_range(start..end, &new);
        }
    }
    let output = lines.join("\n");
    parser.parse(&output)?;
    Ok(Some((output, moved)))
}
