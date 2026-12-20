use crate::capture::{chunk_key, latin1};
use crate::detect::Plugin;
use crate::process::{self, Limits};
use crate::walk;
use anyhow::{Context, Result, bail};
use regex::bytes::{Captures, Regex};
use serde::Deserialize;
use serde_json::Value as Node;
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::Path;
use std::process::Command;
use std::sync::LazyLock;
use std::time::Duration;

type Site = (usize, usize);
type Edit = (Site, String);
type Decls<'a> = HashMap<&'a str, &'a str>;

fn tag(node: &Node) -> &str {
    node["type"].as_str().unwrap_or_default()
}

fn array<'a>(node: &'a Node, field: &str) -> &'a [Node] {
    node[field].as_array().map_or(&[], Vec::as_slice)
}

fn body(node: &Node) -> &[Node] {
    array(&node["body"], "body")
}

fn start(node: &Node) -> Option<Site> {
    point(node["location"].as_str()?.split(" - ").next()?)
}

fn end(node: &Node) -> Option<Site> {
    point(node["location"].as_str()?.split_once(" - ")?.1)
}

fn point(part: &str) -> Option<Site> {
    let (line, col) = part.split_once(',')?;
    Some((line.parse().ok()?, col.parse().ok()?))
}

fn open_varargs(node: &Node) -> bool {
    node["vararg"].as_bool() == Some(true) && array(node, "args").is_empty()
}

fn unwrap(mut node: &Node, v14: bool) -> &Node {
    while tag(node) == "AstExprGroup" || (v14 && tag(node) == "AstExprTypeAssertion") {
        node = &node["expr"];
    }
    node
}

fn local(node: &Node) -> Option<&Node> {
    (tag(node) == "AstExprLocal").then_some(&node["local"])
}

fn name(node: &Node) -> Option<&str> {
    node["name"].as_str()
}

fn declaration(node: &Node) -> Option<&str> {
    node["location"].as_str()
}

fn is_bind(node: &Node) -> bool {
    matches!(tag(node), "AstStatLocal" | "AstStatAssign")
}

fn visit<'a>(node: &'a Node, action: &mut impl FnMut(&'a Node) -> bool) {
    match node {
        Node::Array(children) => {
            for child in children {
                visit(child, action);
            }
        }
        Node::Object(children) if action(node) => {
            for child in children.values() {
                visit(child, action);
            }
        }
        _ => {}
    }
}

fn dispatch_pc(node: &Node, v14: bool) -> Option<&str> {
    let condition = unwrap(&node["condition"], v14);
    if tag(condition) != "AstExprConstantBool" {
        return None;
    }
    match (tag(node), condition["value"].as_bool()) {
        ("AstStatWhile", Some(true)) | ("AstStatRepeat", Some(false)) => {}
        _ => return None,
    }
    let list = body(node);
    let prefix_length = if v14 { 1 } else { 2 };
    for (index, st) in list.iter().enumerate().take(prefix_length) {
        if !is_bind(st) || (v14 && array(st, "values").len() != 1) {
            continue;
        }
        let Some(next) = list.get(index + 1) else {
            continue;
        };
        let direct = tag(next) == "AstStatIf";
        let indirect = !v14
            && is_bind(next)
            && list.get(index + 2).is_some_and(|n| tag(n) == "AstStatIf")
            && matches!(array(next, "values"), [comparison] if {
                let comparison = unwrap(comparison, false);
                tag(comparison) == "AstExprBinary"
                    && matches!(comparison["op"].as_str(), Some("CompareLt" | "CompareLe" | "CompareGt" | "CompareGe" | "CompareEq" | "CompareNe"))
            });
        if !direct && !indirect {
            continue;
        }
        for (var, expr) in array(st, "vars").iter().zip(array(st, "values")) {
            let expr = unwrap(expr, v14);
            let dst = if tag(st) == "AstStatLocal" {
                Some(var)
            } else {
                local(var)
            };
            if tag(expr) != "AstExprIndexExpr"
                || dst.and_then(name).is_none()
                || local(unwrap(&expr["expr"], v14)).and_then(name).is_none()
            {
                continue;
            }
            if let Some(pc) = local(unwrap(&expr["index"], v14)).and_then(name) {
                return Some(pc);
            }
        }
    }
    None
}

fn declarations(maker: &Node) -> Decls<'_> {
    let mut known = HashMap::new();
    let mut add = |node| {
        if let (Some(at), Some(name)) = (declaration(node), name(node)) {
            known.insert(at, name);
        }
    };
    array(maker, "args").iter().for_each(&mut add);
    visit(&maker["body"], &mut |node| {
        match tag(node) {
            "AstExprFunction" => return false,
            "AstStatLocal" | "AstStatForIn" => array(node, "vars").iter().for_each(&mut add),
            "AstStatLocalFunction" => add(&node["name"]),
            "AstStatFor" => add(&node["var"]),
            _ => {}
        }
        true
    });
    known
}

fn maker_parameter(maker: &Node, v14: bool) -> Option<&str> {
    let args = array(maker, "args");
    let mut visible = Vec::<(&str, usize)>::new();
    let params = args.iter().filter_map(declaration).collect::<HashSet<_>>();
    for (index, arg) in args.iter().enumerate() {
        if let Some(name) = name(arg) {
            if let Some(old) = visible.iter_mut().find(|(key, _)| key == &name) {
                old.1 = index;
            } else {
                visible.push((name, index));
            }
        }
    }

    let mut aliases = HashMap::new();
    if !v14 {
        visit(&maker["body"], &mut |node| {
            if tag(node) == "AstStatLocal" {
                for (var, value) in array(node, "vars").iter().zip(array(node, "values")) {
                    if tag(var) == "AstLocal"
                        && let Some(src) = local(value).and_then(declaration)
                        && (params.contains(src) || aliases.contains_key(src))
                        && let Some(key) = declaration(var)
                    {
                        aliases.insert(key, src);
                    }
                }
            }
            true
        });
    }
    let resolve = |mut at| {
        for _ in 0..10 {
            if params.contains(at) {
                break;
            }
            let Some(&parent) = aliases.get(at) else {
                break;
            };
            at = parent;
        }
        at
    };
    let mut nested = HashMap::<&str, u32>::new();
    let mut alias_nested = HashMap::<&str, u32>::new();
    let mut direct = HashMap::<&str, u32>::new();
    visit(&maker["body"], &mut |node| {
        if tag(node) == "AstExprIndexExpr"
            && let Some(at) = local(if v14 {
                unwrap(&node["expr"], true)
            } else {
                &node["expr"]
            })
            .and_then(declaration)
        {
            let idx = if v14 {
                unwrap(&node["index"], true)
            } else {
                &node["index"]
            };
            if tag(idx) == "AstExprConstantNumber" {
                *direct.entry(at).or_default() += if v14 { 4 } else { 1 };
                let alias = resolve(at);
                if alias != at {
                    *direct.entry(alias).or_default() += 1;
                }
            }
            let inner = if v14 {
                unwrap(&idx["expr"], true)
            } else {
                &idx["expr"]
            };
            if tag(idx) == "AstExprIndexExpr" && local(inner).and_then(declaration) == Some(at) {
                *nested.entry(at).or_default() += if v14 { 8 } else { 1 };
                let alias = resolve(at);
                if alias != at {
                    *alias_nested.entry(alias).or_default() += 1;
                }
            }
        }
        true
    });

    let count = |table: &HashMap<&str, u32>, index| {
        args.get(index)
            .and_then(declaration)
            .and_then(|key| table.get(key))
            .copied()
            .unwrap_or(0)
    };
    let candidates = visible.iter().map(|(_, i)| *i).filter(|&i| v14 || i > 0);
    let best = if v14 {
        candidates
            .max_by_key(|&i| {
                let d = count(&direct, i);
                (count(&nested, i) + d, d, std::cmp::Reverse(i))
            })
            .unwrap_or(0)
    } else {
        let mut best = 1;
        let mut score = 0;
        for table in [&nested, &alias_nested, &direct] {
            for i in candidates.clone() {
                let value = count(table, i);
                if value > score || (value == score && std::ptr::eq(table, &nested) && i == 1) {
                    best = i;
                    score = value;
                }
            }
            if score > 0 {
                break;
            }
        }
        best
    };
    args.get(best).and_then(name)
}

fn used_locals<'a>(node: &'a Node) -> Decls<'a> {
    let mut used = HashMap::new();
    visit(node, &mut |expr| {
        if let Some(var) = local(expr)
            && let (Some(at), Some(name)) = (declaration(var), name(var))
        {
            used.insert(at, name);
        }
        true
    });
    used
}

fn counts<'a>(decls: &Decls<'a>) -> HashMap<&'a str, usize> {
    let mut totals = HashMap::new();
    for &value in decls.values() {
        *totals.entry(value).or_default() += 1;
    }
    totals
}

fn captures<'a>(maker: &'a Node, closure: &'a Node, chain: &[&'a Node]) -> BTreeSet<&'a str> {
    let own = declarations(maker);
    let used = used_locals(closure);
    let own_names = counts(&own);
    let mut captured = used
        .iter()
        .filter(|(k, name)| own.contains_key(*k) && own_names.get(*name) == Some(&1))
        .map(|(_, name)| *name)
        .collect::<BTreeSet<_>>();

    if !chain.is_empty()
        && let Some(at) = start(maker)
    {
        let visible: Decls<'_> = chain
            .iter()
            .flat_map(|fn_| declarations(fn_))
            .filter(|(key, _)| {
                key.split(" - ")
                    .next()
                    .and_then(point)
                    .is_some_and(|pos| pos <= at)
            })
            .collect();
        let visible_names = counts(&visible);
        for (key, name) in &used {
            if !own.contains_key(key)
                && visible.get(key) == Some(name)
                && visible_names.get(name) == Some(&1)
            {
                captured.insert(name);
            }
        }
    }
    captured
}

fn outer_env(maker: &Node) -> Vec<&str> {
    let own = declarations(maker);
    let mut found = used_locals(&maker["body"]);
    found.retain(|key, _| !own.contains_key(key));
    let totals = counts(&found);
    let mut unique: BTreeMap<_, _> = BTreeMap::new();
    for (key, name) in found {
        if totals.get(name) == Some(&1) {
            unique.insert(key, name);
        }
    }
    unique.into_values().collect()
}

fn bindings<'a>(
    closure: &Node,
    statements: &[(&'a Node, usize)],
    depth: Option<usize>,
) -> Option<(&'a Node, &'a str)> {
    for &(st, at) in statements.iter().rev() {
        if depth.is_some_and(|d| d != at + 1) {
            continue;
        }
        if is_bind(st) {
            for (var, value) in array(st, "vars").iter().zip(array(st, "values")) {
                if std::ptr::eq(unwrap(value, true), closure) {
                    let local = if tag(st) == "AstStatLocal" {
                        Some(var)
                    } else {
                        local(var)
                    };
                    if let Some(name) = local.and_then(name) {
                        return Some((st, name));
                    }
                }
            }
        } else if tag(st) == "AstStatLocalFunction"
            && std::ptr::eq(unwrap(&st["func"], true), closure)
            && let Some(name) = name(&st["name"])
        {
            return Some((st, name));
        }
    }
    None
}

fn v14_factory<'a>(
    stack: &[&'a Node],
    stmts: &[(&'a Node, usize)],
    pc: &str,
) -> Option<(&'a Node, &'a Node, &'a Node, &'a str)> {
    let pc_scopes = (1..stack.len())
        .rev()
        .filter(|&i| declarations(stack[i]).values().any(|nm| *nm == pc));
    for i in pc_scopes.clone() {
        let maker = stack[i - 1];
        if !array(maker, "args").is_empty()
            && let Some((st, name)) = bindings(stack[i], stmts, Some(i))
        {
            return Some((maker, stack[i], st, name));
        }
    }
    for i in pc_scopes {
        for j in (0..i).rev() {
            let maker = stack[j];
            if !array(maker, "args").is_empty()
                && let Some((st, name)) = bindings(stack[i], stmts, Some(j + 1))
                    .or_else(|| bindings(stack[i], stmts, None))
            {
                return Some((maker, stack[i], st, name));
            }
        }
    }
    for i in (0..stack.len().saturating_sub(1)).rev() {
        let maker = stack[i];
        if !array(maker, "args").is_empty() {
            for &closure in &stack[i + 1..] {
                if let Some((st, name)) = bindings(closure, stmts, Some(i + 1)) {
                    return Some((maker, closure, st, name));
                }
            }
        }
    }
    None
}

struct Curry<'a> {
    outer: &'a Node,
    middle: &'a Node,
    closure: &'a Node,
    first_return: &'a Node,
    named: Option<(&'a str, &'a Node, &'a str)>,
}

fn returned(st: &Node) -> Option<&Node> {
    let list = array(st, "list");
    (tag(st) == "AstStatReturn" && list.len() == 1).then(|| &list[0])
}

fn curry<'a>(stack: &[&'a Node], i: usize) -> Option<Curry<'a>> {
    let outer = *stack.get(i.checked_sub(2)?)?;
    let middle = stack[i - 1];
    let closure = stack[i];
    let first_return = body(outer).last()?;
    if array(outer, "args").len() < 5 {
        return None;
    }
    let returned_middle = returned(first_return)?;
    let named = if std::ptr::eq(returned_middle, middle) {
        None
    } else {
        let ret = body(middle).last()?;
        Some((
            name(local(returned_middle)?)?,
            ret,
            name(local(returned(ret)?)?)?,
        ))
    };
    Some(Curry {
        outer,
        middle,
        closure,
        first_return,
        named,
    })
}

fn params(node: &Node) -> Vec<&str> {
    let mut seen = HashSet::new();
    array(node, "args")
        .iter()
        .filter_map(name)
        .filter(|&nm| nm != "..." && seen.insert(nm))
        .collect()
}

fn argument_hook(proto: &str, v14: bool) -> String {
    let key = format!("({proto} or __PID)");
    let arg1 = if v14 {
        String::new()
    } else {
        format!(
            "if __PARG1 and not __PARG1[__PID[{key}]] and type((...))==\"number\" then __PARG1[__PID[{key}]]=(...) end;"
        )
    };
    format!(
        "if not __PID[{key}] then __PID.n=__PID.n+1;__PID[{key}]=__PID.n;end;{arg1}__ENT.n=__ENT.n+1;__ENT[__ENT.n%64]=__PID[{key}];__PLAST[__PID[{key}]]=__ENT.n;if __SKIPP[__PID[{key}]] then return end;"
    )
}

enum CaptureKind<'a> {
    V14(&'a [&'a str]),
    V15,
    Dispatch,
}

fn closure_hook(
    closure: &str,
    proto: &str,
    chunk: &str,
    site: Site,
    names: BTreeSet<&str>,
    kind: CaptureKind<'_>,
) -> String {
    let bindings = names
        .into_iter()
        .map(|nm| format!("__PA[{proto}].{nm}={nm};"))
        .collect::<String>();
    let (line, col) = site;
    if let CaptureKind::V14(outer) = kind {
        let externals = outer
            .iter()
            .enumerate()
            .map(|(i, nm)| format!("__PA[{proto}].__venv{}={nm};", i + 1))
            .collect::<String>();
        format!(
            " __PF[{closure}]={proto} if __PA and not __PA[{proto}] then __PA[{proto}]={{}};__PA.n=__PA.n+1;__PA[{proto}].__seq=__PA.n;__PA[{proto}].__maker=\"{chunk}@{line},{col}\";__PK[{proto}]={closure};{bindings}{externals} end "
        )
    } else {
        let (key, limit, trailing) = if matches!(kind, CaptureKind::Dispatch) {
            (Cow::Owned(format!("\"disp@{line},{col}\"")), 64, " ")
        } else {
            (Cow::Borrowed(proto), 8192, "")
        };
        format!(
            " __PF[{closure}]={key} if __PA and __PA.n<{limit} and {proto}~=nil and not __PA[{proto}] then __PA[{proto}]={{}};__PA.n=__PA.n+1;__PA[{proto}].__seq=__PA.n;__PA[{proto}].__maker=\"{chunk}@{line},{col}\";__PK[{key}]={closure};{bindings} end {trailing}"
        )
    }
}

fn curry_hooks(c: &Curry<'_>, chunk: &str, (line, col): Site, edits: &mut Vec<Edit>) {
    if let Some(site) = body(c.outer).first().and_then(start) {
        let bindings = params(c.outer)
            .iter()
            .map(|nm| format!("{nm}={nm}"))
            .collect::<Vec<_>>()
            .join(",");
        edits.push((site, format!("local __pv={{{bindings}}};if __PA and __PA.n<8192 then __PA.n=__PA.n+1;__PA[__pv]={{__seq=__PA.n,__maker=\"{chunk}@{line},{col}\",{bindings}}} end;")));
    }
    let middle_args = params(c.middle);
    if !middle_args.is_empty()
        && let Some(site) = body(c.middle).first().and_then(start)
    {
        let setters = middle_args
            .iter()
            .map(|nm| format!("__e.__m_{nm}={nm};"))
            .collect::<String>();
        edits.push((site, format!("do local __e=__PA and __PA[__pv];if __e and __e.__m==nil then __e.__m=true;{setters}end end;")));
    }
    if let Some((maker, ret, closure)) = c.named {
        for (node, name) in [(c.first_return, maker), (ret, closure)] {
            if let Some(site) = start(node) {
                edits.push((site, format!("__PF[{name}]=__pv;__PK[__pv]={name};")));
            }
        }
    } else {
        for (node, wrapper) in [
            (
                c.middle,
                "(function(__mk)__PF[__mk]=__pv;__PK[__pv]=__mk;return __mk end)(",
            ),
            (
                c.closure,
                "(function(__fn)__PF[__fn]=__pv;return __fn end)(",
            ),
        ] {
            if let (Some(start), Some(end)) = (start(node), end(node)) {
                edits.push((start, wrapper.to_owned()));
                edits.push((end, ")".to_owned()));
            }
        }
    }
}

struct Collector<'a> {
    chunk: &'a str,
    v14: bool,
    entries: Vec<Edit>,
    makers: Vec<Edit>,
    recorded: HashSet<(Site, bool)>,
    programs: Vec<walk::Program>,
}

impl Collector<'_> {
    fn entry(&mut self, site: Site, name: &str) {
        let hook = argument_hook(name, self.v14);
        if let Some((_, previous)) = self.entries.iter_mut().find(|(at, _)| *at == site) {
            *previous = hook;
        } else {
            self.entries.push((site, hook));
        }
    }

    fn program(
        &mut self,
        maker: &Node,
        closure: &Node,
        site: Site,
        proto: &str,
        captured: &BTreeSet<&str>,
    ) {
        let mut parameters = array(maker, "args")
            .iter()
            .filter(|arg| name(arg) == Some(proto));
        if let Some(arg) = parameters.next()
            && parameters.next().is_none()
            && let Some(program) = walk::Program::compile(
                format!("{}@{},{}", self.chunk, site.0, site.1),
                closure,
                arg,
                captured,
            )
        {
            self.programs.push(program);
        }
    }

    fn on_dispatch(&mut self, stack: &[&Node], stmts: &[(&Node, usize)], pc: &str) {
        if self.v14 {
            if let Some((maker, closure, st, name)) = v14_factory(stack, stmts, pc)
                && let Some(proto) = maker_parameter(maker, true)
            {
                if let Some(site) = body(closure).first().and_then(start) {
                    self.entry(site, proto);
                }
                if let Some(site) = end(st)
                    && self.recorded.insert((site, false))
                {
                    let captured = captures(maker, closure, &[]);
                    self.program(maker, closure, site, proto, &captured);
                    let code = closure_hook(
                        name,
                        proto,
                        self.chunk,
                        site,
                        captured,
                        CaptureKind::V14(&outer_env(maker)),
                    );
                    self.makers.push((site, code));
                }
            }
            return;
        }

        let Some(last) = stack.len().checked_sub(1) else {
            return;
        };
        let index = if last > 0 && open_varargs(stack[last]) && open_varargs(stack[last - 1]) {
            last - 1
        } else {
            last
        };
        let inner = if open_varargs(stack[index]) {
            Some(stack[index])
        } else {
            stack.iter().rev().copied().find(|n| open_varargs(n))
        };
        let outer = stack.iter().rposition(|n| array(n, "args").len() >= 2);
        let curried = curry(stack, index);
        if let (Some(inner), Some(outer)) = (inner, outer)
            && let Some(prototype) = maker_parameter(stack[outer], false)
            && let Some(site) = body(inner).first().and_then(start)
        {
            self.entry(site, if curried.is_some() { "__pv" } else { prototype });
        }

        if let Some(i) = outer
            && let Some(&closure) = stack.get(i + 1)
            && let Some(&(st, _)) = stmts.iter().rev().find(|(_, depth)| *depth == i + 1)
            && tag(st) == "AstStatAssign"
            && let Some(site) = end(st)
            && let Some(proto) = maker_parameter(stack[i], false)
            && let Some(name) =
                array(st, "vars")
                    .iter()
                    .zip(array(st, "values"))
                    .find_map(|(var, value)| {
                        std::ptr::eq(value, closure)
                            .then(|| local(var).and_then(name))
                            .flatten()
                    })
        {
            if self.recorded.insert((site, false)) {
                let names = captures(stack[i], closure, &stack[..i]);
                if curried.is_none() && inner.is_some_and(|node| std::ptr::eq(node, closure)) {
                    self.program(stack[i], closure, site, proto, &names);
                }
                let code = closure_hook(name, proto, self.chunk, site, names, CaptureKind::V15);
                self.makers.push((site, code));
            }
            return;
        }

        let closure = stack[index];
        let statements = body(closure);
        if !open_varargs(closure) || statements.len() < 2 || tag(&statements[0]) != "AstStatLocal" {
            return;
        }
        let Some(mut name) = array(&statements[0], "vars").first().and_then(name) else {
            return;
        };
        let mut target = 0;
        for (i, st) in statements.iter().enumerate().take(statements.len() - 1) {
            if tag(st) != "AstStatLocal" {
                break;
            }
            if let Some(found) =
                array(st, "values")
                    .iter()
                    .zip(array(st, "vars"))
                    .find_map(|(value, var)| {
                        (tag(value) == "AstExprCall")
                            .then(|| var["name"].as_str())
                            .flatten()
                    })
            {
                target = i;
                name = found;
                break;
            }
        }
        if let Some(site) = start(&statements[target + 1])
            && self.recorded.insert((site, true))
        {
            if let Some(c) = curried {
                curry_hooks(&c, self.chunk, site, &mut self.makers);
            } else {
                let own = declarations(closure);
                let shadowed = statements[..=target]
                    .iter()
                    .flat_map(|st| array(st, "vars").iter())
                    .filter_map(|node| node["name"].as_str())
                    .collect::<HashSet<_>>();
                let names = used_locals(&closure["body"])
                    .into_iter()
                    .filter(|(k, nm)| !own.contains_key(k) && !shadowed.contains(nm))
                    .map(|(_, nm)| nm)
                    .collect();
                let code = closure_hook(name, name, self.chunk, site, names, CaptureKind::Dispatch);
                self.makers.push((site, code));
            }
        }
    }
}

fn scopes<'a>(
    node: &'a Node,
    path: &mut Vec<&'a Node>,
    stmts: &mut Vec<(&'a Node, usize)>,
    collector: &mut Collector,
) {
    match node {
        Node::Array(children) => {
            for node in children {
                scopes(node, path, stmts, collector);
            }
        }
        Node::Object(children) => {
            let func = tag(node) == "AstExprFunction";
            let stmt = tag(node).starts_with("AstStat");
            if func {
                path.push(node);
            }
            if stmt {
                stmts.push((node, path.len()));
            }
            if matches!(tag(node), "AstStatRepeat" | "AstStatWhile")
                && let Some(pc) = dispatch_pc(node, collector.v14)
            {
                collector.on_dispatch(path, stmts, pc);
            }
            for child in children.values() {
                scopes(child, path, stmts, collector);
            }
            if stmt {
                stmts.pop();
            }
            if func {
                path.pop();
            }
        }
        _ => {}
    }
}

fn apply_edits(source: &[u8], edits: Vec<Edit>) -> Result<Vec<u8>> {
    if edits.is_empty() {
        return Ok(source.to_vec());
    }
    let mut lines = vec![0];
    lines.extend(
        source
            .iter()
            .enumerate()
            .filter_map(|(index, &byte)| (byte == b'\n').then_some(index + 1)),
    );
    let capacity = source.len() + edits.iter().map(|(_, code)| code.len()).sum::<usize>();
    let mut positions = Vec::with_capacity(edits.len());
    for (order, ((line, col), code)) in edits.into_iter().enumerate() {
        let offset = lines
            .get(line)
            .copied()
            .context("AST line exceeds source")?;
        let limit = lines.get(line + 1).map_or(source.len(), |next| next - 1);
        if col > limit - offset {
            bail!("AST column exceeds source at line {}", line + 1);
        }
        positions.push((offset + col, std::cmp::Reverse(order), code));
    }
    positions.sort_unstable_by_key(|(at, order, _)| (*at, *order));
    let mut patched = Vec::with_capacity(capacity);
    let mut offset = 0;
    for (at, _, code) in positions {
        patched.extend_from_slice(&source[offset..at]);
        patched.extend_from_slice(code.as_bytes());
        offset = at;
    }
    patched.extend_from_slice(&source[offset..]);
    Ok(patched)
}

pub struct Hooked {
    pub source: Vec<u8>,
    pub programs: Vec<walk::Program>,
}

pub fn hooks(
    ast: &Path,
    file: &Path,
    source: &[u8],
    plugin: Plugin,
    chunk: Option<&str>,
) -> Result<Hooked> {
    let run = process::collect(
        Command::new(ast).arg(file),
        Limits {
            hard: Duration::from_secs(120),
            idle: None,
            idle_on_stderr: false,
            forward_stderr: false,
            cancel: None,
            output_bytes: Some(256 * 1024 * 1024),
        },
    )?;
    if let Some(reason) = run.interrupted {
        bail!("Luau AST: {reason}");
    }
    if !run.status.success() {
        let diagnostic = latin1(&run.stderr)
            .lines()
            .take(3)
            .collect::<Vec<_>>()
            .join(" | ");
        bail!(
            "not valid Luau: {}",
            run.interrupted.as_deref().unwrap_or(&diagnostic)
        );
    }
    let text = match std::str::from_utf8(&run.stdout) {
        // The parser emits ASCII JSON plus source bytes. Match the original
        // Latin-1 decoding when there are non-ASCII literals.
        Ok(text) if text.is_ascii() => Cow::Borrowed(text),
        _ => Cow::Owned(latin1(&run.stdout)),
    };
    let mut deserializer = serde_json::Deserializer::from_str(&text);
    deserializer.disable_recursion_limit();
    let ast = Node::deserialize(&mut deserializer).context("malformed Luau AST")?;
    let key = chunk
        .map(Cow::Borrowed)
        .unwrap_or_else(|| Cow::Owned(chunk_key(source)));
    let mut collector = Collector {
        chunk: &key,
        v14: plugin == Plugin::V14,
        entries: Vec::new(),
        makers: Vec::new(),
        recorded: HashSet::new(),
        programs: Vec::new(),
    };
    scopes(
        &ast["root"],
        &mut Vec::new(),
        &mut Vec::new(),
        &mut collector,
    );
    collector.entries.append(&mut collector.makers);
    Ok(Hooked {
        source: apply_edits(source, collector.entries)?,
        programs: collector.programs,
    })
}

const SPIN: &[u8] = b"__SPIN.n=__SPIN.n+1;if __SPIN.n>=__SPIN.step then __SPIN.f()end;";
static V15_SPIN: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(
    r"(?-u:((?:while true do|repeat) (?:[A-Za-z_][A-Za-z0-9_]*\[\d+\]=[A-Za-z_][A-Za-z0-9_]*;\s*)?(?:local )?[A-Za-z_][A-Za-z0-9_]*(?:,[A-Za-z_][A-Za-z0-9_]*)*=(?:[A-Za-z_][A-Za-z0-9_]*,)?\(?[A-Za-z_][A-Za-z0-9_]*\[[A-Za-z_][A-Za-z0-9_]*\]\)?;?)(\s*(?:if|local)\b))",
).unwrap()
});
static V14_SPIN: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(
    r"(?-u:\b(?:while true do|repeat) (?:local )?[A-Za-z_]\w*(?:,[A-Za-z_]\w*)*=\s*\(\s*[A-Za-z_]\w*\[[A-Za-z_]\w*\]\s*\)\s*;|\bwhile true do (?:local )?[A-Za-z_]\w*(?:,[A-Za-z_]\w*)*=\s*[A-Za-z_]\w*\[[A-Za-z_]\w*\]\s*;)",
).unwrap()
});

pub fn spin(source: Vec<u8>, plugin: Plugin) -> Vec<u8> {
    let output = if plugin == Plugin::V14 {
        V14_SPIN.replace_all(&source, |matched: &Captures| [&matched[0], SPIN].concat())
    } else {
        V15_SPIN.replace_all(&source, |matched: &Captures| {
            let head = &matched[1];
            let semicolon = if head.ends_with(b";") {
                &b""[..]
            } else {
                &b";"[..]
            };
            [head, semicolon, SPIN, &matched[2]].concat()
        })
    };
    match output {
        Cow::Borrowed(_) => source,
        Cow::Owned(patched) => patched,
    }
}
