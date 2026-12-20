//! Local names inferred from how each value is made and used. A generated name
//! never shadows another local and never hides a global the script reads.

use crate::textpass::{Site, any, list, location, span, tag, text, walk};
use regex::Regex;
use serde_json::Value as Node;
use std::cmp::Reverse;
use std::collections::{HashMap, HashSet};
use std::slice::from_ref;
use std::sync::LazyLock;

macro_rules! pattern {
    ($name:ident, $text:expr) => {
        static $name: LazyLock<Regex> = LazyLock::new(|| Regex::new($text).unwrap());
    };
}

pattern!(GENERATED, r"^(?:[a-z][0-9]+(?:_[0-9]+)*|arg[0-9]+_*)$");
// The second pass also renames what the first fell back on without evidence.
pattern!(
    GENERIC,
    r"^(?:[a-z][0-9]+(?:_[0-9]+)*|arg[0-9]*_*|v|tbl[0-9]*|str[0-9]*|n[0-9]*|flag[0-9]*|list[0-9]*|fn[0-9]*|result[0-9]+|clone[0-9]*|obj[0-9]*|value[0-9]+|item[0-9]+|[A-Za-z]_[0-9]+)$"
);
pattern!(LABEL, r"^([A-Za-z][A-Za-z ]{0,30}?)\s*[:=]\s*$");
pattern!(TITLE_NOTE, r"\s*[(\[].*\n?$");
pattern!(TITLE_WORD, r"[A-Za-z][A-Za-z0-9]*");
pattern!(STATE_SUFFIX, r"\s*:\s*[A-Za-z0-9_]*$");
pattern!(CAPTION, r"^[A-Z][A-Za-z0-9 _]{1,30}$");
pattern!(
    BUILDER,
    r"^(?:Create|Make|New|Build|Add|Get|Register)([A-Z][A-Za-z0-9_]+)$"
);
pattern!(
    HELPER,
    r"^(?:get|find|create|make|new|load|read|fetch|build|generate|deep)([A-Z][A-Za-z0-9_]*)$"
);
pattern!(
    MUTATOR,
    r"^(?:add|insert|remove|spawn|destroy|equip|unequip)([A-Z][A-Za-z0-9_]*)$"
);
pattern!(SNAKE, r"^[a-z][a-z0-9_]*$");
pattern!(FOR_STEP, r"^o_[0-9]+$");

fn keyword(name: &str) -> bool {
    matches!(
        name,
        "and"
            | "break"
            | "do"
            | "else"
            | "elseif"
            | "end"
            | "false"
            | "for"
            | "function"
            | "if"
            | "in"
            | "local"
            | "nil"
            | "not"
            | "or"
            | "repeat"
            | "return"
            | "then"
            | "true"
            | "until"
            | "while"
            | "continue"
            | "type"
            | "export"
            | "self"
    )
}

/// Names that say what a value is, not what it is for.
fn weak(name: &str) -> bool {
    matches!(
        name,
        "str" | "n" | "tbl" | "flag" | "fn" | "value" | "key" | "kind" | "num" | "obj" | "result"
    )
}

fn datatype(name: &str) -> Option<&'static str> {
    Some(match name {
        "Color3" => "color",
        "Vector3" => "vector",
        "Vector2" => "vector2",
        "UDim2" => "udim2",
        "UDim" => "udim",
        "CFrame" => "cframe",
        "TweenInfo" => "tweenInfo",
        "ColorSequence" => "colorSequence",
        "NumberSequence" => "numberSequence",
        "NumberRange" => "numberRange",
        "Rect" => "rect",
        "RaycastParams" => "raycastParams",
        "OverlapParams" => "overlapParams",
        "Ray" => "ray",
        "BrickColor" => "brickColor",
        "Font" => "font",
        "PhysicalProperties" => "physicalProperties",
        _ => return None,
    })
}

fn method_result(name: &str) -> Option<&'static str> {
    Some(match name {
        "GetChildren" => "children",
        "GetDescendants" => "descendants",
        "GetPlayers" => "players",
        "Clone" => "clone",
        "Connect" | "Once" => "connection",
        "Create" => "tween",
        "GetPropertyChangedSignal" => "signal",
        "GetMouse" => "mouse",
        "Raycast" => "hit",
        "InvokeServer" | "HttpGet" | "GetAsync" => "response",
        "JSONDecode" => "data",
        "JSONEncode" => "json",
        "match" => "match",
        "gsub" | "sub" | "lower" | "upper" | "format" | "rep" => "str",
        "find" => "pos",
        "split" => "parts",
        "GetAttribute" => "attribute",
        "IsA" => "isA",
        "Wait" => "result",
        _ => return None,
    })
}

/// UI-library builder methods: the local is named after the component it holds.
fn component(name: &str) -> Option<&'static str> {
    Some(match name {
        "Window" | "CreateWindow" => "window",
        "Section" | "AddSection" => "section",
        "Tab" | "CreateTab" | "AddTab" => "tab",
        "Toggle" | "AddToggle" | "CreateToggle" => "toggle",
        "Button" | "AddButton" => "button",
        "Dropdown" | "AddDropdown" => "dropdown",
        "Slider" | "AddSlider" => "slider",
        "Input" => "input",
        "Textbox" => "textbox",
        "Paragraph" => "paragraph",
        "Label" | "AddLabel" => "label",
        "Keybind" => "keybind",
        "ColorPicker" => "colorPicker",
        "Divider" => "divider",
        "Groupbox" => "groupbox",
        "Tabbox" => "tabbox",
        _ => return None,
    })
}

/// The value a UI library hands a component's Callback.
fn component_value(name: &str) -> Option<&'static str> {
    Some(match name {
        "Toggle" => "enabled",
        "Checkbox" => "checked",
        "Dropdown" => "option",
        "Input" | "Textbox" | "TextBox" => "text",
        "Slider" => "value",
        "Keybind" => "key",
        "Colorpicker" | "ColorPicker" => "color",
        _ => return None,
    })
}

fn global_result(name: &str) -> Option<&'static str> {
    Some(match name {
        "tick" | "time" | "os.clock" | "os.time" => "now",
        "type" | "typeof" => "kind",
        "tostring" | "string.format" | "string.rep" | "string.sub" | "table.concat" => "str",
        "tonumber" => "num",
        "setmetatable" => "obj",
        "loadstring" => "chunk",
        "getgenv" => "genv",
        "getfenv" => "env",
        "gethui" => "hui",
        "math.floor" | "math.clamp" | "math.min" | "math.max" | "math.abs" | "math.random" => "n",
        "select" | "unpack" | "table.unpack" | "rawget" => "value",
        "coroutine.create" | "task.spawn" | "task.delay" => "thread",
        "Instance.new" => "instance",
        "newproxy" => "proxy",
        "next" => "key",
        _ => return None,
    })
}

fn signal_parameters(name: &str) -> &'static [&'static str] {
    match name {
        "PlayerAdded" | "PlayerRemoving" | "Triggered" => &["player"],
        "CharacterAdded" | "CharacterRemoving" | "CharacterAppearanceLoaded" => &["character"],
        "Touched" | "TouchEnded" => &["hit"],
        "InputBegan" | "InputEnded" | "InputChanged" => &["input", "gameProcessed"],
        "Heartbeat" | "RenderStepped" | "PreSimulation" | "PostSimulation" | "PreRender" => {
            &["deltaTime"]
        }
        "Stepped" => &["time", "deltaTime"],
        "ChildAdded" | "ChildRemoved" => &["child"],
        "DescendantAdded" | "DescendantRemoving" => &["descendant"],
        "HealthChanged" => &["health"],
        "Chatted" => &["message"],
        "FocusLost" => &["enterPressed", "inputObject"],
        "PromptTriggered" | "PromptButtonHoldBegan" => &["prompt", "player"],
        "Idled" => &["idleTime"],
        "MouseButton1Down" => &["x", "y"],
        "Activated" => &["inputObject", "clickCount"],
        "AncestryChanged" => &["child", "parent"],
        "AttributeChanged" => &["attribute"],
        "StateChanged" => &["old", "new"],
        "MoveToFinished" => &["reached"],
        "Completed" => &["playbackState"],
        _ => &[],
    }
}

const GUI_MEMBERS: &[&str] = &[
    "AbsolutePosition",
    "AbsoluteSize",
    "AbsoluteRotation",
    "BackgroundColor3",
    "BackgroundTransparency",
    "BorderSizePixel",
    "TextColor3",
    "TextSize",
    "TextTransparency",
    "InputBegan",
    "InputEnded",
    "MouseEnter",
    "MouseLeave",
    "MouseButton1Click",
    "MouseButton1Down",
    "Activated",
    "ZIndex",
    "AnchorPoint",
    "ClipsDescendants",
    "AutoButtonColor",
    "CanvasSize",
    "CanvasPosition",
    "ImageColor3",
    "Image",
];
const OPTION_FIELDS: &[&str] = &[
    "Callback",
    "Default",
    "Title",
    "Min",
    "Max",
    "Options",
    "Threshold",
    "Cutoff",
    "Placeholder",
    "Description",
    "TweenTime",
    "Multi",
    "Increment",
    "Rounding",
    "Keybind",
    "MinSize",
    "MaxSize",
    "Step",
    "Precision",
    "MinItemCount",
    "MaxItemCount",
    "Items",
    "Values",
    "Value",
    "Suffix",
    "Prefix",
    "Format",
    "Decimals",
    "Range",
];

fn identifier(name: &str) -> bool {
    !name.is_empty()
        && !name.as_bytes()[0].is_ascii_digit()
        && name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

/// 'UICorner' -> 'uiCorner', 'Humanoid Root' -> 'humanoidRoot'.
fn camel(source: &str) -> Option<String> {
    let parts: Vec<_> = source
        .split(|c: char| !c.is_ascii_alphanumeric())
        .filter(|part| !part.is_empty())
        .collect();
    let mut word = String::new();
    for part in &parts {
        let shouted = part.bytes().any(|b| b.is_ascii_uppercase())
            && !part.bytes().any(|b| b.is_ascii_lowercase());
        word.push(char::from(part.as_bytes()[0].to_ascii_uppercase()));
        if parts.len() > 1 && shouted {
            word.push_str(&part[1..].to_ascii_lowercase());
        } else {
            word.push_str(&part[1..]);
        }
    }
    let first = word.chars().next()?;
    let run = word.bytes().take_while(u8::is_ascii_uppercase).count();
    let lower = if run == word.len() {
        run
    } else if run >= 2 && word.as_bytes()[run].is_ascii_lowercase() {
        run - 1
    } else {
        1
    };
    word[..lower].make_ascii_lowercase();
    if first.is_ascii_digit() {
        word.insert(0, 'n');
    }
    word.truncate(32);
    Some(word)
}

fn lower_first(name: &str) -> String {
    let mut name = name.to_owned();
    if let Some(first) = name.get_mut(..1) {
        first.make_ascii_lowercase();
    }
    name
}

fn singular(name: &str) -> Option<String> {
    if name == "children" {
        return Some("child".to_owned());
    }
    if name.len() > 4
        && let Some(stem) = name.strip_suffix("ies")
    {
        return Some(format!("{stem}y"));
    }
    if name.len() > 3 && !name.ends_with("ss") {
        return name.strip_suffix('s').map(str::to_owned);
    }
    None
}

fn constant(node: &Node) -> Option<&str> {
    if tag(node) == "AstExprConstantString" {
        node["value"].as_str()
    } else {
        None
    }
}

/// A string constant that is not empty.
fn word(node: &Node) -> Option<&str> {
    constant(node).filter(|value| !value.is_empty())
}

/// 'a.b.c' for chains of a global and names.
fn dotted(node: &Node) -> Option<String> {
    match tag(node) {
        "AstExprGlobal" => Some(text(node, "global").to_owned()),
        "AstExprIndexName" if text(node, "op") == "." => {
            let mut path = dotted(&node["expr"])?;
            path.push('.');
            path.push_str(text(node, "index"));
            Some(path)
        }
        _ => None,
    }
}

/// Where the local this expression reads was declared.
fn declared(node: &Node) -> Option<&str> {
    (tag(node) == "AstExprLocal").then(|| location(&node["local"]))
}

fn string_field<'a>(table: &'a Node, keys: &[&str]) -> Option<&'a str> {
    if tag(table) != "AstExprTable" {
        return None;
    }
    list(table, "items").iter().find_map(|item| {
        constant(&item["key"]).filter(|key| keys.contains(key))?;
        constant(&item["value"])
    })
}

/// f("RouterClient") -> RouterClient, x.get("TradeAPI/SendTrade") -> sendTrade.
fn argument_name(call: &Node) -> Option<String> {
    let value = word(list(call, "args").first()?)?;
    let last = value.rsplit(['/', '.', ':', '\\']).next()?;
    if !identifier(last) || !(2..=41).contains(&last.len()) || keyword(last) {
        return None;
    }
    if last.as_bytes()[0].is_ascii_uppercase() && last.bytes().any(|b| b.is_ascii_lowercase()) {
        return Some(last.to_owned());
    }
    camel(last)
}

/// Same variable path: locals by declaration, globals by name, .x chains.
fn same(a: &Node, b: &Node) -> bool {
    tag(a) == tag(b)
        && match tag(a) {
            "AstExprLocal" => declared(a) == declared(b),
            "AstExprGlobal" => a["global"] == b["global"],
            "AstExprIndexName" => a["index"] == b["index"] && same(&a["expr"], &b["expr"]),
            _ => false,
        }
}

#[derive(Clone)]
enum Source<'a> {
    Local(&'a str),
    Name(Option<String>),
}

#[derive(Clone)]
enum Hint<'a> {
    Name(String),
    /// The value of a generic for, named after what is iterated.
    Element(Option<Source<'a>>),
}

impl Hint<'_> {
    fn is(&self, name: &str) -> bool {
        matches!(self, Self::Name(hint) if hint == name)
    }
}

#[derive(Default)]
struct Info<'a> {
    name: &'a str,
    scope: (Site, Site),
    /// The declaration, then every reference.
    spans: Vec<(Site, Site)>,
    hint: Option<Hint<'a>>,
    /// Values given to it, with the position in a call's results.
    hints: Vec<(&'a Node, usize)>,
    prop: Option<Option<String>>,
    label: Option<Option<String>>,
    role: Option<&'static str>,
    fallback: Option<&'static str>,
    fields: HashSet<&'a str>,
    flags: HashSet<(&'a str, bool)>,
    stored: Vec<&'a str>,
    methods: usize,
    loop_variable: bool,
    dispatch: bool,
    list: bool,
    counter: bool,
    new: Option<String>,
}

impl Info<'_> {
    fn described(&self) -> Option<String> {
        self.label
            .clone()
            .flatten()
            .or_else(|| self.prop.clone().flatten())
    }

    fn parameter(&self) -> bool {
        self.hint.as_ref().is_some_and(|hint| hint.is("arg"))
    }

    /// Nothing but its position in a parameter list is known.
    fn unnamed(&self) -> bool {
        self.hint.is_none() || self.parameter()
    }
}

struct Namer<'a> {
    refine: bool,
    root: &'a Node,
    infos: Vec<Info<'a>>,
    index: HashMap<&'a str, usize>,
    globals: HashSet<&'a str>,
    signals: Vec<&'a str>,
    methods: Vec<&'a str>,
    in_connect: bool,
    pending: Vec<(&'a str, &'static str)>,
    receivers: Vec<&'a str>,
}

pub fn rename(source: &str, root: &Node, refine: bool) -> String {
    let mut namer = Namer {
        refine,
        root,
        infos: Vec::new(),
        index: HashMap::new(),
        globals: HashSet::new(),
        signals: Vec::new(),
        methods: Vec::new(),
        in_connect: false,
        pending: Vec::new(),
        receivers: Vec::new(),
    };
    namer.block(root);
    namer.assign_names();
    namer.rewrite(source)
}

impl<'a> Namer<'a> {
    fn generated(&self, name: &str) -> bool {
        if self.refine {
            GENERIC.is_match(name)
        } else {
            GENERATED.is_match(name)
        }
    }

    fn declare(&mut self, node: &'a Node, scope: (Site, Site)) -> usize {
        let key = location(node);
        if let Some(&id) = self.index.get(key) {
            return id;
        }
        let id = self.infos.len();
        self.infos.push(Info {
            name: text(node, "name"),
            scope,
            spans: vec![span(key)],
            ..Info::default()
        });
        self.index.insert(key, id);
        id
    }

    fn at(&mut self, key: &str) -> Option<&mut Info<'a>> {
        let id = *self.index.get(key)?;
        Some(&mut self.infos[id])
    }

    /// The local an expression reads.
    fn info(&mut self, node: &Node) -> Option<&mut Info<'a>> {
        self.at(declared(node)?)
    }

    // ---- collection

    fn block(&mut self, block: &'a Node) {
        let end = span(location(block)).1;
        for statement in list(block, "body") {
            self.statement(statement, end);
        }
    }

    fn expressions(&mut self, nodes: &'a [Node]) {
        for node in nodes {
            self.expression(node);
        }
    }

    /// Visits the expressions (and the blocks of functions) directly below `node`.
    fn children(&mut self, node: &'a Node, blocks: bool) {
        let Some(fields) = node.as_object() else {
            return;
        };
        for value in fields.values() {
            if let Some(values) = value.as_array() {
                for value in values {
                    if tag(value).starts_with("AstExpr") {
                        self.expression(value);
                    }
                }
            } else if tag(value).starts_with("AstExpr") {
                self.expression(value);
            } else if blocks && tag(value) == "AstStatBlock" {
                self.block(value);
            }
        }
    }

    fn value_hint(values: &'a [Node], index: usize) -> Option<(&'a Node, usize)> {
        if let Some(value) = values.get(index) {
            return Some((value, 0));
        }
        let last = values.last()?;
        (tag(last) == "AstExprCall").then(|| (last, index + 1 - values.len()))
    }

    fn statement(&mut self, node: &'a Node, block_end: Site) {
        let (start, end) = span(location(node));
        match tag(node) {
            "AstStatLocal" => {
                let (variables, values) = (list(node, "vars"), list(node, "values"));
                self.expressions(values);
                for (variable, value) in variables.iter().zip(values) {
                    self.default_role(variable, value);
                }
                // `local f = function` may become `local function f`, whose
                // scope covers the body too.
                let function = variables.len() == 1
                    && values.len() == 1
                    && tag(&values[0]) == "AstExprFunction";
                let from = if function { start } else { end };
                for (i, variable) in variables.iter().enumerate() {
                    let id = self.declare(variable, (from, block_end));
                    self.infos[id].hints.extend(Self::value_hint(values, i));
                }
            }
            "AstStatLocalFunction" => {
                let id = self.declare(&node["name"], (start, block_end));
                self.infos[id].hints.push((&node["func"], 0));
                self.expression(&node["func"]);
            }
            "AstStatAssign" => self.assignment(node),
            "AstStatFor" => {
                for field in ["from", "to", "step"] {
                    if node[field].is_object() {
                        self.expression(&node[field]);
                    }
                }
                let body = &node["body"];
                let id = self.declare(&node["var"], span(location(body)));
                self.infos[id].hint = Some(Hint::Name("i".to_owned()));
                self.block(body);
            }
            "AstStatForIn" => self.generic_for(node),
            "AstStatBlock" => self.block(node),
            "AstStatIf" => {
                self.expression(&node["condition"]);
                self.block(&node["thenbody"]);
                let other = &node["elsebody"];
                if tag(other) == "AstStatIf" {
                    self.statement(other, block_end);
                } else if other.is_object() {
                    self.block(other);
                }
            }
            "AstStatWhile" => {
                self.expression(&node["condition"]);
                self.block(&node["body"]);
            }
            "AstStatRepeat" => {
                self.block(&node["body"]);
                self.expression(&node["condition"]);
            }
            "AstStatCompoundAssign" => {
                let value = &node["value"];
                if matches!(text(node, "op"), "Add" | "Sub")
                    && tag(value) == "AstExprConstantNumber"
                    && value["value"].as_f64() == Some(1.0)
                    && let Some(info) = self.info(&node["var"])
                {
                    info.counter = true;
                }
                self.expression(&node["var"]);
                self.expression(value);
            }
            _ => self.children(node, false),
        }
    }

    fn generic_for(&mut self, node: &'a Node) {
        let values = list(node, "values");
        self.expressions(values);
        let scope = span(location(&node["body"]));
        let list_order = values.first().is_some_and(|first| {
            tag(first) == "AstExprCall" && dotted(&first["func"]).as_deref() == Some("ipairs")
        });
        let hints = for_hints(node, list_order);
        for (i, (variable, mut hint)) in list(node, "vars").iter().zip(hints).enumerate() {
            let id = self.declare(variable, scope);
            let info = &mut self.infos[id];
            if self.refine {
                info.loop_variable = true;
                if i == 1 {
                    // Nothing to name it after: an element of a list is an item.
                    let fallback = if list_order { "item" } else { "value" };
                    info.fallback = Some(fallback);
                    if matches!(hint, Hint::Element(None)) {
                        hint = Hint::Name(fallback.to_owned());
                    }
                }
            }
            info.hint = Some(hint);
        }
        self.block(&node["body"]);
    }

    /// `local cb = param or function() end`: param is a callback;
    /// `local s = param or "Toggle"` inside x.Toggle = function: a title.
    fn default_role(&mut self, variable: &'a Node, value: &'a Node) {
        if tag(value) != "AstExprBinary" || text(value, "op") != "Or" {
            return;
        }
        let method = self.methods.last().copied();
        let right = &value["right"];
        let (own, role) = if tag(right) == "AstExprFunction" {
            ("userCallback", "callback")
        } else if method.is_some() && constant(right) == method {
            ("text", "title")
        } else {
            return;
        };
        if let Some(info) = self.info(&value["left"])
            && info.parameter()
        {
            info.role = Some(own);
            self.pending.push((location(variable), role));
        }
    }

    fn assignment(&mut self, node: &'a Node) {
        let (targets, values) = (list(node, "vars"), list(node, "values"));
        self.expressions(targets);
        for (i, value) in values.iter().enumerate() {
            let method = targets.get(i).filter(|target| {
                tag(target) == "AstExprIndexName" && tag(value) == "AstExprFunction"
            });
            if let Some(target) = method {
                self.methods.push(text(target, "index"));
                let arguments = list(value, "args");
                if arguments.len() >= 2 {
                    // x.Name = function(a, ...): a is self if it is never used.
                    self.receivers.push(location(&arguments[0]));
                }
            }
            self.expression(value);
            if method.is_some() {
                self.methods.pop();
            }
        }
        for (target, value) in targets.iter().zip(values) {
            if tag(target) != "AstExprIndexName" {
                continue;
            }
            // obj.Text = x / obj.BackgroundColor3 = x or default: x is a text / color.
            let named = if tag(value) == "AstExprBinary" && text(value, "op") == "Or" {
                &value["left"]
            } else {
                value
            };
            if let Some(info) = self.info(named) {
                info.prop
                    .get_or_insert_with(|| camel(text(target, "index")));
            }
            if tag(value) == "AstExprFunction"
                && let Some(info) = self.info(&target["expr"])
            {
                info.methods += 1;
            }
        }
        let signal = self.signals.last().copied();
        for (i, target) in targets.iter().enumerate() {
            let Some(info) = self.info(target) else {
                continue;
            };
            if let (Some(signal), Some(value)) = (signal, values.get(i))
                && tag(value) == "AstExprConstantBool"
            {
                info.flags
                    .insert((signal, value["value"].as_bool() == Some(true)));
            }
            info.hints.extend(Self::value_hint(values, i));
        }
    }

    fn expression(&mut self, node: &'a Node) {
        match tag(node) {
            "AstExprLocal" => {
                if let Some(info) = self.info(node) {
                    info.spans.push(span(location(node)));
                }
                return;
            }
            "AstExprGlobal" => {
                self.globals.insert(text(node, "global"));
                return;
            }
            "AstExprIndexName" => {
                if let Some(info) = self.info(&node["expr"]) {
                    info.fields.insert(text(node, "index"));
                }
            }
            "AstExprCall" => {
                let function = &node["func"];
                let signal = tag(function) == "AstExprIndexName"
                    && tag(&function["expr"]) == "AstExprIndexName";
                if signal
                    && matches!(text(function, "index"), "Connect" | "Once")
                    && !self.in_connect
                {
                    // Remember which signal's callback a flag is set in.
                    self.signals.push(text(&function["expr"], "index"));
                    self.in_connect = true;
                    self.expression(node);
                    self.in_connect = false;
                    self.signals.pop();
                    return;
                }
                self.in_connect = false;
                if self.call(node, signal) {
                    return;
                }
            }
            "AstExprBinary" if text(node, "op") == "Concat" => {
                // "Speed: " .. n -> speed
                if let Some(label) = constant(&node["left"])
                    .filter(|_| tag(&node["right"]) == "AstExprLocal")
                    .and_then(|value| LABEL.captures(value))
                    && let Some(info) = self.info(&node["right"])
                {
                    info.label.get_or_insert_with(|| camel(&label[1]));
                }
            }
            "AstExprFunction" => {
                let body = &node["body"];
                let scope = (span(location(node)).0, span(location(body)).1);
                for argument in list(node, "args") {
                    let id = self.declare(argument, scope);
                    self.infos[id]
                        .hint
                        .get_or_insert_with(|| Hint::Name("arg".to_owned()));
                }
                self.block(body);
                return;
            }
            _ => {}
        }
        self.children(node, true);
    }

    /// Evidence from a call. True when its subexpressions are visited too.
    fn call(&mut self, node: &'a Node, signal: bool) -> bool {
        let (function, arguments) = (&node["func"], list(node, "args"));
        let path = dotted(function);
        // A parameter passed straight to a known API is named after its argument.
        let roles: &[(usize, &'static str)] = match path.as_deref() {
            Some("TweenInfo.new") => &[(0, "duration")],
            Some("Instance.new") => &[(0, "className"), (1, "parent")],
            Some("task.wait" | "wait" | "task.delay" | "delay") => &[(0, "seconds")],
            _ if tag(function) == "AstExprIndexName"
                && text(function, "index") == "Create"
                && arguments.len() == 3 =>
            {
                &[(0, "target"), (2, "goal")]
            }
            _ => &[],
        };
        for &(i, role) in roles {
            if let Some(argument) = arguments.get(i)
                && let Some(info) = self.info(argument)
                && info.parameter()
            {
                info.role.get_or_insert(role);
            }
        }
        if path.as_deref() == Some("table.insert")
            && let Some(first) = arguments.first()
            && let Some(info) = self.info(first)
        {
            info.list = true;
        }
        // t[k](...) with a computed key: t is a dispatch table.
        if tag(function) == "AstExprIndexExpr"
            && constant(&function["index"]).is_none()
            && let Some(info) = self.info(&function["expr"])
        {
            info.dispatch = true;
        }
        // signal:Connect(function(input, gameProcessed) ...): parameters from the signal
        if signal
            && !arguments.is_empty()
            && matches!(
                text(function, "index"),
                "Connect" | "Once" | "ConnectParallel"
            )
        {
            let names = signal_parameters(text(&function["expr"], "index"));
            if !names.is_empty() {
                self.expression(function);
                self.expressions(arguments);
                self.callback_parameters(&arguments[0], names);
                return true;
            }
        }
        false
    }

    /// Names the parameters of a function (literal, or a local holding one).
    fn callback_parameters(&mut self, callback: &'a Node, names: &[&str]) {
        let literal = if tag(callback) == "AstExprLocal" {
            self.info(callback).and_then(|info| {
                info.hints
                    .iter()
                    .map(|(node, _)| *node)
                    .find(|node| tag(node) == "AstExprFunction")
            })
        } else {
            Some(callback).filter(|node| tag(node) == "AstExprFunction")
        };
        let Some(function) = literal else { return };
        for (argument, name) in list(function, "args").iter().zip(names) {
            if let Some(info) = self.at(location(argument))
                && info.unnamed()
            {
                info.hint = Some(Hint::Name((*name).to_owned()));
            }
        }
    }

    // ---- inference

    fn function_name(&mut self, function: &'a Node) -> Option<String> {
        let body = list(&function["body"], "body");
        let (first, last) = (body.first()?, body.last()?);
        if self.refine
            && let Some(name) = self.body_name(function, body)
        {
            return Some(name);
        }
        // S.Shield = not S.Shield -> toggleShield
        if tag(first) == "AstStatAssign"
            && let ([target], [value]) = (list(first, "vars"), list(first, "values"))
            && tag(target) == "AstExprIndexName"
            && tag(value) == "AstExprUnary"
            && text(value, "op") == "Not"
            && same(target, &value["expr"])
        {
            return camel(&format!("toggle {}", text(target, "index")));
        }
        // Returns the local it made with Instance.new("Frame") -> createFrame
        if tag(last) == "AstStatReturn"
            && let [result] = list(last, "list")
            && let Some(made) = declared(result)
        {
            for statement in body {
                if tag(statement) == "AstStatLocal"
                    && let [variable] = list(statement, "vars")
                    && location(variable) == made
                    && let Some(value) = list(statement, "values").first()
                    && tag(value) == "AstExprCall"
                    && matches!(
                        dotted(&value["func"]).as_deref(),
                        Some("Instance.new" | "Drawing.new")
                    )
                    && let Some(class) = list(value, "args").first().and_then(word)
                {
                    return camel(&format!("create {class}"));
                }
            }
        }
        None
    }

    /// Names from what a whole function does: generateGUID, deepCopy, findKey, ...
    fn body_name(&mut self, function: &'a Node, body: &'a [Node]) -> Option<String> {
        if let [only] = body
            && tag(only) == "AstStatReturn"
            && let [result] = list(only, "list")
            && tag(result) == "AstExprCall"
            && tag(&result["func"]) == "AstExprIndexName"
            && text(&result["func"], "op") == ":"
        {
            let method = text(&result["func"], "index");
            if method.len() >= 2 && method.as_bytes()[0].is_ascii_uppercase() {
                return Some(lower_first(method));
            }
        }
        let parameters = list(function, "args");
        let (mut table_text, mut empty_table, mut passes_local) = (false, false, false);
        let mut keyed = Vec::new();
        let mut loops = Vec::new();
        for statement in body {
            walk(statement, &mut |node| match tag(node) {
                "AstExprConstantString" => table_text |= text(node, "value") == "table",
                "AstStatForIn" => loops.push(node),
                "AstExprTable" => empty_table |= list(node, "items").is_empty(),
                "AstExprCall" => {
                    let arguments = list(node, "args");
                    passes_local |= tag(&node["func"]) == "AstExprLocal"
                        && arguments
                            .first()
                            .is_some_and(|first| tag(first) == "AstExprLocal");
                    if let [key, callback] = arguments
                        && tag(callback) == "AstExprFunction"
                        && let Some(key) = constant(key).filter(|key| SNAKE.is_match(key))
                    {
                        keyed.push((key, callback));
                    }
                }
                _ => {}
            });
        }
        // if type(x) ~= "table" then return x end ... for k, v in pairs(x) do t[k] = f(v) end
        if let Some(parameter) = parameters.first()
            && table_text
            && !loops.is_empty()
            && empty_table
            && passes_local
        {
            self.name_parameters(from_ref(parameter), &["value"]);
            return Some("deepCopy".to_owned());
        }
        // update("pet_char_wrappers", function(list) ... table.remove(list, i) ... end)
        if let [(key, callback)] = keyed[..]
            && body.len() <= 3
        {
            let (verb, one) = match mutation(&callback["body"]) {
                Some(verb) => (verb, singular(key)),
                None => ("update", None),
            };
            if let Some(mut noun) = camel(one.as_deref().unwrap_or(key)) {
                noun[..1].make_ascii_uppercase();
                return Some(format!("{verb}{noun}"));
            }
        }
        // for k, v in pairs(t) do if pred(v, k) then return k end end
        if parameters.len() == 2 && loops.iter().any(|node| match list(node, "vars") {
            [key, _] => any(&node["body"], &mut |node| {
                tag(node) == "AstStatReturn"
                    && matches!(list(node, "list"), [one] if declared(one) == Some(location(key)))
            }),
            _ => false,
        }) {
            return Some("findKey".to_owned());
        }
        None
    }

    fn infer(&mut self, node: &'a Node, index: usize) -> Option<String> {
        let fixed = |name: &str| Some(name.to_owned());
        match tag(node) {
            "AstExprCall" => self.infer_call(node, index),
            "AstExprIndexName" => dotted(node)
                .as_deref()
                .and_then(|path| datatype(path.split('.').next()?))
                .map(str::to_owned)
                .or_else(|| camel(text(node, "index"))),
            "AstExprIndexExpr" => {
                if let Some(key) = word(&node["index"]) {
                    return camel(key);
                }
                // petCharWrappers[i] -> petCharWrapper
                let base = &node["expr"];
                if self.refine && tag(base) == "AstExprLocal" {
                    let name = text(&base["local"], "name");
                    if !GENERIC.is_match(name) {
                        return singular(name);
                    }
                }
                None
            }
            "AstExprFunction" => self.function_name(node).or_else(|| fixed("fn")),
            "AstExprTable" => fixed("tbl"),
            // local cachedSkinAssets = CachedSkinAssets
            "AstExprGlobal" => {
                let name = text(node, "global");
                let own = lower_first(name);
                (own != name && identifier(&own) && !keyword(&own)).then_some(own)
            }
            "AstExprBinary" => match text(node, "op") {
                // `x or default`: named after x
                "Or" => {
                    let left = self.infer(&node["left"], 0);
                    if left.as_deref().is_some_and(|name| !weak(name)) {
                        return left;
                    }
                    self.infer(&node["right"], 0).or(left)
                }
                "And" => self
                    .infer(&node["right"], 0)
                    .or_else(|| self.infer(&node["left"], 0)),
                "Concat" => fixed("str"),
                op if op.starts_with("Compare") => fixed("flag"),
                _ => fixed("n"),
            },
            "AstExprUnary" => fixed(if text(node, "op") == "Not" {
                "flag"
            } else {
                "n"
            }),
            "AstExprConstantBool" => fixed("flag"),
            "AstExprConstantString" => fixed("str"),
            "AstExprConstantNumber" => fixed("n"),
            "AstExprGroup" => self.infer(&node["expr"], index),
            _ => None,
        }
    }

    fn infer_call(&self, node: &Node, index: usize) -> Option<String> {
        let (function, arguments) = (&node["func"], list(node, "args"));
        let path = dotted(function);
        let path = path.as_deref();
        if matches!(path, Some("pcall" | "xpcall")) {
            return Some(if index == 0 { "ok" } else { "result" }.to_owned());
        }
        if index > 0 {
            return None;
        }
        if let Some(name) = hooked(function, &arguments) {
            return Some(name);
        }
        if self.refine && tag(function) == "AstExprLocal" {
            let name = text(&function["local"], "name");
            if !GENERIC.is_match(name) {
                if matches!(name, "get" | "getData" | "load") {
                    return Some("value".to_owned());
                }
                if let Some(rest) = HELPER.captures(name) {
                    return Some(lower_first(&rest[1]));
                }
            }
        }
        let first = arguments.first();
        if let (Some("require"), Some(module)) = (path, first) {
            let called = &module["func"];
            let name = if tag(module) == "AstExprIndexName" {
                Some(text(module, "index"))
            } else if tag(module) == "AstExprCall"
                && tag(called) == "AstExprIndexName"
                && matches!(text(called, "index"), "WaitForChild" | "FindFirstChild")
            {
                list(module, "args")
                    .first()
                    .and_then(constant)
                    .filter(|name| identifier(name))
            } else {
                None
            };
            return Some(name.unwrap_or("module").to_owned());
        }
        // One step of a lowered generic for: {more, key, value}
        if self.refine
            && path == Some("table.pack")
            && let [step] = arguments
            && tag(step) == "AstExprCall"
            && dotted(&step["func"]).is_some_and(|name| FOR_STEP.is_match(&name))
        {
            return Some("step".to_owned());
        }
        if matches!(path, Some("Instance.new" | "Drawing.new"))
            && let Some(class) = first.and_then(word)
        {
            return camel(class);
        }
        if let Some(path) = path
            && let Some(name) = path
                .split_once('.')
                .and_then(|(base, _)| datatype(base))
                .or_else(|| global_result(path))
        {
            return Some(name.to_owned());
        }
        match tag(function) {
            "AstExprIndexName" if text(function, "op") == ":" => {
                return method_name(text(function, "index"), first).or_else(|| argument_name(node));
            }
            "AstExprCall" if dotted(&function["func"]).as_deref() == Some("loadstring") => {
                return Some("lib".to_owned());
            }
            "AstExprLocal" => {
                // createButton(page, "Save Position", 8) -> savePosition
                if let Some(name) = argument_name(node) {
                    return Some(name);
                }
                // "Skeleton: ON" -> skeleton, but not an option string ("s", "slanf")
                let value = arguments.iter().find_map(constant)?;
                let caption = STATE_SUFFIX.replace(value, "");
                if !CAPTION.is_match(&caption) {
                    return None;
                }
                return camel(&caption).filter(|name| !keyword(name));
            }
            _ => {}
        }
        argument_name(node)
    }

    fn base_name(&mut self, id: usize) -> String {
        if !self.refine {
            return self.evidence_name(id);
        }
        if let Some(role) = self.infos[id].role
            && self.infos[id].hints.len() <= 1
        {
            return role.to_owned();
        }
        let name = self.evidence_name(id);
        if weak(&name) || matches!(name.as_str(), "arg" | "v" | "list" | "clone") {
            let info = &self.infos[id];
            if let Some(better) = use_name(info) {
                return better.to_owned();
            }
            // { unique = v } / t.unique = v: the one field it is stored under.
            if info.hints.len() <= 1
                && let [field] = info.stored[..]
                && let Some(stored) = camel(field)
                && !keyword(&stored)
                && stored.len() >= 2
                && !GENERIC.is_match(&stored)
            {
                return stored;
            }
        }
        name
    }

    fn evidence_name(&mut self, id: usize) -> String {
        let info = &self.infos[id];
        match &info.hint {
            Some(Hint::Element(source)) => {
                let source = match source {
                    Some(Source::Local(key)) => self
                        .index
                        .get(key)
                        .and_then(|&id| self.infos[id].new.as_deref()),
                    Some(Source::Name(name)) => name.as_deref(),
                    None => None,
                };
                return source
                    .and_then(singular)
                    .unwrap_or_else(|| info.fallback.unwrap_or("v").to_owned());
            }
            Some(Hint::Name(name)) => {
                return if name == "arg" {
                    info.described()
                } else {
                    None
                }
                .unwrap_or_else(|| name.clone());
            }
            None => {}
        }
        let hints = info.hints.clone();
        for &(node, index) in &hints {
            // A global only names a copy of it, not a variable that starts so.
            if tag(node) == "AstExprGlobal" && hints.len() > 1 {
                continue;
            }
            if let Some(name) = self.infer(node, index).filter(|name| !name.is_empty()) {
                let info = &self.infos[id];
                if name == "tbl" && info.dispatch {
                    return "handlers".to_owned();
                }
                return if weak(&name) { info.described() } else { None }.unwrap_or(name);
            }
        }
        self.infos[id]
            .label
            .clone()
            .flatten()
            .unwrap_or_else(|| "v".to_owned())
    }

    // ---- evidence from the whole program (second pass)

    fn name_parameters(&mut self, arguments: &[Node], names: &[&str]) {
        for (argument, name) in arguments.iter().zip(names) {
            if let Some(&id) = self.index.get(location(argument))
                && self.infos[id].unnamed()
                && self.generated(self.infos[id].name)
            {
                self.infos[id].hint = Some(Hint::Name((*name).to_owned()));
            }
        }
    }

    fn name_argument(&mut self, function: &Node, at: usize, name: &str) {
        if let Some(argument) = list(function, "args").get(at) {
            self.name_parameters(from_ref(argument), &[name]);
        }
    }

    fn store(&mut self, value: &Node, key: &'a str) {
        if identifier(key)
            && let Some(info) = self.info(value)
            && !info.stored.contains(&key)
        {
            info.stored.push(key);
        }
    }

    fn usage_facts(&mut self) {
        // The first rule to name a parameter wins, so the order is fixed:
        // last child first, as a stack visits them.
        let mut nodes = Vec::new();
        let mut stack = vec![self.root];
        while let Some(node) = stack.pop() {
            match node {
                Node::Array(values) => stack.extend(values),
                Node::Object(fields) => {
                    nodes.push(node);
                    stack.extend(
                        fields
                            .values()
                            .filter(|value| value.is_object() || value.is_array()),
                    );
                }
                _ => {}
            }
        }

        let mut order = Vec::new();
        let mut functions: HashMap<&str, Vec<&'a Node>> = HashMap::new();
        let mut calls: HashMap<&str, Vec<&'a [Node]>> = HashMap::new();
        for &node in &nodes {
            let (key, function) = match tag(node) {
                "AstStatLocalFunction" => (location(&node["name"]), &node["func"]),
                "AstStatLocal" => match (list(node, "vars"), list(node, "values")) {
                    ([variable], [value, ..]) if tag(value) == "AstExprFunction" => {
                        (location(variable), value)
                    }
                    _ => continue,
                },
                "AstExprCall" => {
                    if let Some(key) = declared(&node["func"]) {
                        calls.entry(key).or_default().push(list(node, "args"));
                    }
                    continue;
                }
                _ => continue,
            };
            let known = functions.entry(key).or_default();
            if known.is_empty() {
                order.push(key);
            }
            known.push(function);
        }
        for key in order {
            if let ([function], Some(sites)) = (&functions[key][..], calls.get(key)) {
                self.call_sites(key, function, sites);
            }
        }
        for &node in &nodes {
            self.node_facts(node);
        }
        self.parameter_roles(&nodes);
    }

    /// f(arg.pet_unique) everywhere -> f's parameter is petUnique.
    fn call_sites(&mut self, key: &str, function: &Node, sites: &[&[Node]]) {
        fn passed(node: &Node) -> Option<String> {
            match tag(node) {
                "AstExprLocal" => {
                    let name = text(&node["local"], "name");
                    (name != "self" && !GENERIC.is_match(name)).then(|| name.to_owned())
                }
                "AstExprIndexName" => camel(text(node, "index")),
                _ => None,
            }
        }
        for i in 0..list(function, "args").len() {
            let mut names = sites.iter().map(|site| site.get(i).and_then(passed));
            if let Some(name) = names.next().flatten()
                && names.all(|other| other.as_ref() == Some(&name))
            {
                self.name_argument(function, i, &name);
            } else if sites
                .iter()
                .all(|site| site.get(i).and_then(constant).is_some())
            {
                self.name_argument(function, i, "key");
            }
        }
        let Some(&id) = self.index.get(key) else {
            return;
        };
        let name = self.infos[id].name;
        // update("inventory", function(inventory) ... end) at every call
        if self.generated(name)
            && sites.len() >= 2
            && sites.iter().all(|site| {
                matches!(site, [key, callback]
                    if constant(key).is_some() && tag(callback) == "AstExprFunction")
            })
        {
            self.infos[id].hint = Some(Hint::Name("modifyData".to_owned()));
        }
        // addPetCharWrapper(petCharWrapper)
        if let Some(rest) = MUTATOR.captures(name)
            && list(function, "args").len() == 1
        {
            self.name_argument(function, 0, &lower_first(&rest[1]));
        }
    }

    fn node_facts(&mut self, node: &'a Node) {
        match tag(node) {
            "AstStatAssign" => {
                for (target, value) in list(node, "vars").iter().zip(list(node, "values")) {
                    if tag(target) == "AstExprIndexName" {
                        let field = text(target, "index");
                        // X.get = function(key) ... end
                        if tag(value) == "AstExprFunction"
                            && matches!(field, "get" | "Get" | "load" | "Load")
                            && list(value, "args").len() == 1
                        {
                            self.name_argument(value, 0, "key");
                        }
                        self.store(value, field);
                    } else if tag(target) == "AstExprIndexExpr"
                        && let Some(key) = constant(&target["index"])
                    {
                        self.store(value, key);
                    }
                }
            }
            "AstExprTable" => {
                for item in list(node, "items") {
                    if text(item, "kind") == "record"
                        && let Some(key) = constant(&item["key"])
                    {
                        self.store(&item["value"], key);
                    }
                }
            }
            "AstExprCall" => self.call_facts(&node["func"], list(node, "args")),
            _ => {}
        }
    }

    fn call_facts(&mut self, function: &Node, arguments: &[Node]) {
        // update("inventory", function(inventory) ... end)
        for pair in arguments.windows(2) {
            let count = list(&pair[1], "args").len();
            if tag(&pair[1]) == "AstExprFunction"
                && matches!(count, 1 | 2)
                && let Some(key) = word(&pair[0]).and_then(camel)
            {
                self.name_argument(&pair[1], count - 1, &key);
            }
        }
        if let [subject, callback] = arguments
            && tag(callback) == "AstExprFunction"
        {
            let name = if tag(function) == "AstExprLocal" {
                text(&function["local"], "name").to_owned()
            } else {
                dotted(function).unwrap_or_default()
            };
            // findKey(petCharWrappers, function(petCharWrapper) ... end)
            if name.starts_with("find") && identifier(&name) && tag(subject) == "AstExprLocal" {
                let list_name = text(&subject["local"], "name");
                if !GENERIC.is_match(list_name)
                    && let Some(one) = singular(list_name)
                {
                    self.name_argument(callback, 0, &one);
                }
            }
            if name == "table.sort" {
                self.name_parameters(list(callback, "args"), &["a", "b"]);
            }
        }
        // tab:Toggle({ ..., Callback = function(enabled) ... end })
        if tag(function) == "AstExprIndexName"
            && let Some(name) = component_value(text(function, "index"))
            && let Some(options) = arguments
                .first()
                .filter(|first| tag(first) == "AstExprTable")
        {
            for item in list(options, "items") {
                if text(item, "kind") == "record"
                    && constant(&item["key"]) == Some("Callback")
                    && tag(&item["value"]) == "AstExprFunction"
                {
                    self.name_argument(&item["value"], 0, name);
                }
            }
        }
    }

    /// Parameters with one role: only called, only iterated, only used as a key.
    fn parameter_roles(&mut self, nodes: &[&'a Node]) {
        const CALLED: u8 = 1;
        const ITERATED: u8 = 2;
        const KEY: u8 = 4;
        const OTHER: u8 = 8;
        let mut uses: HashMap<&str, u8> = HashMap::new();
        for &parent in nodes {
            let mut record = |node: &'a Node| {
                let Some(key) = declared(node) else { return };
                let is = |other: &Node| std::ptr::eq(node, other);
                let role = match tag(parent) {
                    "AstExprCall" if is(&parent["func"]) => CALLED,
                    "AstExprCall"
                        if list(parent, "args").first().is_some_and(is)
                            && matches!(
                                dotted(&parent["func"]).as_deref(),
                                Some("pairs" | "ipairs")
                            ) =>
                    {
                        ITERATED
                    }
                    "AstExprIndexExpr" if is(&parent["index"]) => KEY,
                    "AstExprUnary" if text(parent, "op") == "Len" => ITERATED,
                    _ => OTHER,
                };
                *uses.entry(key).or_default() |= role;
            };
            let Some(fields) = parent.as_object() else {
                continue;
            };
            for value in fields.values() {
                match value {
                    Node::Array(values) => values.iter().for_each(&mut record),
                    _ => record(value),
                }
            }
        }
        for &node in nodes {
            if tag(node) != "AstExprFunction" {
                continue;
            }
            for argument in list(node, "args") {
                let name = match uses.get(location(argument)) {
                    Some(&CALLED) => "callback",
                    Some(&ITERATED) => "list",
                    Some(&KEY) => "key",
                    _ => continue,
                };
                self.name_parameters(from_ref(argument), &[name]);
            }
        }
    }

    // ---- naming

    fn assign_names(&mut self) {
        if self.refine {
            self.usage_facts();
            for key in std::mem::take(&mut self.receivers) {
                if let Some(info) = self.at(key)
                    && info.spans.len() == 1
                    && info.hints.is_empty()
                {
                    info.role = Some("self");
                }
            }
            for (key, role) in std::mem::take(&mut self.pending) {
                if let Some(info) = self.at(key)
                    && info.hints.len() <= 1
                {
                    info.role = Some(role);
                }
            }
        }
        let mut taken: HashMap<String, Vec<usize>> = HashMap::new();
        let mut order = Vec::new();
        for id in 0..self.infos.len() {
            let name = self.infos[id].name;
            let generated = self.generated(name);
            let info = &mut self.infos[id];
            if info.loop_variable
                && info.spans.len() == 1
                && (generated || matches!(name, "k" | "i" | "v"))
            {
                // A loop variable nothing reads.
                info.new = Some("_".to_owned());
            } else if generated {
                order.push(id);
            } else {
                info.new = Some(name.to_owned());
                taken.entry(name.to_owned()).or_default().push(id);
            }
        }
        // Numbered in reading order.
        order.sort_by_key(|&id| self.infos[id].spans[0].0);
        for id in order {
            let mut base = self.base_name(id);
            let receiver = self.infos[id].role == Some("self");
            let globals = &self.globals;
            let reserved = |name: &str| {
                !(receiver && name == "self") && (keyword(name) || globals.contains(name))
            };
            if !identifier(&base) || reserved(&base) {
                base.push('_');
                if !identifier(&base) {
                    base = "v".to_owned();
                }
            }
            let mut name = base.clone();
            let mut number = 1;
            while reserved(&name) || !self.fits(&name, id, &taken) {
                number += 1;
                name = format!("{base}{number}");
            }
            taken.entry(name.clone()).or_default().push(id);
            self.infos[id].new = Some(name);
        }
    }

    /// No other local of this name has a scope overlapping this one's.
    fn fits(&self, name: &str, id: usize, taken: &HashMap<String, Vec<usize>>) -> bool {
        let info = &self.infos[id];
        let (start, end) = info.scope;
        let others = taken.get(name).map_or(&[][..], Vec::as_slice);
        // An unused self parameter may shadow a self this function never reads.
        if name == "self"
            && info.role == Some("self")
            && !others.iter().any(|&other| {
                self.infos[other].spans[1..]
                    .iter()
                    .any(|(site, _)| start < *site && *site < end)
            })
        {
            return true;
        }
        others.iter().all(|&other| {
            let (from, to) = self.infos[other].scope;
            start >= to || from >= end
        })
    }

    fn rewrite(&self, source: &str) -> String {
        let mut lines: Vec<String> = source.split('\n').map(str::to_owned).collect();
        let mut edits: HashMap<usize, Vec<(usize, usize, &str, &str)>> = HashMap::new();
        let mut total = 0;
        for info in &self.infos {
            let new = info.new.as_deref().unwrap_or(info.name);
            if new == info.name {
                continue;
            }
            total += info.spans.len();
            for &((line, start), (_, end)) in &info.spans {
                edits
                    .entry(line)
                    .or_default()
                    .push((start, end, info.name, new));
            }
        }
        let mut skipped = 0;
        for (index, mut edits) in edits {
            edits.sort_unstable_by_key(|&edit| Reverse(edit));
            for (start, end, old, new) in edits {
                match lines.get_mut(index) {
                    Some(line) if line.get(start..end) == Some(old) => {
                        line.replace_range(start..end, new);
                    }
                    _ => skipped += 1,
                }
            }
        }
        if skipped != 0 {
            progress!("[!] naming: {skipped}/{total} rename(s) skipped (source offset drift)");
        }
        lines.join("\n")
    }
}

/// What a callback does to the list it gets, if anything.
fn mutation(body: &Node) -> Option<&'static str> {
    let calls = |name: &str| {
        any(body, &mut |node| {
            tag(node) == "AstExprCall" && dotted(&node["func"]).as_deref() == Some(name)
        })
    };
    if calls("table.remove") {
        return Some("remove");
    }
    let appends = calls("table.insert")
        || any(body, &mut |node| {
            tag(node) == "AstStatAssign"
                && list(node, "vars").iter().any(|target| {
                    tag(target) == "AstExprIndexExpr" && tag(&target["index"]) == "AstExprBinary"
                })
        });
    appends.then_some("add")
}

/// What a hook gives back: the old function, named after what it replaced.
/// A local copy of the hook keeps the name of the global with a `_` added.
fn hooked(function: &Node, arguments: &[Node]) -> Option<String> {
    let callee = match tag(function) {
        "AstExprGlobal" => text(function, "global"),
        "AstExprLocal" => text(&function["local"], "name"),
        _ => return None,
    };
    let target = match callee.trim_end_matches('_') {
        // hookmetamethod(game, "__namecall", f) -> oldNamecall
        "hookmetamethod" => arguments
            .get(1)
            .and_then(word)
            .map(|method| method.trim_start_matches('_').to_owned()),
        // hookfunction(math.random, f) -> oldRandom
        "hookfunction" | "replaceclosure" => arguments
            .first()
            .and_then(dotted)
            .map(|path| path.rsplit('.').next().unwrap_or_default().to_owned()),
        _ => return None,
    };
    let named = target.and_then(|target| camel(&format!("old {target}")));
    Some(named.unwrap_or_else(|| "old".to_owned()))
}

/// The result of x:Method(first, ...).
fn method_name(method: &str, first: Option<&Node>) -> Option<String> {
    let argument = first.and_then(word);
    match (method, argument) {
        ("GetService", Some(name)) if identifier(name) && !name.starts_with('_') => {
            return Some(name.to_owned());
        }
        (
            "FindFirstChild"
            | "WaitForChild"
            | "FindFirstChildOfClass"
            | "FindFirstChildWhichIsA"
            | "FindFirstAncestor"
            | "FindFirstAncestorOfClass"
            | "FindFirstAncestorWhichIsA",
            Some(name),
        ) => return camel(name),
        ("IsA", Some(class)) => return camel(&format!("is {class}")),
        _ => {}
    }
    if let Some(name) = method_result(method) {
        return Some(name.to_owned());
    }
    if let Some(kind) = component(method) {
        return Some(component_name(kind, first));
    }
    // CreateWindow -> window, AddButton -> button
    camel(&BUILDER.captures(method)?[1])
}

/// A UI component by its short title, else by its type.
fn component_name(kind: &str, options: Option<&Node>) -> String {
    if let Some(title) = options.and_then(|table| string_field(table, &["Title", "Name", "Text"])) {
        let base = TITLE_NOTE.replace(title, "");
        let words: Vec<_> = TITLE_WORD
            .find_iter(&base)
            .take(3)
            .map(|word| word.as_str())
            .collect();
        if !words.is_empty()
            && words.iter().map(|word| word.len()).sum::<usize>() <= 24
            && let Some(name) = camel(&format!("{} {kind}", words.join(" ")))
            && !keyword(&name)
        {
            return name;
        }
    }
    kind.to_owned()
}

/// A name from the members read, written or called on the local.
fn use_name(info: &Info<'_>) -> Option<&'static str> {
    if info
        .hints
        .iter()
        .all(|(node, _)| tag(node) == "AstExprConstantBool")
    {
        let set = |signal, value| info.flags.contains(&(signal, value));
        if set("MouseEnter", true) && set("MouseLeave", false) {
            return Some("hovering");
        }
        if set("InputBegan", true) && set("InputEnded", false) {
            return Some("dragging");
        }
    }
    // Assigned again later: one VM register reused for unrelated values.
    if info.hints.len() > 1 {
        return None;
    }
    let fields = &info.fields;
    let has = |names: &[&str]| names.iter().any(|name| fields.contains(name));
    if has(&["UserInputType", "KeyCode", "UserInputState"]) {
        return Some("input");
    }
    if has(&[
        "MouseButton1Click",
        "MouseButton1Down",
        "Activated",
        "AutoButtonColor",
    ]) {
        return Some("button");
    }
    if has(GUI_MEMBERS) {
        return Some("guiObject");
    }
    if has(&[
        "Character",
        "UserId",
        "DisplayName",
        "Backpack",
        "PlayerGui",
    ]) {
        return Some("player");
    }
    if has(&[
        "Health",
        "MaxHealth",
        "WalkSpeed",
        "JumpPower",
        "MoveDirection",
    ]) {
        return Some("humanoid");
    }
    if info.methods >= 2 {
        return Some("object");
    }
    let only = |test: &dyn Fn(&str) -> bool| fields.iter().all(|name| test(name));
    if has(OPTION_FIELDS)
        && only(&|name| {
            OPTION_FIELDS.contains(&name) || matches!(name, "Name" | "Text" | "Type" | "Flag")
        })
    {
        return Some("options");
    }
    if has(&["Disconnect"]) && only(&|name| matches!(name, "Disconnect" | "Connected")) {
        return Some("connection");
    }
    if info.list {
        return Some("list");
    }
    info.counter.then_some("count")
}

fn for_hints(node: &Node, list_order: bool) -> Vec<Hint<'_>> {
    let count = list(node, "vars").len();
    let call = list(node, "values")
        .first()
        .filter(|first| tag(first) == "AstExprCall");
    let matches = call.is_some_and(|call| {
        tag(&call["func"]) == "AstExprIndexName" && text(&call["func"], "index") == "gmatch"
    });
    let source = call
        .and_then(|call| list(call, "args").first())
        .and_then(|value| match tag(value) {
            "AstExprLocal" => declared(value).map(Source::Local),
            "AstExprCall" if tag(&value["func"]) == "AstExprIndexName" => Some(Source::Name(
                method_result(text(&value["func"], "index")).map(str::to_owned),
            )),
            // pairs(data.Lines) -> line
            "AstExprIndexName" => Some(Source::Name(camel(text(value, "index")))),
            _ => None,
        });
    (1..=count)
        .map(|i| match i {
            1 if matches => Hint::Name("match".to_owned()),
            _ if matches => Hint::Name(format!("match{i}")),
            1 => Hint::Name(if list_order { "i" } else { "k" }.to_owned()),
            2 => Hint::Element(source.clone()),
            _ => Hint::Name(format!("v{i}")),
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn builds_luau_names_from_labels() {
        for (source, expected) in [
            ("UICorner", "uiCorner"),
            ("Humanoid Root", "humanoidRoot"),
            ("TARGET_BRAINROTS", "targetBrainrots"),
            ("FOV Circle", "fovCircle"),
            ("ID", "id"),
            ("2D Box", "n2dBox"),
            ("pet_unique", "petUnique"),
        ] {
            assert_eq!(camel(source).as_deref(), Some(expected), "{source}");
        }
        assert_eq!(camel(" - "), None);
        assert_eq!(singular("properties").as_deref(), Some("property"));
        assert_eq!(singular("class"), None);
    }
}
