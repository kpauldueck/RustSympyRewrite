//! `sympy.parsing.mathematica`: `parse_mathematica` (tokens, then nested
//! lists as Mathematica's `FullForm`, then SymPy) and the older
//! `mathematica`, which rewrites the text into Python.
//!
//! The nested lists are Python lists of `str` and lists; they are [`Tok`]s
//! here. The operators and functions are tables read off SymPy
//! (`generated_mathematica.rs`).

use std::cell::RefCell;
use std::rc::Rc;

use crate::ctx::warn_deprecated;
use crate::error::{ErrorKind, catch_kind, not_ported, raise};
use crate::numbers::s;
use crate::parsing::ast::Kind;
use crate::parsing::dispatch;
use crate::parsing::eval::{self, Args, call, call_global, compare_op, type_error, type_name};
use crate::parsing::instance::{Inst, int};
use crate::parsing::protocol::{ObjectArea, dict_get, dict_set};
use crate::parsing::pydict::PyDict;
use crate::parsing::pyobj::Obj;
use crate::parsing::pyrepr::{isspace, strip};

use super::generated_mathematica::{
    ARGS_PATTERN_TEMPLATE, CORRESPONDENCES, NODES, PRECEDENCE, TOKENIZER, TOKENS,
};
use super::pattern;

const PARSER: &str = "sympy.parsing.mathematica.MathematicaParser";

pub(crate) static OBJECTS: ObjectArea = ObjectArea {
    prefix: "sympy.parsing.mathematica.",
    method,
    class_method,
    class_value,
    function,
    ..ObjectArea::NONE
};

/// `PREFIX`, `INFIX` and `POSTFIX`.
#[derive(Clone, Copy, PartialEq)]
pub(super) enum Fix {
    Prefix,
    Infix,
    Postfix,
}

/// `FLAT`, `RIGHT` and `LEFT`.
#[derive(Clone, Copy, PartialEq)]
pub(super) enum Group {
    Flat,
    Right,
    Left,
}

/// Operators of one precedence.
pub(super) struct Row {
    pub fix: Fix,
    pub group: Option<Group>,
    pub ops: &'static [(&'static str, Option<&'static str>)],
}

/// A token, or an expression as nested lists.
#[derive(Clone, PartialEq)]
enum Tok {
    S(String),
    L(Vec<Tok>),
    /// Another object that a caller put there, or a function of the operator
    /// table that `a @@@ b @@@ c` leaves behind.
    O(Rc<Other>),
}

struct Other(Obj);

impl PartialEq for Other {
    fn eq(&self, other: &Other) -> bool {
        eval::py_eq(&self.0, &other.0)
    }
}

fn st(s: &str) -> Tok {
    Tok::S(s.to_string())
}

fn node(head: &str, args: Vec<Tok>) -> Tok {
    let mut v = vec![st(head)];
    v.extend(args);
    Tok::L(v)
}

fn syntax_error(msg: &str) -> ! {
    raise(ErrorKind::SyntaxError, msg)
}

fn index_error() -> ! {
    raise(ErrorKind::IndexError, "list index out of range")
}

fn value_error(msg: String) -> ! {
    raise(ErrorKind::ValueError, msg)
}

impl Tok {
    fn of(o: &Obj) -> Tok {
        match o {
            Obj::Str(s) => st(s),
            Obj::List(l) => Tok::L(l.borrow().iter().map(Tok::of).collect()),
            o => Tok::O(Rc::new(Other(o.clone()))),
        }
    }

    fn obj(&self) -> Obj {
        match self {
            Tok::S(s) => Obj::str(s),
            Tok::L(v) => Obj::list(v.iter().map(Tok::obj).collect()),
            Tok::O(o) => o.0.clone(),
        }
    }

    fn is(&self, s: &str) -> bool {
        matches!(self, Tok::S(t) if t == s)
    }

    /// Whether it is a `str` of these.
    fn among(&self, items: &[&str]) -> bool {
        items.iter().any(|s| self.is(s))
    }

    fn is_empty(&self) -> bool {
        match self {
            Tok::S(s) => s.is_empty(),
            Tok::L(v) => v.is_empty(),
            Tok::O(_) => type_error("object has no len()"),
        }
    }

    /// `t[0]`
    fn first(&self) -> Tok {
        match self {
            Tok::S(s) => s.chars().next().map(|c| st(&c.to_string())),
            Tok::L(v) => v.first().cloned(),
            Tok::O(_) => type_error("object is not subscriptable"),
        }
        .unwrap_or_else(|| index_error())
    }

    /// `t[-1]`
    fn last(&self) -> Tok {
        match self {
            Tok::S(s) => s.chars().next_back().map(|c| st(&c.to_string())),
            Tok::L(v) => v.last().cloned(),
            Tok::O(_) => type_error("object is not subscriptable"),
        }
        .unwrap_or_else(|| index_error())
    }

    /// `*t`
    fn items(&self) -> Vec<Tok> {
        match self {
            Tok::S(s) => s.chars().map(|c| st(&c.to_string())).collect(),
            Tok::L(v) => v.clone(),
            Tok::O(_) => type_error("Value after * must be an iterable"),
        }
    }

    /// The list this must be (what is appended to).
    fn list(&mut self) -> &mut Vec<Tok> {
        match self {
            Tok::L(v) => v,
            _ => raise(
                ErrorKind::AttributeError,
                "object has no attribute 'append'",
            ),
        }
    }
}

// ---------------------------------------------------------------------------
// tokens

/// The length of what `_literal` matches at the start of `s`.
fn literal(s: &str) -> usize {
    if s.starts_with(|c: char| c.is_ascii_alphabetic()) {
        s.find(|c: char| !c.is_ascii_alphanumeric())
            .unwrap_or(s.len())
    } else {
        0
    }
}

/// The length of what `_number` matches at the start of `s`.
fn number(s: &str) -> usize {
    let digits = |s: &str| s.find(|c: char| !c.is_ascii_digit()).unwrap_or(s.len());
    let whole = digits(s);
    match s[whole..].strip_prefix('.') {
        Some(rest) if whole > 0 || digits(rest) > 0 => whole + 1 + digits(rest),
        _ => whole,
    }
}

/// `tokenizer.findall(s)`
fn find_all(s: &str) -> Vec<Tok> {
    let mut out = Vec::new();
    let mut rest = s;
    while !rest.is_empty() {
        let n = match literal(rest) {
            0 => match number(rest) {
                0 => TOKENS
                    .iter()
                    .find(|t| rest.starts_with(**t))
                    .map_or(0, |t| t.len()),
                n => n,
            },
            n => n,
        };
        if n > 0 {
            out.push(st(&rest[..n]));
            rest = &rest[n..];
        } else {
            let c = rest.chars().next().expect("not empty");
            rest = &rest[c.len_utf8()..];
        }
    }
    out
}

/// `_from_mathematica_to_tokens(code)`
fn to_tokens(code: &str) -> Vec<Tok> {
    // Find strings:
    let mut splits: Vec<Tok> = Vec::new();
    let mut code = code;
    loop {
        let Some(start) = code.find('"') else {
            if !code.is_empty() {
                splits.push(st(code));
            }
            break;
        };
        let rest = &code[start + 1..];
        let end = rest
            .match_indices('"')
            .map(|(i, _)| i)
            .find(|&i| !rest[..i].ends_with('\\'))
            .unwrap_or_else(|| syntax_error("mismatch in string \"  \" expression"));
        if start > 0 {
            splits.push(st(&code[..start]));
        }
        splits.push(node("_Str", vec![st(&rest[..end].replace("\\\"", "\""))]));
        code = &rest[end + 1..];
    }

    // Remove comments, and tokenize:
    let mut tokens = Vec::new();
    for split in splits {
        let Tok::S(mut split) = split else {
            tokens.push(split);
            continue;
        };
        while let Some(start) = split.find("(*") {
            match split.find("*)") {
                Some(end) if end >= start => {
                    // (as in SymPy, "(*)" is a whole comment)
                    split = format!("{}{}", &split[..start], &split[end + 2..]);
                }
                _ => syntax_error("mismatch in comment (*  *) code"),
            }
        }
        tokens.push(Tok::S(split));
    }
    // (a syntax error in a later comment comes before any token)
    let mut tokens: Vec<Tok> = tokens
        .into_iter()
        .flat_map(|t| match t {
            Tok::S(s) if s.is_ascii() => find_all(&s),
            t => vec![t],
        })
        .collect();

    // Remove newlines at the beginning and at the end
    let start = tokens.iter().take_while(|t| t.is("\n")).count();
    tokens.drain(..start);
    while tokens.last().is_some_and(|t| t.is("\n")) {
        tokens.pop();
    }
    tokens
}

// ---------------------------------------------------------------------------
// FullForm lists

/// `_is_op(token)`
fn is_op(token: &Tok) -> bool {
    match token {
        Tok::L(_) => false,
        Tok::S(s) => literal(s) == 0 && number(s.strip_prefix('-').unwrap_or(s)) == 0,
        Tok::O(_) => type_error("expected string or bytes-like object"),
    }
}

/// `_is_valid_star1(token)`
fn is_valid_star1(token: &Tok) -> bool {
    token.among(&[")", "}"]) || !is_op(token)
}

/// `_is_valid_star2(token)`
fn is_valid_star2(token: &Tok) -> bool {
    token.among(&["(", "{"]) || !is_op(token)
}

/// `_get_neg(x)`
fn get_neg(x: Tok) -> Tok {
    match x {
        Tok::S(s) if number(&s) > 0 => Tok::S(format!("-{s}")),
        x => node("Times", vec![st("-1"), x]),
    }
}

/// `_get_inv(x)`
fn get_inv(x: Tok) -> Tok {
    node("Power", vec![x, st("-1")])
}

/// `_check_op_compatible(op1, op2)`
fn check_op_compatible(op1: &Tok, op2: &str) -> bool {
    const KINDS: [[&str; 2]; 2] = [["*", "/"], ["+", "-"]];
    if op1.is(op2) {
        return true;
    }
    if matches!(op1, Tok::L(_)) {
        // `op1 in {"*", "/"}`
        type_error("unhashable type: 'list'");
    }
    KINDS.iter().any(|k| op1.among(k) && k.contains(&op2))
}

const ENCLOSURE_OPEN: [&str; 4] = ["(", "[", "[[", "{"];
const ENCLOSURE_CLOSE: [&str; 4] = [")", "]", "]]", "}"];

/// `_from_tokens_to_fullformlist(tokens)`, which may change the tokens.
fn to_fullformlist(tokens: &mut Vec<Tok>) -> Tok {
    fn from_end<T>(v: &[T], i: usize) -> &T {
        v.len()
            .checked_sub(i)
            .map_or_else(|| index_error(), |i| &v[i])
    }
    let unmatched = || syntax_error("unmatched enclosure");
    let mut stack: Vec<Tok> = vec![Tok::L(vec![])];
    let mut open_seq: Vec<String> = Vec::new();
    let mut pointer = 0;
    while pointer < tokens.len() {
        let token = tokens[pointer].clone();
        if token.among(&ENCLOSURE_OPEN) {
            from_end(&stack, 1);
            let Tok::S(t) = &token else { unreachable!() };
            open_seq.push(t.clone());
            stack.last_mut().expect("looked at").list().push(token);
            stack.push(Tok::L(vec![]));
        } else if token.is(",") {
            if from_end(&stack, 1).is_empty()
                && from_end(&stack, 2).last().is(from_end(&open_seq, 1))
            {
                syntax_error("an enclosure cannot be followed by comma ,");
            }
            let top = std::mem::take(stack.last_mut().expect("looked at").list());
            *stack.last_mut().expect("looked at") = parse_after_braces(top, false);
            stack.push(Tok::L(vec![]));
        } else if let Some(ind) = ENCLOSURE_CLOSE.iter().position(|t| token.is(t)) {
            if ENCLOSURE_OPEN[ind] != from_end(&open_seq, 1) {
                if token.is("]]") && from_end(&open_seq, 1) == "[" {
                    let before = from_end(&open_seq, 2);
                    if before == "[" {
                        tokens.insert(pointer + 1, st("]"));
                    } else if before == "[[" {
                        match tokens.get(pointer + 1) {
                            None => index_error(),
                            Some(t) if t.is("]") => tokens[pointer + 1] = st("]]"),
                            Some(t) if t.is("]]") => tokens.insert(pointer + 2, st("]")),
                            Some(_) => unmatched(),
                        }
                    }
                } else {
                    unmatched();
                }
            }
            if from_end(&stack, 1).is_empty() && from_end(&stack, 2).last().is("(") {
                syntax_error("( ) not valid syntax");
            }
            let top = std::mem::take(stack.last_mut().expect("looked at").list());
            *stack.last_mut().expect("looked at") = parse_after_braces(top, true);
            let open = from_end(&open_seq, 1).clone();
            let mut new_stack_element = Vec::new();
            while !from_end(&stack, 1).last().is(&open) {
                new_stack_element.extend(stack.pop());
            }
            new_stack_element.reverse();
            if open == "(" && new_stack_element.len() != 1 {
                syntax_error("( must be followed by one expression");
            }
            stack
                .last_mut()
                .expect("looked at")
                .list()
                .push(Tok::L(new_stack_element));
            open_seq.pop();
        } else {
            from_end(&stack, 1);
            stack.last_mut().expect("looked at").list().push(token);
        }
        pointer += 1;
    }
    if stack.len() != 1 {
        raise(
            ErrorKind::RuntimeError,
            "Stack should have only one element",
        );
    }
    match stack.remove(0) {
        Tok::L(v) => parse_after_braces(v, false),
        _ => not_ported("MathematicaParser: a stack without a list"),
    }
}

/// `_util_remove_newlines(lines, tokens, inside_enclosure)`
fn remove_newlines(lines: &mut Vec<Tok>, tokens: &mut Vec<Tok>, inside_enclosure: bool) {
    let mut pointer = 0;
    while pointer < tokens.len() {
        if !tokens[pointer].is("\n") {
            pointer += 1;
            continue;
        }
        if inside_enclosure || pointer == 0 {
            // Ignore newlines inside enclosures
            tokens.remove(pointer);
            continue;
        }
        let prev_expr = if pointer > 1 {
            let before = tokens[..pointer].to_vec();
            match catch_kind(ErrorKind::SyntaxError, || {
                parse_after_braces(before.clone(), inside_enclosure)
            }) {
                Some(e) => e,
                None => {
                    tokens.remove(pointer);
                    continue;
                }
            }
        } else {
            tokens[0].clone()
        };
        if !prev_expr.is_empty() && prev_expr.first().is("CompoundExpression") {
            lines.extend(prev_expr.items().into_iter().skip(1));
        } else {
            lines.push(prev_expr);
        }
        tokens.drain(..pointer);
        pointer = 0;
    }
}

/// `_util_add_missing_asterisks(tokens)`
fn add_missing_asterisks(tokens: &mut Vec<Tok>) {
    let mut pointer = 0;
    while pointer < tokens.len() {
        if pointer > 0 && is_valid_star1(&tokens[pointer - 1]) && is_valid_star2(&tokens[pointer]) {
            if tokens[pointer].is("(") {
                // ( has already been processed by now, replace:
                tokens[pointer] = st("*");
                let next = tokens.get(pointer + 1).unwrap_or_else(|| index_error());
                tokens[pointer + 1] = next.first();
            } else {
                tokens.insert(pointer, st("*"));
                pointer += 1;
            }
        }
        pointer += 1;
    }
}

/// `_missing_arguments_default[token]()`
fn missing_argument(token: &str) -> Tok {
    match token {
        "#" => node("Slot", vec![st("1")]),
        "##" => node("SlotSequence", vec![st("1")]),
        _ => raise(ErrorKind::KeyError, format!("'{token}'")),
    }
}

/// The lambdas of `_mathematica_op_precedence`, called with what the
/// operator stands between.
fn operator(fix: Fix, token: &str, mut args: Vec<Tok>) -> Tok {
    let blank = |name: &str, x: Tok| node("Pattern", vec![x, node(name, vec![])]);
    let last = args.pop().expect("an operand");
    let first = args.pop();
    match (fix, token, first) {
        (Fix::Postfix, ";", None) => match last {
            Tok::L(mut v) if v.first().is_some_and(|h| h.is("CompoundExpression")) => {
                v.push(st("Null"));
                Tok::L(v)
            }
            x => node("CompoundExpression", vec![x, st("Null")]),
        },
        (Fix::Postfix, "_", None) => blank("Blank", last),
        (Fix::Postfix, "_.", None) => node("Optional", vec![blank("Blank", last)]),
        (Fix::Postfix, "__", None) => blank("BlankSequence", last),
        (Fix::Postfix, "___", None) => blank("BlankNullSequence", last),
        (Fix::Prefix, "-", None) => get_neg(last),
        (Fix::Prefix, "+", None) => last,
        (Fix::Prefix, "{", None) => node("List", last.items()),
        (Fix::Prefix, "(", None) => last.first(),
        (Fix::Infix, "//", Some(x)) => Tok::L(vec![x, last]),
        (Fix::Infix, "@@@", Some(x)) => node("Apply", vec![x, last, node("List", vec![st("1")])]),
        (Fix::Infix, "[", Some(x)) => {
            let mut v = vec![x];
            v.extend(last.items());
            Tok::L(v)
        }
        (Fix::Infix, "[[", Some(x)) => {
            let mut v = vec![x];
            v.extend(last.items());
            node("Part", v)
        }
        (Fix::Infix, "_", Some(x)) => node("Pattern", vec![x, node("Blank", vec![last])]),
        _ => not_ported(format!("the Mathematica operator {token}")),
    }
}

/// `_parse_after_braces(tokens, inside_enclosure)`
fn parse_after_braces(mut tokens: Vec<Tok>, inside_enclosure: bool) -> Tok {
    let mut changed = false;
    let mut lines: Vec<Tok> = Vec::new();

    remove_newlines(&mut lines, &mut tokens, inside_enclosure);

    for row in PRECEDENCE.iter().rev() {
        if row.ops.iter().any(|(t, _)| *t == "*") {
            add_missing_asterisks(&mut tokens);
        }
        let mut pointer = 0;
        while pointer < tokens.len() {
            let found = row.ops.iter().find(|(t, _)| tokens[pointer].is(t));
            let Some(&(token, op_name)) = found else {
                pointer += 1;
                continue;
            };
            if matches!(token, "+" | "-")
                && row.fix == Fix::Prefix
                && pointer > 0
                && !is_op(&tokens[pointer - 1])
            {
                // Make sure that PREFIX + - don't match expressions like a + b
                // or a - b, the INFIX + - are supposed to match that expression:
                pointer += 1;
                continue;
            }
            if row.fix == Fix::Infix
                && (pointer == 0
                    || pointer == tokens.len() - 1
                    || is_op(&tokens[pointer - 1])
                    || is_op(&tokens[pointer + 1]))
            {
                pointer += 1;
                continue;
            }
            changed = true;
            // What Python builds in `node`, after the operator's name.
            let mut args: Vec<Tok> = Vec::new();
            match row.fix {
                Fix::Infix => {
                    let arg1 = tokens.remove(pointer - 1);
                    let mut arg2 = tokens.remove(pointer);
                    if token == "/" {
                        arg2 = get_inv(arg2);
                    } else if token == "-" {
                        arg2 = get_neg(arg2);
                    }
                    pointer -= 1;
                    args.push(arg1);
                    infix(
                        row.group,
                        token,
                        op_name,
                        &mut tokens,
                        pointer,
                        arg2,
                        &mut args,
                    );
                }
                Fix::Prefix => {
                    if pointer == tokens.len() - 1 || is_op(&tokens[pointer + 1]) {
                        tokens[pointer] = missing_argument(token);
                        pointer += 1;
                        continue;
                    }
                    args.push(tokens.remove(pointer + 1));
                }
                Fix::Postfix => {
                    if pointer == 0 || is_op(&tokens[pointer - 1]) {
                        tokens[pointer] = missing_argument(token);
                        pointer += 1;
                        continue;
                    }
                    args.push(tokens.remove(pointer - 1));
                    pointer -= 1;
                }
            }
            tokens[pointer] = match op_name {
                Some(name) => node(name, args),
                None => operator(row.fix, token, args),
            };
            pointer += 1;
        }
    }
    if tokens.len() > 1 || (lines.is_empty() && tokens.is_empty()) {
        if changed {
            // Trick to deal with cases in which an operator with lower
            // precedence should be transformed before an operator of higher
            // precedence. Such as in the case of `#&[x]`.
            return parse_after_braces(tokens, inside_enclosure);
        }
        syntax_error("unable to create a single AST for the expression");
    }
    if !lines.is_empty() {
        let first = tokens.first().unwrap_or_else(|| index_error());
        if !first.is_empty() && first.first().is("CompoundExpression") {
            tokens = first.items().split_off(1);
        }
        lines.extend(tokens);
        return node("CompoundExpression", lines);
    }
    tokens.remove(0)
}

/// What an infix operator at `pointer` takes from the tokens after its
/// second operand.
fn infix(
    group: Option<Group>,
    token: &str,
    op_name: Option<&str>,
    tokens: &mut Vec<Tok>,
    pointer: usize,
    mut arg2: Tok,
    args: &mut Vec<Tok>,
) {
    let next = |tokens: &mut Vec<Tok>| {
        if tokens.len() <= pointer + 1 {
            index_error();
        }
        tokens.remove(pointer + 1)
    };
    match group {
        Some(Group::Flat) => {
            while pointer + 2 < tokens.len() && check_op_compatible(&tokens[pointer + 1], token) {
                args.push(arg2);
                let other_op = next(tokens);
                arg2 = next(tokens);
                if other_op.is("/") {
                    arg2 = get_inv(arg2);
                } else if other_op.is("-") {
                    arg2 = get_neg(arg2);
                }
            }
            args.push(arg2);
        }
        Some(Group::Right) => {
            // node_p.append([op_name, arg2]); node_p = node_p[-1]
            let mut chain = vec![arg2];
            while pointer + 2 < tokens.len() && tokens[pointer + 1].is(token) {
                next(tokens);
                chain.push(next(tokens));
            }
            let head = || match op_name {
                Some(name) => st(name),
                None => Tok::O(Rc::new(Other(dispatch::object(
                    "sympy.parsing.mathematica.<lambda>",
                    false,
                )))),
            };
            let last = chain.pop().expect("one at least");
            args.push(
                chain
                    .into_iter()
                    .rev()
                    .fold(last, |rest, x| Tok::L(vec![head(), x, rest])),
            );
        }
        Some(Group::Left) => {
            while pointer + 1 < tokens.len() && tokens[pointer + 1].is(token) {
                let first = args.remove(0);
                args.insert(
                    0,
                    match op_name {
                        Some(name) => node(name, vec![first, arg2]),
                        None => operator(Fix::Infix, token, vec![first, arg2]),
                    },
                );
                next(tokens);
                arg2 = next(tokens);
            }
            args.push(arg2);
        }
        None => args.push(arg2),
    }
}

/// `_from_fullform_to_fullformlist(wmexpr)`
fn fullform_to_list(wmexpr: &str) -> Tok {
    /// `stack[-1].append(x)`, giving its place: each number of the stack is
    /// the place of a list in the one before.
    fn append(out: &mut Tok, stack: &[usize], x: Tok) -> usize {
        let mut list = out;
        for &i in &stack[1..] {
            list = &mut list.list()[i];
        }
        list.list().push(x);
        list.list().len() - 1
    }
    let mut out = Tok::L(vec![]);
    // (the first is `out` itself)
    let mut stack: Vec<usize> = vec![0];
    let mut last_pos = 0;
    for (position, c) in wmexpr.char_indices() {
        if !matches!(c, '[' | ']' | ',') {
            continue;
        }
        let last_expr = strip(&wmexpr[last_pos..position]);
        if c == '[' || !last_expr.is_empty() {
            if stack.is_empty() {
                index_error();
            }
            let x = match c {
                '[' => Tok::L(vec![st(last_expr)]),
                _ => st(last_expr),
            };
            let at = append(&mut out, &stack, x);
            if c == '[' {
                stack.push(at);
            }
        }
        if c == ']' && stack.pop().is_none() {
            index_error();
        }
        last_pos = position + 1;
    }
    out.first()
}

// ---------------------------------------------------------------------------
// SymPy

/// `Function(name)`
fn function_named(name: &Tok) -> Obj {
    match name {
        Tok::S(_) => call_global("Function", vec![name.obj()], vec![]),
        _ => type_error("expecting a string or Symbol for name"),
    }
}

/// `converter(expr)` of `_from_fullformlist_to_fullformsympy`
fn to_fullformsympy(expr: &Tok) -> Obj {
    match expr {
        Tok::L(v) => {
            let Some((head, args)) = v.split_first() else {
                value_error("Empty list of expressions".to_string());
            };
            let args = args.iter().map(to_fullformsympy).collect();
            call(&function_named(head), args, vec![])
        }
        Tok::S(s) => Obj::Expr(crate::symbol::symbol(s)),
        Tok::O(o) => Obj::Expr(eval::sympify_strict(&o.0)),
    }
}

/// `_node_conversions[name]`
fn conversion(name: &str) -> Option<Obj> {
    let (_, path, class) = NODES.iter().find(|(k, ..)| *k == name)?;
    Some(dispatch::object(path, *class))
}

/// `recurse(expr)` of `_from_fullformlist_to_sympy`
fn to_sympy(expr: &Tok) -> Obj {
    let Tok::L(v) = expr else {
        // (the default is worked out in any case)
        let default = eval::sympify(&expr.obj());
        return match expr {
            Tok::S(s) if s == "I" => Obj::Expr(s::imaginary_unit()),
            Tok::S(s) if s == "Pi" => Obj::Expr(s::pi()),
            _ => default,
        };
    };
    let Some((first, args)) = v.split_first() else {
        index_error();
    };
    let head = match first {
        Tok::L(_) => to_sympy(first),
        Tok::S(name) => conversion(name).unwrap_or_else(|| function_named(first)),
        Tok::O(_) => function_named(first),
    };
    let args = args.iter().map(to_sympy).collect();
    call(&head, args, vec![])
}

/// `_from_fullformsympy_to_sympy(mform)`
fn fullformsympy_to_sympy(mform: Obj) -> Obj {
    let mut expr = mform;
    for (name, path, class) in &NODES {
        let q = function_named(&st(name));
        let v = dispatch::object(path, *class);
        expr = dispatch::method(&expr, "replace", vec![q, v], vec![]);
    }
    expr
}

/// `parser.parse(s)`
fn parse(parser: &Rc<Inst>, code: &str) -> Obj {
    set_tokenizer(parser);
    to_sympy(&to_fullformlist(&mut to_tokens(code)))
}

/// `_parse_Function(*args)`
fn parse_function(args: Vec<Obj>) -> Obj {
    match &args[..] {
        [arg] => {
            let slot = function_named(&st("Slot"));
            let slots = dispatch::method(arg, "atoms", vec![slot.clone()], vec![]);
            let mut numbers = dispatch::iterate(&slots).into_iter().map(|a| match a {
                Obj::Expr(a) => {
                    Obj::Expr(a.args().first().unwrap_or_else(|| index_error()).clone())
                }
                _ => unreachable!("atoms are expressions"),
            });
            // (max() of a set: any order gives the same, or an error)
            let numbers: Vec<Obj> = numbers.by_ref().collect();
            let Some(mut max) = numbers.first().cloned() else {
                value_error("max() iterable argument is empty".to_string());
            };
            for n in &numbers[1..] {
                if compare_op(Kind::Gt, n, &max).truthy() {
                    max = n.clone();
                }
            }
            let is_integer = matches!(&max, Obj::Expr(e) if e.is_Integer());
            if !is_integer {
                return call_global("Lambda", vec![Obj::tuple(vec![]), arg.clone()], vec![]);
            }
            let Obj::Expr(n) = &max else { unreachable!() };
            let variables = call_global(
                "symbols",
                vec![Obj::str(&format!("dummy0:{}", n.p()))],
                vec![(
                    "cls".to_string(),
                    dispatch::object("sympy.core.symbol.Dummy", true),
                )],
            );
            let rule = dispatch::iterate(&variables)
                .into_iter()
                .enumerate()
                .map(|(i, v)| (call(&slot, vec![int(i as i64 + 1)], vec![]), v))
                .collect();
            let body = dispatch::method(arg, "xreplace", vec![Obj::dict(rule)], vec![]);
            call_global("Lambda", vec![variables, body], vec![])
        }
        [variables, body] => call_global("Lambda", vec![variables.clone(), body.clone()], vec![]),
        _ => syntax_error("Function node expects 1 or 2 arguments"),
    }
}

/// The lambdas of `_node_conversions`.
fn node_lambda(name: &str, args: &mut Args) -> Option<Obj> {
    args.no_more_keywords();
    let mut pos = std::mem::take(&mut args.pos);
    Some(match name {
        "Log" => {
            pos.reverse();
            call_global("log", pos, vec![])
        }
        "Log2" | "Log10" => {
            if pos.len() != 1 {
                type_error("<lambda>() takes 1 positional argument");
            }
            pos.push(int(if name == "Log2" { 2 } else { 10 }));
            call_global("log", pos, vec![])
        }
        "ArcTan" if pos.len() == 2 => {
            pos.reverse();
            call_global("atan2", pos, vec![])
        }
        "ArcTan" => call_global("atan", pos, vec![]),
        "Null" => Obj::Expr(s::zero()),
        _ => return None,
    })
}

// ---------------------------------------------------------------------------
// the old parser

fn alphabetic(c: Option<char>) -> bool {
    c.is_some_and(|c| c.is_ascii_alphabetic())
}

/// `[a-zA-Z\d]`; `\d` has the other scripts' digits too.
fn alphanumeric(c: Option<char>) -> bool {
    alphabetic(c) || digit(c)
}

fn digit(c: Option<char>) -> bool {
    match c {
        Some(c) if c.is_ascii() => c.is_ascii_digit(),
        Some(c) if c.is_numeric() => not_ported("MathematicaParser: digits that are not ASCII"),
        _ => false,
    }
}

/// `(?<=\d\.)` before `chars[i]`
fn after_point(chars: &[char], i: usize) -> bool {
    i >= 2 && chars[i - 1] == '.' && digit(Some(chars[i - 2]))
}

fn before(chars: &[char], i: usize) -> Option<char> {
    i.checked_sub(1).map(|i| chars[i])
}

/// `_apply_rules(s, bef)`
fn apply_rules(s: &str, bef: &str) -> String {
    let chars: Vec<char> = s.chars().collect();
    let mut out = String::new();
    let mut i = 0;
    match bef {
        "whitespace" => {
            while i < chars.len() {
                let end = i + chars[i..].iter().take_while(|c| isspace(**c)).count();
                if end > i
                    && (alphanumeric(before(&chars, i)) || after_point(&chars, i))
                    && (alphanumeric(chars.get(end).copied())
                        || chars.get(end) == Some(&'.') && digit(chars.get(end + 1).copied()))
                {
                    out.push('*');
                    i = end;
                } else {
                    out.push(chars[i]);
                    i += 1;
                }
            }
        }
        "add*_1" => {
            for (i, c) in chars.iter().enumerate() {
                let b = before(&chars, i);
                if (matches!(b, Some(']' | ')')) || digit(b) || after_point(&chars, i))
                    && (*c == '(' || c.is_ascii_alphabetic())
                {
                    out.push('*');
                }
                out.push(*c);
            }
        }
        "add*_2" => {
            for (i, c) in chars.iter().enumerate() {
                if *c == '('
                    && alphabetic(before(&chars, i))
                    && chars.get(i + 1).is_some_and(|c| *c != '\n')
                {
                    out.push('*');
                }
                out.push(*c);
            }
        }
        "Pi" => {
            while i < chars.len() {
                if chars[i..].starts_with(&['P', 'i'])
                    && !alphabetic(before(&chars, i))
                    && chars.get(i + 2).is_some_and(|c| !c.is_ascii_alphabetic())
                {
                    out.push_str("pi");
                    i += 2;
                } else {
                    out.push(chars[i]);
                    i += 1;
                }
            }
        }
        _ => raise(ErrorKind::KeyError, format!("'{bef}'")),
    }
    out
}

/// `_replace(s, bef)`
fn replace(s: &str, bef: &str) -> String {
    let aft = match bef {
        " " => "",
        "^" => "**",
        "{" => "[",
        "}" => "]",
        _ => raise(ErrorKind::KeyError, format!("'{bef}'")),
    };
    s.replace(bef, aft)
}

/// `_check_input(s)`
fn check_input(s: &str) {
    for (open, close) in [('[', ']'), ('{', '}'), ('(', ')')] {
        if s.matches(open).count() != s.matches(close).count() {
            value_error(format!("'{s}' function form is invalid."));
        }
    }
    if s.contains('{') {
        value_error("Currently list is not supported.".to_string());
    }
}

/// `FM_PATTERN.search(s)`: where a function's name starts and ends.
fn search_function(s: &[char]) -> Option<(usize, usize)> {
    (0..s.len()).find_map(|i| {
        if alphabetic(before(s, i)) || !s[i].is_ascii_uppercase() {
            return None;
        }
        let end = i + s[i..]
            .iter()
            .take_while(|c| alphanumeric(Some(**c)))
            .count();
        (s.get(end) == Some(&'[')).then_some((i, end))
    })
}

/// `_get_args(m)`: the arguments, and where the function ends.
fn get_args(s: &[char], name_end: usize) -> (Vec<String>, usize) {
    let anc = name_end + 1;
    // stack for brackets
    let (mut square, mut curly) = (0usize, 0usize);
    let mut args = Vec::new();
    let text = |a: usize, b: usize| s[a..b].iter().collect::<String>();
    // current cursor
    let mut cur = anc;
    let mut func_end = None;
    for (i, &c) in s.iter().enumerate().skip(anc) {
        func_end = Some(i + 1);
        // extract one argument
        if c == ',' && square == 0 && curly == 0 {
            args.push(text(cur, i));
            cur = i + 1;
        }
        // handle list or matrix (for future usage)
        if c == '{' {
            curly += 1;
        } else if c == '}' {
            curly = curly.checked_sub(1).unwrap_or_else(|| index_error());
        }
        // seek corresponding ']' with skipping irrevant ones
        if c == '[' {
            square += 1;
        } else if c == ']' {
            if square == 0 {
                args.push(text(cur, i));
                break;
            }
            square -= 1;
        }
    }
    let func_end = func_end.unwrap_or_else(|| {
        raise(
            ErrorKind::UnboundLocalError,
            "cannot access local variable 'i'",
        )
    });
    (args, func_end)
}

/// `_compile_dictionary(dic)`
fn compile_dictionary(dic: &[(Obj, Obj)]) -> Vec<(Obj, Obj)> {
    let d = Rc::new(RefCell::new(PyDict::default()));
    for (fm, fs) in dic {
        let (Obj::Str(fm), Obj::Str(fs)) = (fm, fs) else {
            not_ported("MathematicaParser: translations that are no strings");
        };
        // check function form
        check_input(fm);
        check_input(fs);
        // uncover '*' hiding behind a whitespace, and remove whitespace(s)
        let fm = replace(&apply_rules(fm, "whitespace"), " ");
        let fs = replace(&apply_rules(fs, "whitespace"), " ");
        // search Mathematica function name
        let chars: Vec<char> = fm.chars().collect();
        let invalid = || value_error(format!("'{fm}' function form is invalid."));
        let (start, name_end) = search_function(&chars).unwrap_or_else(invalid);
        let (args, end) = get_args(&chars, name_end);
        // function side check. (e.g.) '2*Func[x]' is invalid.
        if start != 0 || end != chars.len() {
            invalid();
        }
        // check the last argument's 1st character
        let last = args.last().unwrap_or_else(|| index_error());
        let key_arg = if last.is_empty() {
            index_error()
        } else if last.starts_with('*') {
            Obj::str("*")
        } else {
            int(args.len() as i64)
        };
        let name: String = chars[..name_end].iter().collect();
        let key = Obj::tuple(vec![Obj::str(&name), key_arg]);
        // convert '*x' to '\\*x' for regex
        if args.iter().any(String::is_empty) {
            index_error();
        }
        let re_args: Vec<String> = args
            .iter()
            .map(|x| {
                let rest = x.strip_prefix('*');
                if !rest
                    .unwrap_or(x)
                    .chars()
                    .all(|c| c.is_ascii_alphanumeric() || c == '_')
                {
                    not_ported("MathematicaParser: a model argument that is no name");
                }
                match rest {
                    Some(rest) => format!("\\*{rest}"),
                    None => x.clone(),
                }
            })
            .collect();
        let xyz = format!("(?:({}))", re_args.join("|"));
        let pat = ARGS_PATTERN_TEMPLATE.replace("{arguments}", &xyz);
        let args = Obj::list(args.iter().map(|a| Obj::str(a)).collect());
        let entry = Obj::dict(vec![
            (Obj::str("fs"), Obj::str(&fs)),
            (Obj::str("args"), args),
            (Obj::str("pat"), pattern::verbose(&pat)),
        ]);
        dict_set(&d, &key, entry);
    }
    d.borrow().to_vec()
}

/// `parser.translations`
fn translations(parser: &Rc<Inst>) -> Rc<RefCell<PyDict>> {
    match parser.attr("translations") {
        Obj::Dict(d) => d,
        _ => not_ported("MathematicaParser: translations that are no dict"),
    }
}

/// An entry of `translations`: `fs` and `args`.
fn translation(entry: &Obj) -> (String, Vec<String>) {
    let field = |name| match entry {
        Obj::Dict(d) => dict_get(d, &Obj::str(name)),
        _ => None,
    };
    let text = |o: &Obj| match o {
        Obj::Str(s) => s.to_string(),
        _ => not_ported("MathematicaParser: a translation of another kind"),
    };
    match (field("fs"), field("args")) {
        (Some(fs), Some(args)) => (
            text(&fs),
            dispatch::iterate(&args).iter().map(text).collect(),
        ),
        _ => not_ported("MathematicaParser: a translation of another kind"),
    }
}

/// `_convert_function(s)`
fn convert_function(parser: &Rc<Inst>, s: &str) -> String {
    let known = translations(parser);
    let mut s: Vec<char> = s.chars().collect();
    let mut scanned = String::new();
    // (a translation into the function itself never ends)
    for _ in 0..10_000 {
        let Some((bgn, name_end)) = search_function(&s) else {
            scanned.extend(&s);
            return scanned;
        };
        let fm: String = s[bgn..name_end].iter().collect();
        let (args, end) = get_args(&s, name_end);
        s = convert_one_function(&known, &s, &fm, &args, bgn, end);
        scanned.extend(&s[..bgn]);
        s.drain(..bgn);
    }
    not_ported("MathematicaParser: a translation that does not end")
}

/// `_convert_one_function(s, fm, args, bgn, end)`
fn convert_one_function(
    known: &Rc<RefCell<PyDict>>,
    s: &[char],
    fm: &str,
    args: &[String],
    bgn: usize,
    end: usize,
) -> Vec<char> {
    let get = |n: Obj| dict_get(known, &Obj::tuple(vec![Obj::str(fm), n]));
    // the correspondences between model arguments and actual ones
    let mut d: Vec<(String, String)> = Vec::new();
    // (a later one of the same name wins)
    let mut set = |k: &str, v: String| match d.iter_mut().find(|(x, _)| x == k) {
        Some(slot) => slot.1 = v,
        None => d.push((k.to_string(), v)),
    };
    let (template, x_args) = if let Some(entry) = get(int(args.len() as i64)) {
        // no variable-length argument
        let (fs, x_args) = translation(&entry);
        for (x, a) in x_args.iter().zip(args) {
            set(x, a.clone());
        }
        (fs, x_args)
    } else if let Some(entry) = get(Obj::str("*")) {
        // with variable-length argument
        let (fs, x_args) = translation(&entry);
        for (i, x) in x_args.iter().enumerate() {
            if x.starts_with('*') {
                set(x, args.get(i..).unwrap_or(&[]).join(","));
                break;
            }
            set(x, args.get(i).unwrap_or_else(|| index_error()).clone());
        }
        (fs, x_args)
    } else {
        value_error(format!("'{fm}' is out of the whitelist."));
    };

    // `pat`: a model argument that no letter touches
    let template: Vec<char> = template.chars().collect();
    let mut scanned = String::new();
    // `\A` matches where the rest of the template starts
    let (mut start, mut i) = (0, 0);
    while i < template.len() {
        let found = (i == start || !alphabetic(before(&template, i)))
            .then(|| {
                x_args.iter().find(|x| {
                    let x: Vec<char> = x.chars().collect();
                    template[i..].starts_with(&x)
                        && template
                            .get(i + x.len())
                            .is_some_and(|c| !c.is_ascii_alphabetic())
                })
            })
            .flatten();
        match found {
            Some(x) => {
                let actual = d
                    .iter()
                    .find(|(k, _)| k == x)
                    .unwrap_or_else(|| raise(ErrorKind::KeyError, format!("'{x}'")));
                scanned.push_str(&actual.1);
                i += x.chars().count();
                start = i;
            }
            None => {
                scanned.push(template[i]);
                i += 1;
            }
        }
    }
    let mut out = s[..bgn].to_vec();
    out.extend(scanned.chars());
    out.extend(&s[end..]);
    out
}

/// `_parse_old(s)`
fn parse_old(parser: &Rc<Inst>, s: &str) -> String {
    check_input(s);
    let mut s = apply_rules(s, "whitespace");
    s = replace(&s, " ");
    s = apply_rules(&s, "add*_1");
    s = apply_rules(&s, "add*_2");
    s = convert_function(parser, &s);
    s = replace(&s, "^");
    apply_rules(&s, "Pi")
}

// ---------------------------------------------------------------------------
// the class and the functions

/// `MathematicaParser.__init__(additional_translations)`
fn init(parser: &Rc<Inst>, additional: Option<Obj>) {
    let table: Vec<(Obj, Obj)> = CORRESPONDENCES
        .iter()
        .map(|(k, v)| (Obj::str(k), Obj::str(v)))
        .collect();
    let own = Rc::new(RefCell::new(compile_dictionary(&table).into()));
    match additional {
        None | Some(Obj::None) => {}
        Some(Obj::Dict(d)) => {
            for (k, v) in compile_dictionary(&d.borrow()) {
                dict_set(&own, &k, v);
            }
        }
        Some(_) => value_error("The argument must be dict type".to_string()),
    }
    parser.set("translations", Obj::Dict(own));
}

/// `_get_tokenizer()` keeps the compiled pattern.
fn set_tokenizer(parser: &Rc<Inst>) {
    if parser.find("_regex_tokenizer").is_none() {
        parser.set("_regex_tokenizer", pattern::pattern(TOKENIZER));
    }
}

/// An argument that must be a string: Python would find that it has none of
/// a string's methods.
fn text(o: Option<Obj>) -> String {
    match o.expect("required") {
        Obj::Str(s) => s.to_string(),
        o => raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no string methods", type_name(&o)),
        ),
    }
}

fn method(owner: &str, name: &str, obj: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    if owner != PARSER {
        return None;
    }
    let tok = |args: &mut Args, name: &str| {
        let [t] = args.bind([name], 1);
        Tok::of(&t.expect("required"))
    };
    Some(match name {
        "__init__" => {
            let [additional] = args.bind(["additional_translations"], 0);
            init(obj, additional);
            Obj::None
        }
        "parse" => {
            let [s] = args.bind(["s"], 1);
            parse(obj, &text(s))
        }
        "_parse_old" => {
            let [s] = args.bind(["s"], 1);
            Obj::str(&parse_old(obj, &text(s)))
        }
        "_convert_function" => {
            let [s] = args.bind(["s"], 1);
            Obj::str(&convert_function(obj, &text(s)))
        }
        "_get_tokenizer" => {
            args.bind([], 0);
            set_tokenizer(obj);
            obj.attr("_regex_tokenizer")
        }
        "_from_mathematica_to_tokens" => {
            let [code] = args.bind(["code"], 1);
            let code = text(code);
            set_tokenizer(obj);
            Tok::L(to_tokens(&code)).obj()
        }
        "_from_tokens_to_fullformlist" => {
            let [tokens] = args.bind(["tokens"], 1);
            let tokens = tokens.expect("required");
            let Obj::List(list) = &tokens else {
                not_ported("MathematicaParser: tokens that are no list");
            };
            let Tok::L(mut v) = Tok::of(&tokens) else {
                unreachable!("a list")
            };
            let before = v.clone();
            let out = to_fullformlist(&mut v);
            if v != before {
                *list.borrow_mut() = v.iter().map(Tok::obj).collect();
            }
            out.obj()
        }
        "_from_fullform_to_fullformlist" => {
            let [s] = args.bind(["wmexpr"], 1);
            fullform_to_list(&text(s)).obj()
        }
        "_from_fullformlist_to_fullformsympy" => to_fullformsympy(&tok(args, "pylist")),
        "_from_fullformlist_to_sympy" => to_sympy(&tok(args, "full_form_list")),
        "_from_fullformsympy_to_sympy" => {
            let [m] = args.bind(["mform"], 1);
            fullformsympy_to_sympy(m.expect("required"))
        }
        "_is_op" => Obj::Bool(is_op(&tok(args, "token"))),
        "_is_valid_star1" => Obj::Bool(is_valid_star1(&tok(args, "token"))),
        "_is_valid_star2" => Obj::Bool(is_valid_star2(&tok(args, "token"))),
        _ => return None,
    })
}

fn class_method(owner: &str, name: &str, _cls: &str, args: &mut Args) -> Option<Obj> {
    if owner != PARSER {
        return None;
    }
    Some(match name {
        "_apply_rules" | "_replace" => {
            let [s, bef] = args.bind(["s", "bef"], 2).map(text);
            let f = if name == "_replace" {
                replace
            } else {
                apply_rules
            };
            Obj::str(&f(&s, &bef))
        }
        "_check_input" => {
            let [s] = args.bind(["s"], 1);
            check_input(&text(s));
            Obj::None
        }
        "_compile_dictionary" => {
            let [dic] = args.bind(["dic"], 1);
            match dic.expect("required") {
                Obj::Dict(d) => Obj::dict(compile_dictionary(&d.borrow())),
                _ => raise(ErrorKind::AttributeError, "object has no attribute 'items'"),
            }
        }
        "_get_neg" | "_get_inv" => {
            let [x] = args.bind(["x"], 1);
            let x = Tok::of(&x.expect("required"));
            if name == "_get_neg" {
                get_neg(x)
            } else {
                get_inv(x)
            }
            .obj()
        }
        _ => return None,
    })
}

fn class_value(owner: &str, name: &str) -> Option<Obj> {
    let list = |v: &[&str]| Obj::list(v.iter().map(|s| Obj::str(s)).collect());
    Some(match (owner, name) {
        (PARSER, "_enclosure_open") => list(&ENCLOSURE_OPEN),
        (PARSER, "_enclosure_close") => list(&ENCLOSURE_CLOSE),
        (PARSER, "CORRESPONDENCES") => Obj::dict(
            CORRESPONDENCES
                .iter()
                .map(|(k, v)| (Obj::str(k), Obj::str(v)))
                .collect(),
        ),
        _ => return None,
    })
}

fn function(path: &str, args: &mut Args) -> Option<Obj> {
    let name = path.strip_prefix(OBJECTS.prefix)?;
    if let Some(name) = name.strip_prefix("MathematicaParser._node_conversions.") {
        return node_lambda(name, args);
    }
    match name {
        "parse_mathematica" => {
            let [s] = args.bind(["s"], 1);
            if let Some(Obj::Expr(e)) = &s
                && e.is_a(crate::Tag::Expr)
            {
                // `s.find("\"")` looks for what matches a str
                raise(ErrorKind::TypeError, "'str' object is not callable");
            }
            let parser = Inst::bare(PARSER);
            Some(parse(&parser, &text(s)))
        }
        "mathematica" => {
            let [s, additional] = args.bind(["s", "additional_translations"], 1);
            warn_deprecated();
            let parser = Inst::bare(PARSER);
            init(&parser, additional);
            Some(eval::sympify(&Obj::str(&parse_old(&parser, &text(s)))))
        }
        "_parse_Function" => {
            args.no_more_keywords();
            Some(parse_function(std::mem::take(&mut args.pos)))
        }
        _ => None,
    }
}
