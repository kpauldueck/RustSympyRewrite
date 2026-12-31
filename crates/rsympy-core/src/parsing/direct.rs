//! The value of a plain formula, read in one pass.
//!
//! `parse_expr` rewrites a text into Python code (`x + 1` into
//! `Symbol('x') + Integer(1)`), and runs that. [`evaluate`] does what comes
//! out of it while it reads: names, numbers, strings, operators, calls,
//! attributes, indices, lists and tuples, with the standard transformations.
//! It first looks through the whole text without computing anything, and
//! gives up (`None`) at everything else, and at every error: then the text
//! goes the long way. So nothing is computed twice.
//!
//! [`Reader`] is the grammar. What it makes is up to a [`Make`]: nothing
//! ([`Look`]), values ([`Values`]) or the tree of the rewritten code
//! ([`Trees`]), for the arguments of methods, whose calls the evaluator of
//! trees has to see.

use super::Transformation;
use super::ast::{Const, Kind, N, V, constant, leaf, name, node};
use super::eval::{self, Evaluator, Names};
use super::generated_grammar::KEYWORDS;
use super::namespace::{Globals, Namespace, function_class};
use super::pyobj::Obj;
use super::pyrepr::strip;
use crate::expr::Expr;
use crate::long_sum::Terms;
use crate::symbol::symbol;

/// How deep brackets and signs may nest.
const MAX_DEPTH: usize = 60;
/// How high the tree of the code may be: Python compiles sums of 9,000
/// terms, and no much longer ones.
const MAX_HEIGHT: usize = 7000;

/// `parse_expr(s, local_dict, transformations, global_dict)`, if it is a
/// plain formula.
pub(super) fn evaluate(
    s: &str,
    ns: &mut Namespace,
    transformations: &[Transformation],
) -> Option<Obj> {
    let more = transformations.strip_prefix(&super::STANDARD_TRANSFORMATIONS)?;
    let xor = match more {
        [] => false,
        [Transformation::ConvertXor] => true,
        _ => return None,
    };
    if !matches!(&ns.global, Globals::Default(extra) if extra.is_empty())
        || ns.null_names.is_some()
        // (the names that the rewritten code uses)
        || ["Symbol", "Function", "Integer", "Float"].iter().any(|n| ns.local_contains(n))
    {
        return None;
    }
    let text = strip(s);
    let mut look = Reader::new(text, xor, Look { ns });
    look.all()?;
    let mut values = Reader::new(text, xor, Values { ns });
    Some(values.all().expect("it was looked through"))
}

/// What a [`Reader`] makes of the parts of a formula.
trait Make: Sized {
    type T;
    fn number(&mut self, text: &str, float: bool) -> Self::T;
    fn string(&mut self, text: &str) -> Self::T;
    fn literal(&mut self, value: Const) -> Self::T;
    /// A name; `called` if a parenthesis follows.
    fn name(&mut self, id: &str, called: bool) -> Option<Self::T>;
    fn unary(&mut self, op: Kind, x: Self::T) -> Self::T;
    fn binary(&mut self, op: Kind, x: Self::T, y: Self::T) -> Self::T;
    fn compare(&mut self, op: Kind, x: Self::T, y: Self::T) -> Self::T;
    fn sequence(&mut self, kind: Kind, items: Vec<Self::T>) -> Self::T;
    fn call(&mut self, f: Self::T, args: Args<Self::T>) -> Self::T;
    fn attribute(&mut self, x: Self::T, name: &str) -> Self::T;
    fn index(&mut self, x: Self::T, index: Self::T) -> Self::T;
    /// `x.name(...)`, read from its arguments on. `id` is the name that `x`
    /// is.
    fn method(
        r: &mut Reader<'_, Self>,
        x: Self::T,
        id: Option<&str>,
        name: &str,
    ) -> Option<Self::T>;
    /// Puts `right` to the terms that are to be added to `left` later, if
    /// that gives the same as adding it now. (Without terms, `left` is the
    /// first.)
    fn defer(_terms: &mut Terms, _left: &Self::T, _op: Kind, _right: &Self::T) -> bool {
        false
    }
    /// The sum of those terms.
    fn total(_terms: &mut Terms) -> Self::T {
        unreachable!("nothing was deferred")
    }
    /// Whether the tree is too high.
    fn too_high(_x: &Self::T) -> bool {
        false
    }
}

/// Positional and keyword arguments.
type Args<T> = (Vec<T>, Vec<(String, T)>);

/// `auto_symbol` leaves this name as it is.
fn is_kept(ns: &Namespace, id: &str) -> bool {
    ns.local_contains(id)
        || ns
            .global_get(id)
            .is_some_and(|o| o.defined_for_auto_symbol())
}

/// Checks a text, and measures the height of its tree.
struct Look<'a> {
    ns: &'a Namespace,
}

impl Look<'_> {
    fn over<'t>(parts: impl IntoIterator<Item = &'t usize>) -> usize {
        parts.into_iter().max().map_or(1, |h| h + 1)
    }
}

impl Make for Look<'_> {
    type T = usize;

    fn number(&mut self, _text: &str, _float: bool) -> usize {
        3
    }

    fn string(&mut self, _text: &str) -> usize {
        1
    }

    fn literal(&mut self, _value: Const) -> usize {
        1
    }

    fn name(&mut self, id: &str, _called: bool) -> Option<usize> {
        // (a name that `auto_symbol` has to define)
        let undefined = self.ns.local.get(id).is_some_and(Obj::is_null);
        (!undefined).then_some(3)
    }

    fn unary(&mut self, _op: Kind, x: usize) -> usize {
        x + 1
    }

    fn binary(&mut self, _op: Kind, x: usize, y: usize) -> usize {
        x.max(y) + 1
    }

    fn compare(&mut self, _op: Kind, x: usize, y: usize) -> usize {
        x.max(y) + 1
    }

    fn sequence(&mut self, _kind: Kind, items: Vec<usize>) -> usize {
        Look::over(&items)
    }

    fn call(&mut self, f: usize, (args, keywords): Args<usize>) -> usize {
        let all = args.iter().chain(keywords.iter().map(|(_, h)| h));
        Look::over(all.chain([&f]))
    }

    fn attribute(&mut self, x: usize, _name: &str) -> usize {
        x + 1
    }

    fn index(&mut self, x: usize, index: usize) -> usize {
        x.max(index) + 1
    }

    fn method(r: &mut Reader<'_, Self>, x: usize, _id: Option<&str>, _name: &str) -> Option<usize> {
        let args = r.arguments()?;
        // (the evaluator of trees recurses into these)
        if args
            .0
            .iter()
            .chain(args.1.iter().map(|(_, h)| h))
            .any(|h| *h > 400)
        {
            return None;
        }
        Some(r.make.call(x + 1, args))
    }

    fn too_high(x: &usize) -> bool {
        *x > MAX_HEIGHT
    }
}

/// Computes.
struct Values<'a> {
    ns: &'a mut Namespace,
}

/// The names of a tree, one part of which is known already: a
/// [`Kind::Starred`], which is nowhere else.
struct WithPart<'a> {
    ns: &'a mut Namespace,
    part: Option<Obj>,
}

impl Names for WithPart<'_> {
    fn name(&mut self, id: &str) -> Obj {
        self.ns.name(id)
    }

    fn other(ev: &mut Evaluator<'_, Self>, n: &N) -> Obj {
        if super::ast::kind(n) == Kind::Starred {
            return ev.names.part.take().expect("evaluated once");
        }
        super::pyrun::in_eval(n, ev.names.ns)
    }
}

impl Make for Values<'_> {
    type T = Obj;

    fn number(&mut self, text: &str, float: bool) -> Obj {
        if float {
            let class = self.ns.name("Float");
            return eval::call(&class, vec![Obj::str(text)], vec![]);
        }
        let n: rsympy_num::Int = text.parse().expect("digits");
        Obj::Expr(Expr::integer(n))
    }

    fn string(&mut self, text: &str) -> Obj {
        Obj::str(text)
    }

    fn literal(&mut self, value: Const) -> Obj {
        eval::constant(&value)
    }

    fn name(&mut self, id: &str, called: bool) -> Option<Obj> {
        Some(if is_kept(self.ns, id) {
            self.ns.name(id)
        } else if called {
            Obj::UndefFunction(function_class(id))
        } else {
            Obj::Expr(symbol(id))
        })
    }

    fn unary(&mut self, op: Kind, x: Obj) -> Obj {
        eval::unary(op, &x)
    }

    fn binary(&mut self, op: Kind, x: Obj, y: Obj) -> Obj {
        eval::binop(op, &x, &y)
    }

    fn defer(terms: &mut Terms, left: &Obj, op: Kind, right: &Obj) -> bool {
        let term = |o: &Obj| match o {
            Obj::Expr(e) if super::shortcuts::is_plain(o) => Some(e.clone()),
            _ => None,
        };
        if !matches!(op, Kind::Add | Kind::Sub) || !crate::ctx::evaluate() {
            return false;
        }
        let Some(mut right) = term(right) else {
            return false;
        };
        if op == Kind::Sub {
            // (a sum is no plain term, and what its sign does to it neither)
            if right.is_Add() {
                return false;
            }
            right = crate::ops::neg(&right);
        }
        let first = terms.is_empty();
        if first && !term(left).is_some_and(|left| terms.take(&left)) {
            return false;
        }
        terms.take(&right) || {
            if first {
                *terms = Terms::default();
            }
            false
        }
    }

    fn total(terms: &mut Terms) -> Obj {
        Obj::Expr(terms.sum())
    }

    fn compare(&mut self, op: Kind, x: Obj, y: Obj) -> Obj {
        eval::compare_op(op, &x, &y)
    }

    fn sequence(&mut self, kind: Kind, items: Vec<Obj>) -> Obj {
        match kind {
            Kind::List => Obj::list(items),
            _ => Obj::tuple(items),
        }
    }

    fn call(&mut self, f: Obj, (args, keywords): Args<Obj>) -> Obj {
        eval::call(&f, args, keywords)
    }

    fn attribute(&mut self, x: Obj, name: &str) -> Obj {
        eval::attribute(&x, name)
    }

    fn index(&mut self, x: Obj, index: Obj) -> Obj {
        eval::subscript(&x, &index)
    }

    fn method(r: &mut Reader<'_, Self>, x: Obj, id: Option<&str>, attr: &str) -> Option<Obj> {
        let mut trees = Reader {
            text: r.text,
            s: r.s,
            at: r.at,
            depth: r.depth,
            xor: r.xor,
            make: Trees { ns: &*r.make.ns },
        };
        let args = trees.arguments()?;
        r.at = trees.at;
        // (a variable: a method may change what it holds)
        let (x, part) = match id.filter(|id| is_kept(r.make.ns, id)) {
            Some(id) => (name(id, Kind::Load), None),
            None => (node(Kind::Starred, vec![V::None, V::None]), Some(x)),
        };
        let call = method_call(x, attr, args);
        let mut names = WithPart {
            ns: &mut *r.make.ns,
            part,
        };
        Some(Evaluator { names: &mut names }.eval(&call))
    }
}

/// The tree of the rewritten code.
struct Trees<'a> {
    ns: &'a Namespace,
}

fn load() -> V {
    V::Node(leaf(Kind::Load))
}

fn call(f: N, (args, keywords): Args<N>) -> N {
    let keyword = |(id, v): (String, N)| node(Kind::Keyword, vec![V::ident(&id), V::Node(v)]);
    let args = args.into_iter().map(V::Node).collect();
    let keywords = keywords.into_iter().map(|k| V::Node(keyword(k))).collect();
    node(
        Kind::Call,
        vec![V::Node(f), V::List(args), V::List(keywords)],
    )
}

fn method_call(x: N, attr: &str, args: Args<N>) -> N {
    let method = node(Kind::Attribute, vec![V::Node(x), V::ident(attr), load()]);
    call(method, args)
}

/// `class(value)`.
fn made(class: &str, value: Const) -> N {
    call(name(class, Kind::Load), (vec![constant(value)], vec![]))
}

impl Make for Trees<'_> {
    type T = N;

    fn number(&mut self, text: &str, float: bool) -> N {
        if float {
            made("Float", Const::Str(text.into()))
        } else {
            made("Integer", Const::Int(text.parse().expect("digits")))
        }
    }

    fn string(&mut self, text: &str) -> N {
        constant(Const::Str(text.into()))
    }

    fn literal(&mut self, value: Const) -> N {
        constant(value)
    }

    fn name(&mut self, id: &str, called: bool) -> Option<N> {
        Some(if is_kept(self.ns, id) {
            name(id, Kind::Load)
        } else {
            let class = if called { "Function" } else { "Symbol" };
            made(class, Const::Str(id.into()))
        })
    }

    fn unary(&mut self, op: Kind, x: N) -> N {
        node(Kind::UnaryOp, vec![V::Node(leaf(op)), V::Node(x)])
    }

    fn binary(&mut self, op: Kind, x: N, y: N) -> N {
        node(Kind::BinOp, vec![V::Node(x), V::Node(leaf(op)), V::Node(y)])
    }

    fn compare(&mut self, op: Kind, x: N, y: N) -> N {
        let (ops, others) = (vec![V::Node(leaf(op))], vec![V::Node(y)]);
        node(
            Kind::Compare,
            vec![V::Node(x), V::List(ops), V::List(others)],
        )
    }

    fn sequence(&mut self, kind: Kind, items: Vec<N>) -> N {
        let items = items.into_iter().map(V::Node).collect();
        node(kind, vec![V::List(items), load()])
    }

    fn call(&mut self, f: N, args: Args<N>) -> N {
        call(f, args)
    }

    fn attribute(&mut self, x: N, name: &str) -> N {
        node(Kind::Attribute, vec![V::Node(x), V::ident(name), load()])
    }

    fn index(&mut self, x: N, index: N) -> N {
        node(Kind::Subscript, vec![V::Node(x), V::Node(index), load()])
    }

    fn method(r: &mut Reader<'_, Self>, x: N, _id: Option<&str>, name: &str) -> Option<N> {
        Some(method_call(x, name, r.arguments()?))
    }
}

struct Reader<'a, M> {
    text: &'a str,
    s: &'a [u8],
    at: usize,
    depth: usize,
    /// `convert_xor`: `^` is a power.
    xor: bool,
    make: M,
}

fn is_name_byte(c: u8) -> bool {
    c.is_ascii_alphanumeric() || c == b'_'
}

impl<'a, M: Make> Reader<'a, M> {
    fn new(text: &'a str, xor: bool, make: M) -> Self {
        Reader {
            text,
            s: text.as_bytes(),
            at: 0,
            depth: 0,
            xor,
            make,
        }
    }

    /// The whole text.
    fn all(&mut self) -> Option<M::T> {
        let mut x = self.expression()?;
        if self.peek() == b',' {
            x = self.rest_of_tuple(x, 0)?;
        }
        (self.at == self.s.len()).then_some(x)
    }

    /// The next byte, 0 at the end. (A null byte is left, as nothing eats
    /// it.)
    fn peek(&self) -> u8 {
        self.s.get(self.at).copied().unwrap_or(0)
    }

    fn after(&self) -> u8 {
        self.s.get(self.at + 1).copied().unwrap_or(0)
    }

    /// Goes on behind a token of `n` bytes.
    fn skip(&mut self, n: usize) {
        self.at += n;
        while matches!(self.peek(), b' ' | b'\t') {
            self.at += 1;
        }
    }

    fn eat(&mut self, c: u8) -> bool {
        let found = self.peek() == c;
        if found {
            self.skip(1);
        }
        found
    }

    /// Reads something nested one level deeper.
    fn nested<T>(&mut self, read: impl FnOnce(&mut Self) -> Option<T>) -> Option<T> {
        if self.depth == MAX_DEPTH {
            return None;
        }
        self.depth += 1;
        let v = read(self);
        self.depth -= 1;
        v
    }

    /// One comparison (of a chain, Python computes the end only if it has
    /// to) or what binds more tightly.
    fn expression(&mut self) -> Option<M::T> {
        let left = self.operators(0)?;
        let (op, n) = match (self.peek(), self.after()) {
            (b'<', b'=') => (Kind::LtE, 2),
            (b'>', b'=') => (Kind::GtE, 2),
            (b'<', _) => (Kind::Lt, 1),
            (b'>', _) => (Kind::Gt, 1),
            (b'=', b'=') => (Kind::Eq, 2),
            (b'!', b'=') => (Kind::NotEq, 2),
            _ => return Some(left),
        };
        self.skip(n);
        let right = self.operators(0)?;
        if matches!(self.peek(), b'<' | b'>' | b'=' | b'!') {
            return None;
        }
        Some(self.make.compare(op, left, right))
    }

    /// The binary operator here, how tightly it binds and its length.
    fn operator(&self) -> Option<(Kind, u8, usize)> {
        let found = match (self.peek(), self.after()) {
            (b'|', _) => (Kind::BitOr, 0, 1),
            (b'^', _) if !self.xor => (Kind::BitXor, 1, 1),
            (b'&', _) => (Kind::BitAnd, 2, 1),
            (b'<', b'<') => (Kind::LShift, 3, 2),
            (b'>', b'>') => (Kind::RShift, 3, 2),
            (b'+', _) => (Kind::Add, 4, 1),
            (b'-', _) => (Kind::Sub, 4, 1),
            (b'*', b'*') => return None,
            (b'*', _) => (Kind::Mult, 5, 1),
            (b'/', b'/') => (Kind::FloorDiv, 5, 2),
            (b'/', _) => (Kind::Div, 5, 1),
            (b'%', _) => (Kind::Mod, 5, 1),
            _ => return None,
        };
        Some(found)
    }

    /// Binary operators that bind at least as tightly as `least`.
    fn operators(&mut self, least: u8) -> Option<M::T> {
        let mut left = self.factor()?;
        let mut terms = Terms::default();
        while let Some((op, level, len)) = self.operator()
            && level >= least
        {
            self.skip(len);
            let right = self.operators(level + 1)?;
            if M::defer(&mut terms, &left, op, &right) {
                continue;
            }
            if !terms.is_empty() {
                left = M::total(&mut terms);
            }
            left = self.make.binary(op, left, right);
            if M::too_high(&left) {
                return None;
            }
        }
        if !terms.is_empty() {
            left = M::total(&mut terms);
        }
        Some(left)
    }

    /// `factor`: signs, and powers, which bind more tightly.
    fn factor(&mut self) -> Option<M::T> {
        let op = match self.peek() {
            b'-' => Kind::USub,
            b'+' => Kind::UAdd,
            b'~' => Kind::Invert,
            _ => {
                let base = self.primary()?;
                match (self.peek(), self.after()) {
                    (b'*', b'*') => self.skip(2),
                    (b'^', _) if self.xor => self.skip(1),
                    _ => return Some(base),
                }
                let exp = self.nested(Self::factor)?;
                return Some(self.make.binary(Kind::Pow, base, exp));
            }
        };
        self.skip(1);
        let x = self.nested(Self::factor)?;
        Some(self.make.unary(op, x))
    }

    fn primary(&mut self) -> Option<M::T> {
        // (what follows a number belongs to it, or is an error)
        let is_number = self.peek().is_ascii_digit() || self.peek() == b'.';
        let start = self.at;
        let mut x = self.atom()?;
        // the name that `x` is
        let mut id = Some(self.text[start..self.at].trim_end())
            .filter(|t| t.bytes().all(is_name_byte) && !is_number);
        loop {
            match self.peek() {
                b'.' | b'(' | b'[' if is_number => return None,
                b'.' => {
                    self.skip(1);
                    let attr = self.identifier()?;
                    if attr.starts_with("__") {
                        return None;
                    }
                    if self.eat(b'(') {
                        x = self.nested(|r| M::method(r, x, id, attr))?;
                    } else {
                        x = self.make.attribute(x, attr);
                    }
                }
                b'(' => {
                    self.skip(1);
                    let args = self.nested(Self::arguments)?;
                    x = self.make.call(x, args);
                }
                b'[' => {
                    self.skip(1);
                    let mut index = self.nested(Self::expression)?;
                    if self.peek() == b',' {
                        index = self.nested(|r| r.rest_of_tuple(index, b']'))?;
                    }
                    if !self.eat(b']') {
                        return None;
                    }
                    x = self.make.index(x, index);
                }
                _ => return Some(x),
            }
            id = None;
        }
    }

    /// The args of a call, up to and with its `)`.
    fn arguments(&mut self) -> Option<Args<M::T>> {
        let (mut args, mut keywords) = (Vec::new(), Vec::<(String, M::T)>::new());
        loop {
            if self.eat(b')') {
                return Some((args, keywords));
            }
            let start = self.at;
            let keyword = self
                .identifier()
                .filter(|_| self.peek() == b'=' && self.after() != b'=');
            if let Some(id) = keyword {
                if id == "__debug__" || keywords.iter().any(|(k, _)| k == id) {
                    return None;
                }
                self.skip(1);
                keywords.push((id.to_string(), self.expression()?));
            } else {
                self.at = start;
                if !keywords.is_empty() {
                    return None;
                }
                args.push(self.expression()?);
            }
            if !self.eat(b',') && self.peek() != b')' {
                return None;
            }
        }
    }

    /// The items up to `close`, which is left.
    fn items(&mut self, mut items: Vec<M::T>, close: u8) -> Option<Vec<M::T>> {
        while self.peek() != close {
            items.push(self.expression()?);
            if !self.eat(b',') && self.peek() != close {
                return None;
            }
        }
        Some(items)
    }

    /// The tuple that begins with `first`, at the comma behind it.
    fn rest_of_tuple(&mut self, first: M::T, close: u8) -> Option<M::T> {
        self.skip(1);
        let items = self.items(vec![first], close)?;
        Some(self.make.sequence(Kind::Tuple, items))
    }

    fn atom(&mut self) -> Option<M::T> {
        match self.peek() {
            b'(' => {
                self.skip(1);
                if self.eat(b')') {
                    return Some(self.make.sequence(Kind::Tuple, vec![]));
                }
                let mut x = self.nested(Self::expression)?;
                if self.peek() == b',' {
                    x = self.nested(|r| r.rest_of_tuple(x, b')'))?;
                }
                self.eat(b')').then_some(x)
            }
            b'[' => {
                self.skip(1);
                let items = self.nested(|r| r.items(vec![], b']'))?;
                self.skip(1);
                Some(self.make.sequence(Kind::List, items))
            }
            c @ (b'\'' | b'"') => self.string(c),
            b'0'..=b'9' | b'.' => self.number(),
            c if c.is_ascii_alphabetic() || c == b'_' => {
                let start = self.at;
                if let Some(id) = self.identifier() {
                    let called = self.peek() == b'(';
                    return self.make.name(id, called);
                }
                let value = match &self.text[start..self.at] {
                    "True" => Const::True,
                    "False" => Const::False,
                    "None" => Const::None,
                    _ => return None,
                };
                self.skip(0);
                Some(self.make.literal(value))
            }
            _ => None,
        }
    }

    /// An identifier; a keyword is passed over, with `None`.
    fn identifier(&mut self) -> Option<&'a str> {
        let start = self.at;
        if !self.peek().is_ascii_alphabetic() && self.peek() != b'_' {
            return None;
        }
        while is_name_byte(self.peek()) {
            self.at += 1;
        }
        let id = &self.text[start..self.at];
        // (the prefix of a string, or a letter that is not ASCII)
        if matches!(self.peek(), b'\'' | b'"' | 0x80..) {
            return None;
        }
        if id.len() <= 8 && KEYWORDS.iter().any(|(k, _)| *k == id) {
            return None;
        }
        self.skip(0);
        Some(id)
    }

    fn string(&mut self, quote: u8) -> Option<M::T> {
        let start = self.at + 1;
        let len = self.s[start..].iter().position(|c| *c == quote)?;
        let text = &self.text[start..start + len];
        self.skip(len + 2);
        let plain = text
            .bytes()
            .all(|c| (0x20..0x7f).contains(&c) && c != b'\\');
        // (a second string is glued on, and three quotes begin a long one)
        if !plain || matches!(self.peek(), b'\'' | b'"') || is_name_byte(self.peek()) {
            return None;
        }
        Some(self.make.string(text))
    }

    /// Decimal digits, perhaps with a point and an exponent.
    fn number(&mut self) -> Option<M::T> {
        let start = self.at;
        let digits = |r: &mut Self| {
            let from = r.at;
            while r.peek().is_ascii_digit() {
                r.at += 1;
            }
            r.at - from
        };
        let whole = digits(self);
        let mut float = false;
        if self.peek() == b'.' {
            float = true;
            self.at += 1;
            if digits(self) + whole == 0 {
                return None;
            }
        }
        if matches!(self.peek(), b'e' | b'E') {
            float = true;
            self.at += 1;
            if matches!(self.peek(), b'+' | b'-') {
                self.at += 1;
            }
            if digits(self) == 0 {
                return None;
            }
        }
        if is_name_byte(self.peek()) || self.peek() >= 0x80 {
            return None;
        }
        let text = &self.text[start..self.at];
        if !float && (whole > 1 && text.starts_with('0') || whole > 1000) {
            return None;
        }
        self.skip(0);
        Some(self.make.number(text, float))
    }
}

#[cfg(debug_assertions)]
pub(crate) mod tests {
    use super::super::dispatch;
    use super::*;
    use crate::error::{SympyError, catch};

    fn standard(xor: bool) -> Vec<Transformation> {
        let mut t = super::super::STANDARD_TRANSFORMATIONS.to_vec();
        if xor {
            t.push(Transformation::ConvertXor);
        }
        t
    }

    fn names() -> Namespace {
        let mut ns = Namespace::new();
        ns.local_set("k", Obj::Int(7.into()));
        ns.local_set("z", Obj::str(""));
        ns
    }

    /// What comes out of the rewritten code, or the kind of error, is what
    /// comes out at once.
    pub(crate) fn same_values() {
        let texts = [
            "x",
            "3",
            "0",
            "1.50",
            ".5",
            "1.",
            "2e3 + 1.5E-3",
            "2*x + 3",
            "-x**-y**2",
            "x^y^2",
            "a - b - c*d/e//f%g",
            "a|b&c",
            "-(-+x)",
            "~x",
            "f()",
            "f(x, 2)",
            "f (x)",
            "g(x)(y)",
            "sin(x)**2 + cos(pi)",
            "k*x + k",
            "k.real",
            "x.is_integer",
            "x.name",
            "x.subs(x, y + 1) + 1",
            "(x + 1).subs(x, f(y)).diff(y)",
            "x.foo",
            "x.foo(1/0)",
            "sin.foo",
            "x[0]",
            "[a, [b], (c), 'd', \"it's\", 1][1][0]",
            "()",
            "(a,)",
            "a, b",
            "a,",
            "[1, 2.5, x]",
            "x < 3",
            "x == 3",
            "x != 3",
            "1 >= 3",
            "True, False, None",
            "Symbol('x', positive=True)",
            "Integral(x, (x, 0, 1)).doit()",
            "Matrix([[1, 2], [3, x]]).det()",
            "Matrix([[1, 2], [3, 4]])**2",
            "x + 1/0",
            "1/0",
            "x(1)",
            "sin()",
            "sin(x, evaluate=False)",
            "solve(x)",
            "  x + 1 ",
            "S.Half + E1 + I*oo",
            "Q.real(x)",
            "print",
            "(sin)(x)",
            "'a' + 'b'",
            "x + 'b'",
            "max(1, 2)",
            "_x + x_1",
            "FiniteSet(1, 2).union(Interval(0, 1))",
            "k(3)",
            "k.foo",
        ];
        let shown = |r: Result<Obj, SympyError>| {
            let by = |f: &str, v: &Obj| {
                let f = dispatch::object(f, false);
                match catch(|| eval::call(&f, vec![v.clone()], vec![])) {
                    Ok(Obj::Str(s)) => s.to_string(),
                    Ok(_) => "?".to_string(),
                    Err(e) => format!("{:?}: {e}", e.kind),
                }
            };
            match r {
                Ok(v) => by("builtins.repr", &v) + " " + &by("sympy.printing.repr.srepr", &v),
                Err(e) => format!("{:?}: {e}", e.kind),
            }
        };
        for text in texts {
            for xor in [false, true] {
                let t = standard(xor);
                let at_once = catch(|| evaluate(text, &mut names(), &t).expect(text));
                let code = catch(|| {
                    let mut ns = names();
                    let code = super::super::stringify_expr(text, &mut ns, &t);
                    super::super::evaluate_code(&code, &mut ns, true)
                });
                assert_eq!(shown(at_once), shown(code), "{text}");
            }
        }
    }

    /// Everything else is left to the long way.
    pub(crate) fn left() {
        let texts = [
            "",
            "z + 1",
            "1_000",
            "0x1f",
            "007",
            "1j",
            "2x",
            "x!",
            "x y",
            "1.5[2]",
            "0.1[3]",
            "1.real",
            ".",
            "'a' 'b'",
            "'''a'''",
            "'a\\n'",
            "b'a'",
            "f'{x}'",
            "lambda x: x",
            "not a",
            "a and b",
            "a if b else c",
            "a in b",
            "a < b < c",
            "f(*a)",
            "f(x for x in y)",
            "f(a=1, b)",
            "f(a=1, a=2)",
            "a[1:2]",
            "a[]",
            "{a: b}",
            "x = 1",
            "x +",
            "(a",
            "a)",
            "f(,)",
            "é",
            "x # y",
            "x\n+ 1",
            "a.b.if",
            "x.__class__",
            "x@y",
            "x**",
            "x^=2",
        ];
        for text in texts {
            assert!(
                evaluate(text, &mut names(), &standard(true)).is_none(),
                "{text}"
            );
        }
        assert!(evaluate(&"(".repeat(200), &mut names(), &standard(true)).is_none());
        let long = "x+".repeat(8000) + "x";
        assert!(evaluate(&long, &mut names(), &standard(true)).is_none());
        let custom = [Transformation::AutoSymbol];
        assert!(evaluate("x", &mut names(), &custom).is_none());
    }
}
