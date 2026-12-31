//! The trees of plain expressions, without CPython's parser.
//!
//! Nearly all code that `sympify` and `parse_expr` make is calls, numbers,
//! names and operators. [`parse`] reads that in one pass over the text and
//! gives up (`None`) at anything else, also at every error: then
//! [`super::parser`], the translation of CPython's parser, reads the text
//! from the start. So all that has to be right here is the tree of what is
//! accepted, which `tests` compares with the other parser's.

use std::sync::Arc;

use super::ast::{Const, Kind, N, V, constant, leaf, name, node};
use super::generated_grammar::KEYWORDS;

/// How deep brackets and signs may nest, and how long a chain of operators
/// may be: small enough that no limit of CPython's is near.
const MAX_DEPTH: usize = 60;
const MAX_CHAIN: usize = 300;

/// The `Expression` of a text without leading spaces.
pub(super) fn parse(text: &str) -> Option<N> {
    let mut p = Quick {
        text,
        s: text.as_bytes(),
        at: 0,
        depth: 0,
    };
    p.spaces();
    let mut body = p.expression()?;
    if p.peek() == b',' {
        body = p.rest_of_tuple(body, 0)?;
    }
    (p.at == p.s.len()).then(|| node(Kind::Expression, vec![V::Node(body)]))
}

struct Quick<'a> {
    text: &'a str,
    s: &'a [u8],
    at: usize,
    depth: usize,
}

fn is_name_byte(c: u8) -> bool {
    c.is_ascii_alphanumeric() || c == b'_'
}

fn binary(op: Kind, left: N, right: N) -> N {
    let fields = vec![V::Node(left), V::Node(leaf(op)), V::Node(right)];
    node(Kind::BinOp, fields)
}

fn sequence(kind: Kind, items: Vec<V>) -> N {
    node(kind, vec![V::List(items), V::Node(leaf(Kind::Load))])
}

impl<'a> Quick<'a> {
    /// The next byte, 0 at the end (a text with a null byte never gets here).
    fn peek(&self) -> u8 {
        self.s.get(self.at).copied().unwrap_or(0)
    }

    fn after(&self) -> u8 {
        self.s.get(self.at + 1).copied().unwrap_or(0)
    }

    fn spaces(&mut self) {
        while matches!(self.peek(), b' ' | b'\t') {
            self.at += 1;
        }
    }

    /// Goes on behind a token of `n` bytes.
    fn skip(&mut self, n: usize) {
        self.at += n;
        self.spaces();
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

    /// A comparison or what binds more tightly.
    fn expression(&mut self) -> Option<N> {
        let left = self.operators(0)?;
        let (mut ops, mut others) = (Vec::new(), Vec::new());
        loop {
            let (op, n) = match (self.peek(), self.after()) {
                (b'<', b'<') | (b'>', b'>') => return None,
                (b'<', b'=') => (Kind::LtE, 2),
                (b'>', b'=') => (Kind::GtE, 2),
                (b'<', _) => (Kind::Lt, 1),
                (b'>', _) => (Kind::Gt, 1),
                (b'=', b'=') => (Kind::Eq, 2),
                (b'!', b'=') => (Kind::NotEq, 2),
                _ => break,
            };
            self.skip(n);
            if ops.len() == MAX_CHAIN {
                return None;
            }
            ops.push(V::Node(leaf(op)));
            others.push(V::Node(self.operators(0)?));
        }
        if ops.is_empty() {
            return Some(left);
        }
        let fields = vec![V::Node(left), V::List(ops), V::List(others)];
        Some(node(Kind::Compare, fields))
    }

    /// The binary operator here, how tightly it binds and its length.
    fn operator(&self) -> Option<(Kind, u8, usize)> {
        let (c, d) = (self.peek(), self.after());
        let found = match (c, d) {
            (b'|', _) => (Kind::BitOr, 0, 1),
            (b'^', _) => (Kind::BitXor, 1, 1),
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
    fn operators(&mut self, least: u8) -> Option<N> {
        let mut left = self.factor()?;
        let mut n = 0;
        while let Some((op, level, len)) = self.operator()
            && level >= least
        {
            n += 1;
            if n == MAX_CHAIN {
                return None;
            }
            self.skip(len);
            let right = self.operators(level + 1)?;
            left = binary(op, left, right);
        }
        Some(left)
    }

    /// `factor`: signs, and powers, which bind more tightly.
    fn factor(&mut self) -> Option<N> {
        let op = match self.peek() {
            b'-' => Kind::USub,
            b'+' => Kind::UAdd,
            b'~' => Kind::Invert,
            _ => {
                let base = self.primary()?;
                if (self.peek(), self.after()) != (b'*', b'*') {
                    return Some(base);
                }
                self.skip(2);
                let exp = self.nested(Self::factor)?;
                return Some(binary(Kind::Pow, base, exp));
            }
        };
        self.skip(1);
        let operand = self.nested(Self::factor)?;
        Some(node(
            Kind::UnaryOp,
            vec![V::Node(leaf(op)), V::Node(operand)],
        ))
    }

    fn primary(&mut self) -> Option<N> {
        let mut e = self.atom()?;
        let mut n = 0;
        loop {
            n += 1;
            if n == MAX_CHAIN {
                return None;
            }
            match self.peek() {
                b'.' => {
                    self.skip(1);
                    let attr = self.name()?;
                    let load = V::Node(leaf(Kind::Load));
                    e = node(Kind::Attribute, vec![V::Node(e), V::ident(attr), load]);
                }
                b'(' => {
                    self.skip(1);
                    let (args, keywords) = self.nested(Self::arguments)?;
                    let fields = vec![V::Node(e), V::List(args), V::List(keywords)];
                    e = node(Kind::Call, fields);
                }
                b'[' => {
                    self.skip(1);
                    let mut index = self.nested(Self::expression)?;
                    if self.peek() == b',' {
                        index = self.nested(|p| p.rest_of_tuple(index, b']'))?;
                    }
                    if !self.eat(b']') {
                        return None;
                    }
                    let load = V::Node(leaf(Kind::Load));
                    e = node(Kind::Subscript, vec![V::Node(e), V::Node(index), load]);
                }
                _ => return Some(e),
            }
        }
    }

    /// The args of a call, up to and with its `)`.
    fn arguments(&mut self) -> Option<(Vec<V>, Vec<V>)> {
        let (mut args, mut keywords) = (Vec::new(), Vec::new());
        loop {
            if self.eat(b')') {
                return Some((args, keywords));
            }
            let start = self.at;
            let keyword = match self.name() {
                Some(id) if self.peek() == b'=' && self.after() != b'=' && id != "__debug__" => {
                    Some(V::ident(id))
                }
                _ => None,
            };
            if let Some(id) = keyword {
                self.skip(1);
                let value = V::Node(self.expression()?);
                keywords.push(V::Node(node(Kind::Keyword, vec![id, value])));
            } else {
                self.at = start;
                let value = self.expression()?;
                if !keywords.is_empty() {
                    return None;
                }
                args.push(V::Node(value));
            }
            if !self.eat(b',') && self.peek() != b')' {
                return None;
            }
        }
    }

    /// The items up to `close`, which is left.
    fn items(&mut self, mut items: Vec<V>, close: u8) -> Option<Vec<V>> {
        while self.peek() != close {
            items.push(V::Node(self.expression()?));
            if !self.eat(b',') && self.peek() != close {
                return None;
            }
        }
        Some(items)
    }

    /// What stands in braces, up to and with the `}`.
    fn dict_or_set(&mut self) -> Option<N> {
        let (mut keys, mut values) = (Vec::new(), Vec::new());
        while !self.eat(b'}') {
            let key = self.expression()?;
            if keys.is_empty() && self.peek() != b':' {
                let items = match self.peek() {
                    b',' => {
                        self.skip(1);
                        self.items(vec![V::Node(key)], b'}')?
                    }
                    _ => vec![V::Node(key)],
                };
                return (self.eat(b'}')).then(|| node(Kind::Set, vec![V::List(items)]));
            }
            if !self.eat(b':') {
                return None;
            }
            keys.push(V::Node(key));
            values.push(V::Node(self.expression()?));
            if !self.eat(b',') && self.peek() != b'}' {
                return None;
            }
        }
        Some(node(Kind::Dict, vec![V::List(keys), V::List(values)]))
    }

    /// The tuple that begins with `first`, at the comma behind it.
    fn rest_of_tuple(&mut self, first: N, close: u8) -> Option<N> {
        self.skip(1);
        let items = self.items(vec![V::Node(first)], close)?;
        Some(sequence(Kind::Tuple, items))
    }

    fn atom(&mut self) -> Option<N> {
        match self.peek() {
            b'(' => {
                self.skip(1);
                if self.eat(b')') {
                    return Some(sequence(Kind::Tuple, vec![]));
                }
                let mut e = self.nested(Self::expression)?;
                if self.peek() == b',' {
                    e = self.nested(|p| p.rest_of_tuple(e, b')'))?;
                }
                self.eat(b')').then_some(e)
            }
            b'[' => {
                self.skip(1);
                let items = self.nested(|p| p.items(vec![], b']'))?;
                self.skip(1);
                Some(sequence(Kind::List, items))
            }
            b'{' => {
                self.skip(1);
                self.nested(Self::dict_or_set)
            }
            c @ (b'\'' | b'"') => self.string(c),
            b'0'..=b'9' => self.number(),
            c if c.is_ascii_alphabetic() || c == b'_' => {
                let start = self.at;
                if let Some(id) = self.name() {
                    return Some(name(id, Kind::Load));
                }
                let value = match &self.text[start..self.at] {
                    "True" => Const::True,
                    "False" => Const::False,
                    "None" => Const::None,
                    _ => return None,
                };
                self.spaces();
                Some(constant(value))
            }
            _ => None,
        }
    }

    /// An identifier; a keyword is passed over, with `None`.
    fn name(&mut self) -> Option<&'a str> {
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
        self.spaces();
        Some(id)
    }

    fn string(&mut self, quote: u8) -> Option<N> {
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
        Some(constant(Const::Str(Arc::from(text))))
    }

    /// Decimal digits, perhaps with a point and an exponent.
    fn number(&mut self) -> Option<N> {
        let start = self.at;
        let digits = |p: &mut Self| {
            let from = p.at;
            while p.peek().is_ascii_digit() {
                p.at += 1;
            }
            p.at - from
        };
        let whole = digits(self);
        let mut float = false;
        if self.peek() == b'.' {
            float = true;
            self.at += 1;
            digits(self);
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
        if is_name_byte(self.peek()) || self.peek() == b'.' || self.peek() >= 0x80 {
            return None;
        }
        let text = &self.text[start..self.at];
        let value = if float {
            Const::Float(text.parse().ok()?)
        } else if whole > 1 && text.starts_with('0') || whole > 1000 {
            return None;
        } else {
            Const::Int(text.parse().ok()?)
        };
        self.spaces();
        Some(constant(value))
    }
}

#[cfg(debug_assertions)]
pub(crate) mod tests {
    use super::super::ast::dump;
    use super::super::parser;

    /// The same tree as CPython's parser gives, for what is accepted; what
    /// has to be left to it, and all errors, are not accepted.
    pub(crate) fn same_trees() {
        let good = [
            "x",
            "1",
            "0",
            "0.5",
            "1.",
            "1e5+1.5E-3",
            "2*x + 3",
            "-x**-y**2",
            "a - b - c*d/e//f%g",
            "a|b^c&d<<e>>f+g",
            "-(-~+x)",
            "f()",
            "f(x, y=2, z=a==b)",
            "f(x,)(y)[z][a, b][c,].d.e(1.5)",
            "()",
            "(a,)",
            "(a, b)",
            "a, b",
            "a,",
            "[]",
            "[a, [b], (c), 'd', \"it's\"]",
            "a < b <= c == d != e > f >= g",
            "Symbol ('x') . args [ 0 ]",
            "True, False, None",
            "match + _ + type",
            "Add (Integer (2 )*Symbol ('x' ),Integer (3 ))",
            "x ",
            "f(a=1, b=c, )",
            "a**b**c*d",
            "f(True == a)",
            "nota",
            "x\t+ 1",
            "{}",
            "{a: b}",
            "x.subs({x: 1, 'y' : [2, {}], (a, b): f(z)**2,}, c)",
            "{a}",
            "{a, b + 1, }",
            "{{a, }: {b: c}}[d]",
        ];
        for text in good {
            let own = super::parse(text).unwrap_or_else(|| panic!("{text}"));
            assert_eq!(dump(&own), dump(&parser::parse_eval_fully(text)), "{text}");
        }
        let left = [
            "",
            "1_000",
            "0x1f",
            "007",
            "1j",
            "1.real",
            "1..real",
            ".5",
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
            "f(*a)",
            "f(x for x in y)",
            "f(a=1, b)",
            "f(__debug__=1)",
            "f(None=1)",
            "a[1:2]",
            "a[]",
            "{a := b}",
            "{a: b, c}",
            "{a, b: c}",
            "{a:: b}",
            "{,}",
            "{a b}",
            "{a: b",
            "{a",
            "{**a}",
            "{*a}",
            "{a: b for a in c}",
            "{a for a in c}",
            "x = 1",
            "x +",
            "x y",
            "(a",
            "a)",
            "f(,)",
            "(,)",
            "a <> b",
            "a := b",
            "é",
            "xé",
            "x # y",
            "x\n",
            "a.b.if",
            "a.1",
            "1if",
            "x@y",
        ];
        for text in left {
            assert!(super::parse(text).is_none(), "{text}");
        }
        assert!(super::parse(&"(".repeat(200)).is_none());
        assert!(super::parse(&"x+".repeat(2000)).is_none());
    }
}
