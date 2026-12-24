//! `sympy.simplify.epathtools`: reaching into nested expressions by a path
//! such as `/*/[0]/Symbol`.
//!
//! A path is a sequence of selectors, each after a `/`. A selector says
//! which children to go on with: `*` for all, `[1]` or `[1:5:2]` for those
//! at a Python index or slice, `Symbol|int` for those of a class, `name?`
//! for those with an attribute. A class or attribute can be followed by an
//! index. SymPy's paths also go through lists and tuples, so [`EPath`]
//! works on anything that implements [`PathValue`].
//!
//! Ported from SymPy 1.14 (BSD licence, see `oracle/suite/LICENSE-SYMPY`).

use crate::compare::{as_ordered_factors, as_ordered_terms};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated_mro::MRO_NAMES;

/// A value a path can go through.
pub trait PathValue: Clone {
    /// The items to go on with, or `None` for a value that has none.
    fn items(&self) -> Option<Vec<Self>>;
    /// Whether `apply` leaves this value alone (`Basic.is_Atom`).
    fn is_leaf(&self) -> bool;
    /// The same kind of value with other items.
    fn rebuild(&self, items: Vec<Self>) -> Self;
    /// `hasattr(self, name)`.
    fn has_attribute(&self, name: &str) -> bool;
    /// Whether a class called `name` is in `type(self).mro()`.
    fn has_type(&self, name: &str) -> bool;
}

/// Whether the class of `e` or one of its superclasses is called `name`.
pub fn class_is_called(e: &Expr, name: &str) -> bool {
    // (an undefined function's class is a subclass of its row's, AppliedUndef)
    e.class_name() == name || MRO_NAMES[e.cls() as usize].contains(&name)
}

/// The args of `e` in printing order.
pub fn ordered_args(e: &Expr) -> Vec<Expr> {
    if e.is_Add() {
        as_ordered_terms(e, None)
    } else if e.is_Mul() {
        as_ordered_factors(e, None)
    } else {
        e.args().to_vec()
    }
}

impl PathValue for Expr {
    fn items(&self) -> Option<Vec<Expr>> {
        Some(ordered_args(self))
    }

    fn is_leaf(&self) -> bool {
        self.is_Atom()
    }

    fn rebuild(&self, items: Vec<Expr>) -> Expr {
        self.func(items)
    }

    fn has_attribute(&self, name: &str) -> bool {
        crate::parsing::has_attribute(self, name)
    }

    fn has_type(&self, name: &str) -> bool {
        class_is_called(self, name)
    }
}

/// The index or slice of a selector.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Span {
    All,
    Index(i64),
    Slice(Option<i64>, Option<i64>, Option<i64>),
}

impl Span {
    /// The positions it picks from `len` items: `None` for an index out of
    /// range.
    fn positions(self, len: usize) -> Option<Vec<usize>> {
        let n = len as i64;
        match self {
            Span::All => Some((0..len).collect()),
            Span::Index(i) => {
                let i = if i < 0 { i.saturating_add(n) } else { i };
                (0..n).contains(&i).then(|| vec![i as usize])
            }
            Span::Slice(start, stop, step) => {
                let step = step.unwrap_or(1);
                if step == 0 {
                    raise(ErrorKind::ValueError, "slice step cannot be zero");
                }
                // slice.indices(len)
                let (low, high) = if step > 0 { (0, n) } else { (-1, n - 1) };
                let clamp = |i: i64| (if i < 0 { i.saturating_add(n) } else { i }).clamp(low, high);
                let (first, last) = if step > 0 { (low, high) } else { (high, low) };
                let mut i = start.map_or(first, clamp);
                let stop = stop.map_or(last, clamp);
                let mut out = Vec::new();
                while if step > 0 { i < stop } else { i > stop } {
                    out.push(i as usize);
                    i = i.saturating_add(step);
                }
                Some(out)
            }
        }
    }
}

/// One step of a path.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Selector {
    attributes: Vec<String>,
    types: Vec<String>,
    span: Span,
}

/// `int(text)`.
fn parse_int(text: &str) -> i64 {
    let t = text.trim();
    let digits = t.strip_prefix(['-', '+']).unwrap_or(t);
    if digits.is_empty() || !digits.chars().all(|c| c.is_ascii_digit()) {
        if digits.contains('_') || !digits.is_ascii() {
            not_ported("an EPath with an unusual int literal");
        }
        raise(
            ErrorKind::ValueError,
            format!("invalid literal for int() with base 10: {text:?}"),
        );
    }
    t.parse()
        .unwrap_or_else(|_| not_ported("an EPath with a huge index"))
}

impl Selector {
    fn parse(selector: &str) -> Selector {
        let selector = selector.trim();
        if selector.is_empty() {
            raise(ErrorKind::ValueError, "empty selector");
        }
        let end = selector
            .find(|c: char| !(c.is_alphanumeric() || matches!(c, '_' | '|' | '?')))
            .unwrap_or(selector.len());
        let (names, rest) = selector.split_at(end);
        let (mut attributes, mut types) = (Vec::new(), Vec::new());
        if !names.is_empty() {
            for name in names.split('|') {
                match name.strip_suffix('?') {
                    _ if name.is_empty() => raise(ErrorKind::ValueError, "empty element"),
                    Some(attribute) => attributes.push(attribute.to_string()),
                    None => types.push(name.to_string()),
                }
            }
        }
        Selector {
            attributes,
            types,
            span: Selector::parse_span(rest),
        }
    }

    /// The part of a selector after the names.
    fn parse_span(text: &str) -> Span {
        if text.is_empty() || text == "*" {
            return Span::All;
        }
        let trailing = || -> ! { raise(ErrorKind::ValueError, "trailing characters in selector") };
        let Some(text) = text.strip_prefix('[') else {
            trailing()
        };
        let Some((inside, rest)) = text.split_once(']') else {
            raise(ErrorKind::ValueError, "expected ']', got EOL");
        };
        let span = if inside.contains(':') {
            let parts: Vec<Option<i64>> = inside
                .splitn(4, ':')
                .map(|t| (!t.is_empty()).then(|| parse_int(t)))
                .collect();
            match parts[..] {
                [start, stop] => Span::Slice(start, stop, None),
                [start, stop, step] => Span::Slice(start, stop, step),
                _ => raise(
                    ErrorKind::TypeError,
                    "slice expected at most 3 arguments, got 4",
                ),
            }
        } else {
            Span::Index(parse_int(inside))
        };
        if !rest.is_empty() {
            trailing();
        }
        span
    }

    /// `EPath._has(value, attrs, types)`.
    fn accepts<V: PathValue>(&self, value: &V) -> bool {
        let (attributes, types) = (&self.attributes, &self.types);
        attributes.is_empty() && types.is_empty()
            || !attributes.is_empty() && attributes.iter().all(|a| value.has_attribute(a))
            || types.iter().any(|t| value.has_type(t))
    }
}

/// `EPath(path)`: a compiled path.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EPath {
    path: String,
    selectors: Vec<Selector>,
}

impl EPath {
    /// `EPath(path)` for a string.
    pub fn new(path: &str) -> EPath {
        if path.is_empty() {
            raise(ErrorKind::ValueError, "empty EPath");
        }
        let Some(rest) = path.strip_prefix('/') else {
            raise(ErrorKind::NotImplementedError, "non-root EPath");
        };
        EPath {
            path: path.to_string(),
            selectors: rest.split('/').map(Selector::parse).collect(),
        }
    }

    /// `self._epath`, one `(attributes, types, span)` for each step.
    pub fn steps(&self) -> impl Iterator<Item = (&[String], &[String], Span)> {
        (self.selectors.iter()).map(|s| (s.attributes.as_slice(), s.types.as_slice(), s.span))
    }

    /// The text the path was made from.
    pub fn path(&self) -> &str {
        &self.path
    }

    /// `EPath.apply(expr, func)`: `value` with `f` applied to the parts the
    /// path selects.
    pub fn apply<V: PathValue>(&self, value: &V, f: &dyn Fn(&V) -> V) -> V {
        fn go<V: PathValue>(path: &[Selector], value: &V, f: &dyn Fn(&V) -> V) -> V {
            let Some((selector, path)) = path.split_first() else {
                return f(value);
            };
            if value.is_leaf() {
                return value.clone();
            }
            let Some(mut items) = value.items() else {
                return value.clone();
            };
            for i in selector.span.positions(items.len()).unwrap_or_default() {
                if selector.accepts(&items[i]) {
                    items[i] = go(path, &items[i], f);
                }
            }
            value.rebuild(items)
        }
        go(&self.selectors, value, f)
    }

    /// `EPath.select(expr)`: the parts of `value` the path selects.
    pub fn select<V: PathValue>(&self, value: &V) -> Vec<V> {
        fn go<V: PathValue>(path: &[Selector], value: &V, out: &mut Vec<V>) {
            let Some((selector, path)) = path.split_first() else {
                out.push(value.clone());
                return;
            };
            let Some(items) = value.items() else { return };
            for i in selector.span.positions(items.len()).unwrap_or_default() {
                if selector.accepts(&items[i]) {
                    go(path, &items[i], out);
                }
            }
        }
        let mut out = Vec::new();
        go(&self.selectors, value, &mut out);
        out
    }
}

/// `repr(epath)`.
impl std::fmt::Display for EPath {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "EPath({})", crate::py::repr_str(&self.path))
    }
}
