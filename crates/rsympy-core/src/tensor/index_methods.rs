//! `sympy.tensor.index_methods`: which indices of an expression are summed
//! over and which stay.
//!
//! The sets of SymPy are vectors in first-seen order here.

use crate::basic::{Pattern, has};
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::py::PyDict;

use super::indexed::indices;

/// `_unique_and_repeated(inds)`, in the order of first appearance.
pub fn unique_and_repeated(inds: &[Expr]) -> (Vec<Expr>, Vec<Expr>) {
    let mut uniq: PyDict<Expr, bool> = PyDict::new();
    for i in inds {
        let repeated = uniq.contains_key(i);
        uniq.insert(i.clone(), !repeated);
    }
    let pick = |unique: bool| {
        uniq.iter()
            .filter(|(_, u)| **u == unique)
            .map(|(i, _)| i.clone())
            .collect()
    };
    (pick(true), pick(false))
}

/// `_get_indices_Mul(expr, return_dummies=True)`: the outer indices and the
/// repeated ones. (The dict of symmetries SymPy returns too is empty: no
/// case of `get_indices` puts anything in it.)
pub fn get_indices_mul(expr: &Expr) -> (Vec<Expr>, Vec<Expr>) {
    let inds: Vec<Expr> = expr.args().iter().flat_map(get_indices).collect();
    unique_and_repeated(&inds)
}

fn union(mut a: Vec<Expr>, b: Vec<Expr>) -> Vec<Expr> {
    for i in b {
        if !a.contains(&i) {
            a.push(i);
        }
    }
    a
}

fn same_set(a: &[Expr], b: &[Expr]) -> bool {
    a.len() == b.len() && a.iter().all(|i| b.contains(i))
}

fn unhandled(expr: &Expr) -> ! {
    raise(
        ErrorKind::NotImplementedError,
        format!(
            "FIXME: No specialized handling of type {}",
            expr.class_name()
        ),
    )
}

fn is_power(expr: &Expr) -> bool {
    expr.is_Pow() || Pattern::Class(C::Exp).isinstance(expr)
}

fn has_indexed(expr: &Expr) -> bool {
    has(expr, &[Pattern::Class(C::Indexed)])
}

/// The set of `get_indices(expr)`: the outer indices, the ones that are not
/// summed over. (The second value SymPy returns is always `{}`.)
pub fn get_indices(expr: &Expr) -> Vec<Expr> {
    if expr.is_cls(C::Indexed) {
        unique_and_repeated(indices(expr)).0
    } else if expr.is_cls(C::Idx) {
        vec![expr.clone()]
    } else if expr.is_Atom() {
        vec![]
    } else if expr.is_Mul() {
        get_indices_mul(expr).0
    } else if expr.is_Add() {
        // _get_indices_Add: allow broadcast of scalars
        let inds: Vec<Vec<Expr>> = expr.args().iter().map(get_indices).collect();
        let mut non_scalars = inds.into_iter().filter(|x| !x.is_empty());
        let Some(first) = non_scalars.next() else {
            return vec![];
        };
        if !non_scalars.all(|x| same_set(&x, &first)) {
            raise(
                ErrorKind::IndexConformanceException,
                format!("Indices are not consistent: {expr}"),
            );
        }
        first
    } else if is_power(expr) {
        // _get_indices_Pow
        let (base, exp) = expr.as_base_exp();
        union(get_indices(&base), get_indices(&exp))
    } else if expr.is_cls(C::Piecewise) {
        vec![]
    } else if expr.is_a(Tag::Function) {
        if expr.args().is_empty() {
            raise(
                ErrorKind::UnboundLocalError,
                "cannot access local variable 'sym'",
            );
        }
        expr.args().iter().map(get_indices).fold(vec![], union)
    } else if !has_indexed(expr) {
        vec![]
    } else {
        unhandled(expr)
    }
}

/// A key of [`Structure`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Key {
    /// `None`: no summation.
    None,
    /// The summation indices.
    Indices(Vec<Expr>),
    /// An expression with contractions inside.
    Expr(Expr),
}

/// A value of [`Structure`].
#[derive(Clone, Debug, PartialEq)]
pub enum Terms {
    /// A set of expressions.
    Set(Vec<Expr>),
    /// The structures of the deeper contractions.
    Nested(Vec<Structure>),
    /// The expression itself, not in a set (a `Piecewise`).
    Plain(Expr),
}

/// What [`get_contraction_structure`] returns, a dict.
#[derive(Clone, Debug, Default)]
pub struct Structure(pub PyDict<Key, Terms>);

impl PartialEq for Structure {
    fn eq(&self, other: &Structure) -> bool {
        self.0.len() == other.0.len() && self.0.iter().all(|(k, v)| other.0.get(k) == Some(v))
    }
}

impl Structure {
    fn one(key: Key, terms: Terms) -> Structure {
        Structure([(key, terms)].into_iter().collect())
    }

    /// `None in d and len(d) == 1`.
    fn is_trivial(&self) -> bool {
        self.0.len() == 1 && self.0.contains_key(&Key::None)
    }
}

/// `get_contraction_structure(expr)`.
pub fn get_contraction_structure(expr: &Expr) -> Structure {
    let set = |key: Key| Structure::one(key, Terms::Set(vec![expr.clone()]));
    let key = |dummies: Vec<Expr>| {
        if dummies.is_empty() {
            Key::None
        } else {
            Key::Indices(dummies)
        }
    };
    let with_nested = |mut result: Structure, parts: &[Expr]| {
        let nested: Vec<Structure> = parts
            .iter()
            .map(get_contraction_structure)
            .filter(|d| !d.is_trivial())
            .collect();
        if !nested.is_empty() {
            result
                .0
                .insert(Key::Expr(expr.clone()), Terms::Nested(nested));
        }
        result
    };
    if expr.is_cls(C::Indexed) {
        set(key(unique_and_repeated(indices(expr)).1))
    } else if expr.is_Atom() {
        set(Key::None)
    } else if expr.is_Mul() {
        with_nested(set(key(get_indices_mul(expr).1)), expr.args())
    } else if is_power(expr) {
        let (b, e) = expr.as_base_exp();
        with_nested(set(Key::None), &[b, e])
    } else if expr.is_Add() {
        let mut result = Structure::default();
        for term in expr.args() {
            for (k, v) in get_contraction_structure(term).0 {
                let Some(old) = result.0.get_mut(&k) else {
                    result.0.insert(k, v);
                    continue;
                };
                // result[key] |= d[key]
                match (old, v) {
                    (Terms::Set(a), Terms::Set(b)) => *a = union(std::mem::take(a), b),
                    _ => raise(
                        ErrorKind::TypeError,
                        "unsupported operand type(s) for |=",
                    ),
                }
            }
        }
        result
    } else if expr.is_cls(C::Piecewise) {
        Structure::one(Key::None, Terms::Plain(expr.clone()))
    } else if expr.is_a(Tag::Function) {
        with_nested(set(Key::None), expr.args())
    } else if !has_indexed(expr) {
        set(Key::None)
    } else {
        unhandled(expr)
    }
}
