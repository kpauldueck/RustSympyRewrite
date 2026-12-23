//! `sympy.tensor.index_methods`: which indices of `Indexed` objects are
//! summed over in an expression, and which are left.

use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};

/// A key of what [`get_contraction_structure`] returns.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Key {
    /// `None`: the terms without summation.
    None,
    /// The summation indices.
    Indices(Vec<Expr>),
    /// A node with contractions in its arguments.
    Node(Expr),
}

/// A value of what [`get_contraction_structure`] returns.
#[derive(Clone, Debug)]
pub enum Value {
    /// A set of terms.
    Terms(Vec<Expr>),
    /// A Piecewise by itself, which is not supported yet in SymPy.
    Piecewise(Expr),
    /// The structures of the node's arguments.
    Nested(Vec<Structure>),
}

/// The dict [`get_contraction_structure`] returns.
pub type Structure = Vec<(Key, Value)>;

fn insert(set: &mut Vec<Expr>, items: impl IntoIterator<Item = Expr>) {
    for x in items {
        if !set.contains(&x) {
            set.push(x);
        }
    }
}

/// `a == b` for sets.
pub fn same_set(a: &[Expr], b: &[Expr]) -> bool {
    a.len() == b.len() && a.iter().all(|x| b.contains(x))
}

/// `_remove_repeated(inds)`: the unique indices (a set) and a tuple of all
/// that have been removed.
fn remove_repeated(inds: &[Expr]) -> (Vec<Expr>, Vec<Expr>) {
    let mut all = Vec::new();
    insert(&mut all, inds.iter().cloned());
    all.into_iter()
        .partition(|i| inds.iter().filter(|x| *x == i).count() == 1)
}

/// `_get_indices_Mul(expr, return_dummies=True)`, without the symmetries
/// (always `{}`).
fn indices_of_mul(e: &Expr) -> (Vec<Expr>, Vec<Expr>) {
    let inds: Vec<Expr> = e.args().iter().flat_map(get_indices).collect();
    remove_repeated(&inds)
}

/// `get_indices(expr)[0]`: the set of the outer indices of `expr`. (The
/// second value, about symmetries, is always `{}`.)
pub fn get_indices(e: &Expr) -> Vec<Expr> {
    let mut inds = Vec::new();
    if e.is_cls(C::Indexed) {
        return remove_repeated(&e.args()[1..]).0;
    }
    if e.is_cls(C::Idx) {
        return vec![e.clone()];
    }
    if e.is_a(Tag::Atom) || e.is_cls(C::Piecewise) {
        // FIXME: No support for Piecewise yet
        return inds;
    }
    if e.is_Mul() {
        return indices_of_mul(e).0;
    }
    if e.is_Add() {
        // allow broadcast of scalars
        let all: Vec<Vec<Expr>> = e.args().iter().map(get_indices).collect();
        let mut non_scalars = all.into_iter().filter(|x| !x.is_empty());
        let Some(first) = non_scalars.next() else {
            return inds;
        };
        if !non_scalars.all(|x| same_set(&x, &first)) {
            raise(
                ErrorKind::IndexConformanceException,
                format!("Indices are not consistent: {e}"),
            );
        }
        return first;
    }
    if e.is_Pow() || e.is_cls(C::Exp) {
        let (base, exp) = e.as_base_exp();
        insert(&mut inds, get_indices(&base));
        insert(&mut inds, get_indices(&exp));
        return inds;
    }
    if e.is_Function() {
        // Support ufunc like behaviour by returning indices from arguments.
        // Functions do not interpret repeated indices across arguments as
        // summation
        if e.args().is_empty() {
            raise(
                ErrorKind::UnboundLocalError,
                "cannot access local variable 'sym' where it is not associated with a value",
            );
        }
        for a in e.args() {
            insert(&mut inds, get_indices(a));
        }
        return inds;
    }
    no_indexed(e);
    inds
}

/// The last test: other nodes must not have Indexed objects.
fn no_indexed(e: &Expr) {
    if e.has_cls(C::Indexed) {
        raise(
            ErrorKind::NotImplementedError,
            format!("FIXME: No specialized handling of type {}", e.class_name()),
        );
    }
}

/// `not (None in d and len(d) == 1)`.
fn is_nontrivial(d: &Structure) -> bool {
    !matches!(&d[..], [(Key::None, _)])
}

/// `get_contraction_structure(expr)`: the terms by their summation indices.
pub fn get_contraction_structure(e: &Expr) -> Structure {
    let this = || Value::Terms(vec![e.clone()]);
    let key = |k: Vec<Expr>| match k.is_empty() {
        true => Key::None,
        false => Key::Indices(k),
    };
    let with_nested = |key: Key, parts: &[Expr]| {
        let nested: Vec<Structure> = parts
            .iter()
            .map(get_contraction_structure)
            .filter(is_nontrivial)
            .collect();
        let mut result = vec![(key, this())];
        if !nested.is_empty() {
            result.push((Key::Node(e.clone()), Value::Nested(nested)));
        }
        result
    };
    if e.is_cls(C::Indexed) {
        return vec![(key(remove_repeated(&e.args()[1..]).1), this())];
    }
    if e.is_a(Tag::Atom) {
        return vec![(Key::None, this())];
    }
    if e.is_Mul() {
        // recurse on every factor
        return with_nested(key(indices_of_mul(e).1), e.args());
    }
    if e.is_Pow() || e.is_cls(C::Exp) {
        // recurse in base and exp separately. If either has internal
        // contractions we must include ourselves as a key in the returned
        // dict
        let (b, x) = e.as_base_exp();
        return with_nested(Key::None, &[b, x]);
    }
    if e.is_Add() {
        // Note: we just collect all terms with identical summation indices,
        // We do nothing to identify equivalent terms here, as this would
        // require substitutions or pattern matching in expressions of
        // unknown complexity.
        let mut result: Structure = Vec::new();
        for term in e.args() {
            for (k, new) in get_contraction_structure(term) {
                let Some((_, old)) = result.iter_mut().find(|r| r.0 == k) else {
                    result.push((k, new));
                    continue;
                };
                match (old, new) {
                    (Value::Terms(old), Value::Terms(new)) => insert(old, new),
                    (Value::Nested(_), Value::Nested(_)) => raise(
                        ErrorKind::TypeError,
                        "unsupported operand type(s) for |=: 'list' and 'list'",
                    ),
                    _ => raise(ErrorKind::TypeError, "unsupported operand type(s) for |="),
                }
            }
        }
        return result;
    }
    if e.is_cls(C::Piecewise) {
        // FIXME: No support for Piecewise yet
        return vec![(Key::None, Value::Piecewise(e.clone()))];
    }
    if e.is_Function() {
        // Collect non-trivial contraction structures in each argument. We do
        // not report repeated indices in separate arguments as a contraction
        return with_nested(Key::None, e.args());
    }
    no_indexed(e);
    vec![(Key::None, this())]
}
