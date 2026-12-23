//! `sympy.tensor.indexed`: the constructors of `IndexedBase`, `Indexed` and
//! `Idx`. (The strides and the offset of an `IndexedBase`, which are not
//! among its args, are not ported.)

use crate::assume::fuzzy_not;
use crate::construct::raw;
use crate::containers::tuple;
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::ops;

/// `IndexedBase(label, shape)` for a SymPy label; `shape` is a Tuple.
pub fn indexed_base(label: &Expr, shape: Option<Expr>) -> Expr {
    let mut args = vec![label.clone()];
    args.extend(shape);
    raw(C::IndexedBase, args)
}

/// `Indexed(base, *indices)`.
pub fn indexed(base: &Expr, indices: Vec<Expr>) -> Expr {
    if indices.is_empty() {
        raise(
            ErrorKind::IndexException,
            "Indexed needs at least one index.",
        );
    }
    let base = if base.is_a(Tag::Symbol) {
        indexed_base(base, None)
    } else if base.is_cls(C::IndexedBase) {
        base.clone()
    } else if matches!(base.cls(), C::Tuple | C::Dict | C::Range) {
        crate::error::not_ported("Indexed of a container")
    } else {
        raise(
            ErrorKind::TypeError,
            "The base can only be replaced with a string, Symbol, IndexedBase or an object with \
             a method for getting items (i.e. an object with a `__getitem__` method).",
        )
    };
    let mut args = indices;
    args.insert(0, base);
    raw(C::Indexed, args)
}

/// `base[indices]`; `sequence` tells whether the index was a sequence.
pub fn getitem(base: &Expr, indices: Vec<Expr>, sequence: bool) -> Expr {
    let shape = base.args().get(1).map_or(0, |s| s.args().len());
    if shape > 0 && shape != if sequence { indices.len() } else { 1 } {
        raise(ErrorKind::IndexException, "Rank mismatch.");
    }
    indexed(base, indices)
}

/// `Idx(label, range)`, where `range` is an expression or a Tuple.
pub fn idx(label: &Expr, range: Option<&Expr>) -> Expr {
    let type_error = |m: &str| raise(ErrorKind::TypeError, m);
    if label.is_Number() {
        if label.is_integer() != Some(true) {
            type_error("Index is not an integer number.");
        }
        return label.clone();
    }
    if label.is_integer() != Some(true) {
        type_error("Idx object requires an integer label.");
    }
    let mut args = vec![label.clone()];
    match range {
        None => {}
        Some(r) if r.is_cls(C::Tuple) => {
            if r.args().len() != 2 {
                raise(
                    ErrorKind::ValueError,
                    format!(
                        "Idx range tuple must have length 2, but got {}",
                        r.args().len()
                    ),
                );
            }
            for bound in r.args() {
                if bound.is_integer() == Some(false)
                    && !matches!(bound.cls(), C::Infinity | C::NegativeInfinity)
                {
                    type_error("Idx object requires integer bounds.");
                }
            }
            args.push(r.clone());
        }
        Some(r) if r.is_a(Tag::Expr) => {
            if !r.is_cls(C::Infinity) && fuzzy_not(r.is_integer()) == Some(true) {
                type_error("Idx object requires an integer dimension.");
            }
            args.push(tuple(vec![s::zero(), ops::sub(r, &s::one())]));
        }
        Some(r) if r.truthy() => {
            type_error("The range must be an ordered iterable or integer SymPy expression.")
        }
        Some(_) => {}
    }
    raw(C::Idx, args)
}
