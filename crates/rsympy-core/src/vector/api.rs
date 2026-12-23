//! What the field functions use of the vector classes.

use crate::error::not_ported;
use crate::expr::Expr;
use crate::functions::Hints;
use crate::py::PyDict;

/// `e.doit()`.
pub(crate) fn doit(e: &Expr) -> Expr {
    e.doit(&Hints::default())
}

pub(crate) fn base_vectors(_sys: &Expr) -> [Expr; 3] {
    not_ported("vector: base_vectors")
}

pub(crate) fn base_scalars(_sys: &Expr) -> [Expr; 3] {
    not_ported("vector: base_scalars")
}

pub(crate) fn lame_coefficients(_sys: &Expr) -> [Expr; 3] {
    not_ported("vector: lame_coefficients")
}

pub(crate) fn origin(_sys: &Expr) -> Expr {
    not_ported("vector: origin")
}

pub(crate) fn position_wrt(_p: &Expr, _other: &Expr) -> Expr {
    not_ported("vector: position_wrt")
}

pub(crate) fn parent(_obj: &Expr) -> Option<Expr> {
    not_ported("vector: parent")
}

pub(crate) fn scalar_map(_sys: &Expr, _other: &Expr) -> PyDict<Expr, Expr> {
    not_ported("vector: scalar_map")
}

pub(crate) fn rotate(_sys: &Expr, _other: &Expr, _v: &[Expr; 3]) -> Vec<Expr> {
    not_ported("vector: rotate")
}

pub(crate) fn new_coord_sys(_name: &str) -> Expr {
    not_ported("vector: new_coord_sys")
}

pub(crate) fn system_of(_base: &Expr) -> Expr {
    not_ported("vector: system_of")
}

pub(crate) fn vector_zero() -> Expr {
    not_ported("vector: vector_zero")
}

pub(crate) fn dyadic_zero() -> Expr {
    not_ported("vector: dyadic_zero")
}

pub(crate) fn vector_add(_args: Vec<Expr>) -> Expr {
    not_ported("vector: vector_add")
}

pub(crate) fn new_cross(_a: &Expr, _b: &Expr) -> Expr {
    not_ported("vector: new_cross")
}

pub(crate) fn new_dot(_a: &Expr, _b: &Expr) -> Expr {
    not_ported("vector: new_dot")
}

pub(crate) fn dot(_a: &Expr, _b: &Expr) -> Expr {
    not_ported("vector: dot")
}

pub(crate) fn cross(_a: &Expr, _b: &Expr) -> Expr {
    not_ported("vector: cross")
}

pub(crate) fn outer(_a: &Expr, _b: &Expr) -> Expr {
    not_ported("vector: outer")
}

pub(crate) fn separate(_v: &Expr) -> PyDict<Expr, Expr> {
    not_ported("vector: separate")
}

pub(crate) fn components(_v: &Expr) -> PyDict<Expr, Expr> {
    not_ported("vector: components")
}

pub(crate) fn to_matrix(_v: &Expr, _sys: &Expr) -> [Expr; 3] {
    not_ported("vector: to_matrix")
}

pub(crate) fn magnitude(_v: &Expr) -> Expr {
    not_ported("vector: magnitude")
}

pub(crate) fn normalize(_v: &Expr) -> Expr {
    not_ported("vector: normalize")
}

pub(crate) fn projection(_v: &Expr, _other: &Expr) -> Expr {
    not_ported("vector: projection")
}

pub(crate) fn equals(_a: &Expr, _b: &Expr) -> bool {
    not_ported("vector: equals")
}

pub(crate) fn simplify(_v: &Expr) -> Expr {
    not_ported("vector: simplify")
}
