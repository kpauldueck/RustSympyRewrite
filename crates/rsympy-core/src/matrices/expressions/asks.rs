//! What `ask` answers about a matrix without assumptions, for the few
//! questions the matrix expressions ask themselves
//! (`sympy/assumptions/handlers/matrices.py`).

use super::*;

/// `ask(Q.integer(e))`.
pub fn integer(e: &Expr) -> Option<bool> {
    match e.is_integer() {
        None if !e.is_Symbol() => not_ported("ask(Q.integer(...))"),
        v => v,
    }
}

/// `ask(Q.diagonal(e))`.
pub fn diagonal(e: &Expr) -> Option<bool> {
    let (r, c) = shape(e);
    let is = |n: i64| r == Expr::integer(n) && c == Expr::integer(n);
    let small = is(0) || is(1);
    match e.cls() {
        C::MatMul => {
            let all = || {
                as_coeff_matrices(e)
                    .1
                    .iter()
                    .all(|m| diagonal(m) == Some(true))
            };
            (small || all()).then_some(true)
        }
        C::MatPow => {
            if integer(e.arg(1)) != Some(true) {
                return None;
            }
            match e.arg(1).is_negative() {
                Some(false) => diagonal(e.arg(0)),
                Some(true) if invertible(e.arg(0)) == Some(true) => diagonal(e.arg(0)),
                Some(true) => None,
                None => not_ported("ask(~Q.negative(...))"),
            }
        }
        C::MatAdd => e
            .args()
            .iter()
            .all(|a| diagonal(a) == Some(true))
            .then_some(true),
        C::MatrixSymbol => small.then_some(true),
        C::OneMatrix => Some(is(1)),
        C::MatInverse | C::MatTranspose => diagonal(e.arg(0)),
        C::MatrixSlice if small => Some(true),
        C::MatrixSlice if e.arg(1) != e.arg(2) => None,
        C::MatrixSlice => diagonal(e.arg(0)),
        C::DiagonalMatrix | C::DiagMatrix | C::Identity | C::ZeroMatrix => Some(true),
        _ => None,
    }
}

/// `ask(Q.invertible(e))`.
pub fn invertible(e: &Expr) -> Option<bool> {
    if let Some(m) = e.as_mat() {
        use crate::matrices::reductions::{ISZERO, SIMPLIFY};
        return Some(m.is_square() && m.rank(ISZERO, SIMPLIFY) == m.rows());
    }
    let square = || is_square(e) == Some(true);
    match e.cls() {
        C::MatMul => {
            let (_, m) = as_coeff_mmul(e);
            if m.args().iter().all(|a| invertible(a) == Some(true)) {
                return Some(true);
            }
            m.args()
                .iter()
                .any(|a| invertible(a) == Some(false))
                .then_some(false)
        }
        C::MatPow => {
            if integer(e.arg(1)) == Some(true) && e.arg(1).is_negative() == Some(false) {
                invertible(e.arg(0))
            } else {
                None
            }
        }
        C::MatAdd => None,
        C::Identity | C::GenericIdentity | C::MatInverse => Some(true),
        C::ZeroMatrix | C::GenericZeroMatrix => Some(false),
        C::OneMatrix => Some(e.arg(0).is_cls(C::One) && e.arg(1).is_cls(C::One)),
        C::MatTranspose => invertible(e.arg(0)),
        C::MatrixSlice => {
            if e.arg(1) == e.arg(2) {
                invertible(e.arg(0))
            } else {
                None
            }
        }
        C::BlockDiagMatrix => {
            if blockmatrix::row_sizes(e) != blockmatrix::col_sizes(e) {
                return None;
            }
            crate::assume::fuzzy_and(e.args().iter().map(invertible))
        }
        C::BlockMatrix if !square() => Some(false),
        C::BlockMatrix => blockmatrix::ask_invertible(e),
        _ if is_matrix(e) => (!square()).then_some(false),
        _ => not_ported("ask(Q.invertible(...))"),
    }
}
