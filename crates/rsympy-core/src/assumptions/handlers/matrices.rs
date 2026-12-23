//! `sympy.assumptions.handlers.matrices`: `Q.symmetric`, `Q.invertible` and
//! the other predicates of matrices.

use super::Handled;
use crate::error::not_ported;
use crate::expr::Expr;
use crate::generated_assumptions::H;

/// The handlers of `Q.hermitian` and `Q.antihermitian` for a `MatrixBase`.
pub fn hermitian_matrix(_: &Expr, _anti: bool) -> Handled {
    not_ported("Q.hermitian of a matrix")
}

pub fn run(h: H, _: &Expr, _a: &Expr) -> Handled {
    not_ported(format!("the assumptions handler {h:?}"))
}
