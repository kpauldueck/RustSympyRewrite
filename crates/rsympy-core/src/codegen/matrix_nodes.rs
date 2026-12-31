//! `sympy.codegen.matrix_nodes`: `MatrixSolve`.

use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::ops;

/// `MatrixSolve(matrix, vector)`: the solution of `matrix*x = vector`.
pub fn matrix_solve(matrix: &Expr, vector: &Expr) -> Expr {
    super::ast::token(C::MatrixSolve, vec![matrix.clone(), vector.clone()])
}

/// `MatrixSolve._eval_derivative(x)`.
pub(crate) fn eval_derivative(e: &Expr, x: &Expr) -> Expr {
    let (a, b) = (e.arg(0), e.arg(1));
    let change = ops::mul(&a.diff(x), &matrix_solve(a, b));
    matrix_solve(a, &ops::sub(&b.diff(x), &change))
}
