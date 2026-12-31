//! The matrices of this package, held as expressions: every one that
//! `sympy.vector` keeps or returns is an `ImmutableDenseMatrix`. (The one
//! exception, `C.rotation_matrix(C)`, is a mutable `eye(3)`; see
//! `routes_core`.) These are [`Mat`]'s functions on such an [`Expr`].

use crate::expr::Expr;
use crate::matrices::{Mat, MatClass, special};

/// `ImmutableDenseMatrix(rows, cols, flat)`.
pub fn matrix(rows: usize, cols: usize, flat: Vec<Expr>) -> Expr {
    Mat::new(MatClass::ImmutableDense, rows, cols, flat).to_expr()
}

/// `isinstance(e, MatrixBase)`.
pub fn is_matrix(e: &Expr) -> bool {
    e.as_mat().is_some()
}

fn mat(m: &Expr) -> &Mat {
    m.as_mat().expect("a matrix")
}

/// `m.shape`.
pub fn shape(m: &Expr) -> (usize, usize) {
    mat(m).shape()
}

/// `m.flat()`.
pub fn flat(m: &Expr) -> Vec<Expr> {
    mat(m).flat()
}

/// `eye(n)`, immutable.
pub fn identity(n: usize) -> Expr {
    special::eye(MatClass::ImmutableDense, n, n).to_expr()
}

/// `m.T`.
pub fn transpose(m: &Expr) -> Expr {
    mat(m).transpose().to_expr()
}

/// `a * b` for two matrices.
pub fn mul(a: &Expr, b: &Expr) -> Expr {
    mat(a).matmul(mat(b)).to_expr()
}

/// `m.inv()`.
pub fn inverse(m: &Expr) -> Expr {
    mat(m).inv(None, false).to_expr()
}

/// `m.applyfunc(f)`.
pub fn map(m: &Expr, f: impl Fn(&Expr) -> Expr) -> Expr {
    mat(m).applyfunc(&mut |x| f(x)).to_expr()
}
