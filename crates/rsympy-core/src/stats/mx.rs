//! What `sympy.stats` needs from `sympy.matrices`: one thin function each.
//!
//! A matrix here is an `ImmutableDenseMatrix` or a matrix expression
//! (`MatrixSymbol`, `MatMul`, ...); [`immutable`] makes one of what the
//! evaluator holds. The arithmetic functions take scalars too, and are then
//! those of `crate::ops`.

use crate::error::not_ported;
use crate::expr::Expr;
use crate::ops;
use crate::parsing::pyobj::Obj;

fn missing(what: &str) -> ! {
    not_ported(format!("matrices: {what}"))
}

/// Raises `NonSquareMatrixError`.
pub(crate) fn non_square() -> ! {
    missing("NonSquareMatrixError")
}

/// Raises `ShapeError`.
pub(crate) fn shape_error() -> ! {
    missing("ShapeError")
}

/// `isinstance(o, (Matrix, MatrixSymbol, ImmutableMatrix))`, as an
/// immutable one.
pub(crate) fn immutable(o: &Obj) -> Option<Expr> {
    match o {
        Obj::Expr(e) if is_explicit(e) || is_matrix_symbol(e) => Some(e.clone()),
        _ => None,
    }
}

/// `ImmutableMatrix(list)` of a Python list of numbers or of rows.
pub(crate) fn from_list(_o: &Obj) -> Expr {
    missing("ImmutableMatrix")
}

/// `isinstance(e, ImmutableMatrix)`.
pub(crate) fn is_explicit(_e: &Expr) -> bool {
    false
}

/// `isinstance(e, MatrixSymbol)`.
pub(crate) fn is_matrix_symbol(e: &Expr) -> bool {
    e.is_instance("sympy.matrices.expressions.matexpr.MatrixSymbol")
}

/// `e.is_Matrix`.
pub(crate) fn is_matrix(e: &Expr) -> bool {
    e.is_Matrix()
}

/// `e.shape`.
pub(crate) fn shape(_e: &Expr) -> (Expr, Expr) {
    missing("shape")
}

/// `e.tolist()` of an explicit matrix.
pub(crate) fn tolist(_e: &Expr) -> Vec<Vec<Expr>> {
    missing("tolist")
}

/// `ImmutableMatrix(rows, cols, flat)`.
pub(crate) fn dense(_rows: usize, _cols: usize, _flat: Vec<Expr>) -> Expr {
    missing("ImmutableMatrix")
}

/// `MatrixSymbol(name, n, m)`.
pub(crate) fn matrix_symbol(_name: &str, _n: &Expr, _m: &Expr) -> Expr {
    missing("MatrixSymbol")
}

/// `ImmutableMatrix(eye(n))`.
pub(crate) fn eye(_n: usize) -> Expr {
    missing("eye")
}

/// `a + b`.
pub(crate) fn add(a: &Expr, b: &Expr) -> Expr {
    if is_matrix(a) || is_matrix(b) {
        missing("+");
    }
    ops::add(a, b)
}

/// `a - b`.
pub(crate) fn sub(a: &Expr, b: &Expr) -> Expr {
    if is_matrix(a) || is_matrix(b) {
        missing("-");
    }
    ops::sub(a, b)
}

/// `a * b`.
pub(crate) fn mul(a: &Expr, b: &Expr) -> Expr {
    if is_matrix(a) || is_matrix(b) {
        missing("*");
    }
    ops::mul(a, b)
}

/// `a / b`.
pub(crate) fn div(a: &Expr, b: &Expr) -> Expr {
    if is_matrix(a) || is_matrix(b) {
        missing("/");
    }
    ops::div(a, b)
}

/// `-a`.
pub(crate) fn neg(a: &Expr) -> Expr {
    if is_matrix(a) {
        missing("-");
    }
    ops::neg(a)
}

/// `a ** b`.
pub(crate) fn pow(a: &Expr, b: &Expr) -> Expr {
    if is_matrix(a) {
        missing("**");
    }
    ops::pow(a, b)
}

/// `exp(a)`.
pub(crate) fn exp(a: &Expr) -> Expr {
    if is_matrix(a) {
        missing("exp");
    }
    crate::functions::exp(a)
}

/// `a[i, j]`.
pub(crate) fn item(_a: &Expr, _i: &Expr, _j: &Expr) -> Expr {
    missing("indexing")
}

/// `MatrixElement(a, i, j)`.
pub(crate) fn element(_a: &Expr, _i: &Expr, _j: &Expr) -> Expr {
    missing("MatrixElement")
}

/// `besselk(nu, z)` (`sympy.functions.special.bessel`).
pub(crate) fn besselk(_nu: &Expr, _z: &Expr) -> Expr {
    not_ported("special functions: besselk")
}

/// `a.inv()`.
pub(crate) fn inv(_a: &Expr) -> Expr {
    missing("inv")
}

/// `a.det()` of an explicit matrix; `det(a)` of any.
pub(crate) fn det(_a: &Expr) -> Expr {
    missing("det")
}

/// `a.transpose()` (`a.T`).
pub(crate) fn transpose(_a: &Expr) -> Expr {
    missing("transpose")
}

/// `Inverse(a)`.
pub(crate) fn inverse_node(_a: &Expr) -> Expr {
    missing("Inverse")
}

/// `Transpose(a)`.
pub(crate) fn transpose_node(_a: &Expr) -> Expr {
    missing("Transpose")
}

/// `Trace(a)`.
pub(crate) fn trace_node(_a: &Expr) -> Expr {
    missing("Trace")
}

/// `Determinant(a)`.
pub(crate) fn determinant_node(_a: &Expr) -> Expr {
    missing("Determinant")
}

/// `ZeroMatrix(n, m)`.
pub(crate) fn zero_matrix(_n: &Expr, _m: &Expr) -> Expr {
    missing("ZeroMatrix")
}

/// `MatrixSet(n, m, S.Reals)`.
pub(crate) fn matrix_set(_n: &Expr, _m: &Expr) -> Expr {
    missing("MatrixSet")
}

/// `multigamma(x, p)` (`sympy.functions.special.gamma_functions`).
pub(crate) fn multigamma(_x: &Expr, _p: &Expr) -> Expr {
    not_ported("special functions: multigamma")
}

/// `a.is_diagonalizable()`.
pub(crate) fn is_diagonalizable(_a: &Expr) -> bool {
    missing("is_diagonalizable")
}

/// `a.diagonalize()`.
pub(crate) fn diagonalize(_a: &Expr) -> (Expr, Expr) {
    missing("diagonalize")
}

/// `a.is_positive_definite`.
pub(crate) fn is_positive_definite(_a: &Expr) -> Option<bool> {
    missing("is_positive_definite")
}

/// `a.is_positive_semidefinite`.
pub(crate) fn is_positive_semidefinite(_a: &Expr) -> Option<bool> {
    missing("is_positive_semidefinite")
}

/// `a.eigenvals(multiple=True)`.
pub(crate) fn eigenvals(_a: &Expr) -> Vec<Expr> {
    missing("eigenvals")
}
