//! `sympy.physics.quantum.matrixutils`: matrices for `represent`. NumPy and
//! SciPy are not there, as in the recordings: only the `sympy` format works.

use super::{Module, Options, format_of, not_implemented};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::Tag;
use crate::matrices::expressions::kronecker::matrix_kronecker_product;
use crate::matrices::{Mat, MatClass, special};
use crate::numbers::s;
use crate::parsing::Obj;
use crate::parsing::eval::{Args, index, type_error, type_name};
use crate::parsing::matobj::{matrix, wrap};

pub(super) static MODULE: Module = Module {
    name: "matrixutils",
    function,
    ..Module::NONE
};

/// `Matrix(rows, cols, flat)`.
pub(crate) fn dense(rows: usize, cols: usize, flat: Vec<Expr>) -> Mat {
    Mat::new(MatClass::Dense, rows, cols, flat)
}

/// `zeros(rows, cols)`.
pub(crate) fn zeros(rows: usize, cols: usize) -> Mat {
    special::zeros(MatClass::Dense, rows, cols)
}

/// `eye(n)`.
pub(crate) fn eye(n: usize) -> Mat {
    special::eye(MatClass::Dense, n, n)
}

/// The matrix an object is; `NotPortedYet` for anything else.
pub(crate) fn to_mat(o: &Obj) -> Mat {
    matrix(o).unwrap_or_else(|| not_ported(format!("a {} for a matrix", type_name(o))))
}

/// `matrix_tensor_product(*product)`.
pub(crate) fn tensor_product(product: &[Mat]) -> Mat {
    matrix_kronecker_product(product)
}

/// A format other than `sympy` needs NumPy.
pub(crate) fn check_format(format: &str) {
    match format {
        "sympy" => {}
        "numpy" | "scipy.sparse" => raise(ErrorKind::ImportError, "no NumPy"),
        _ => not_implemented(format!("Invalid format: '{format}'")),
    }
}

/// `matrix_to_zero(e)`.
fn matrix_to_zero(o: &Obj) -> Obj {
    match matrix(o) {
        Some(m) if zeros(m.rows(), m.cols()) == m => Obj::Expr(s::zero()),
        _ => o.clone(),
    }
}

fn is_expr(o: &Obj) -> bool {
    matches!(o, Obj::Expr(e) if e.is_a(Tag::Expr))
}

fn size(o: &Obj) -> usize {
    match index(o).and_then(|i| i.as_i64()) {
        Some(i) if i >= 0 => i as usize,
        _ => not_ported("the size of a matrix"),
    }
}

fn function(name: &str, a: &Args) -> Option<Obj> {
    let options: &Options = &a.kw;
    if let Some(o) = super::packages("matrixutils", name, a) {
        return Some(o);
    }
    let bad = |o: &Obj| -> ! {
        type_error(format!(
            "Expected sympy/numpy/scipy.sparse matrix, got: {}",
            type_name(o)
        ))
    };
    Some(match (name, a.pos.as_slice()) {
        ("to_sympy", [m]) => match m {
            o if matrix(o).is_some() || is_expr(o) => o.clone(),
            o => bad(o),
        },
        ("flatten_scalar", [e]) => match matrix(e) {
            Some(m) if m.shape() == (1, 1) => Obj::Expr(m.nth(0)),
            _ => e.clone(),
        },
        ("matrix_dagger", [e]) => match matrix(e) {
            Some(m) => wrap(m.adjoint()),
            None => bad(e),
        },
        ("matrix_tensor_product", product) => wrap(tensor_product(
            &product.iter().map(to_mat).collect::<Vec<_>>(),
        )),
        ("matrix_eye", [n]) => {
            check_format(&format_of(options));
            wrap(eye(size(n)))
        }
        ("matrix_zeros", [m, n]) => {
            check_format(&format_of(options));
            wrap(zeros(size(m), size(n)))
        }
        ("matrix_to_zero", [e]) => matrix_to_zero(e),
        _ => return None,
    })
}
