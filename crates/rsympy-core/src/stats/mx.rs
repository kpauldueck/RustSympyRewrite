//! What `sympy.stats` needs from `sympy.matrices`: one thin function each.
//!
//! A matrix here is an `ImmutableDenseMatrix` or a matrix expression
//! (`MatrixSymbol`, `MatMul`, ...); [`immutable`] makes one of what the
//! evaluator holds. The arithmetic functions take scalars too, and are then
//! those of `crate::ops`.

use crate::concrete::Limit;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions;
use crate::generated::ClassId as C;
use crate::matrices::expressions as mex;
use crate::matrices::reductions::{ISZERO, SIMPLIFY};
use crate::matrices::{self, Mat, MatClass, determinant};
use crate::numbers::s;
use crate::parsing::eval::sympify_expr;
use crate::parsing::pyobj::Obj;
use crate::parsing::{dispatch, matobj};
use crate::polys::poly::Poly;
use crate::polys::polyroots::{self, RootsOptions};
use crate::polys::polytools;
use crate::symbol::dummy;
use crate::{ops, sets};

fn mat(e: &Expr) -> &Mat {
    let missing = || {
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object is no explicit matrix", e.class_name()),
        )
    };
    e.as_mat().unwrap_or_else(missing)
}

/// Raises `NonSquareMatrixError`.
pub(crate) fn non_square() -> ! {
    raise(ErrorKind::NonSquareMatrixError, "The matrix is not square.")
}

/// Raises `ShapeError`.
pub(crate) fn shape_error() -> ! {
    matrices::shape_error("The shape is not that of a matrix here")
}

/// `isinstance(o, (Matrix, MatrixSymbol, ImmutableMatrix))`, as an
/// immutable one. (`Matrix` and `ImmutableMatrix` are the dense classes.)
pub(crate) fn immutable(o: &Obj) -> Option<Expr> {
    if let Some(m) = matobj::matrix(o) {
        if m.cls.is_sparse() {
            not_ported("a random variable with a sparse matrix");
        }
        return Some(m.convert(MatClass::ImmutableDense).to_expr());
    }
    match o {
        Obj::Expr(e) if is_matrix_symbol(e) => Some(e.clone()),
        _ => None,
    }
}

/// `ImmutableMatrix(list)` of a Python list of numbers or of rows.
pub(crate) fn from_list(o: &Obj) -> Expr {
    let args = crate::parsing::eval::Args::new(vec![o.clone()], vec![]);
    match matobj::new(MatClass::ImmutableDense, args) {
        Obj::Expr(e) => e,
        _ => unreachable!("an immutable matrix is a SymPy object"),
    }
}

/// `isinstance(e, ImmutableMatrix)`.
pub(crate) fn is_explicit(e: &Expr) -> bool {
    e.is_cls(C::ImmutableDenseMatrix)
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
pub(crate) fn shape(e: &Expr) -> (Expr, Expr) {
    mex::shape(e)
}

/// `e.tolist()` of an explicit matrix.
pub(crate) fn tolist(e: &Expr) -> Vec<Vec<Expr>> {
    mat(e).tolist()
}

/// `ImmutableMatrix(rows, cols, flat)`.
pub(crate) fn dense(rows: usize, cols: usize, flat: Vec<Expr>) -> Expr {
    Mat::new(MatClass::ImmutableDense, rows, cols, flat).to_expr()
}

/// `MatrixSymbol(name, n, m)`.
pub(crate) fn matrix_symbol(name: &str, n: &Expr, m: &Expr) -> Expr {
    mex::matrix_symbol(&crate::symbol::str(name), n, m)
}

/// `ImmutableMatrix(eye(n))`.
pub(crate) fn eye(n: usize) -> Expr {
    matrices::special::eye(MatClass::ImmutableDense, n, n).to_expr()
}

/// `a + b`.
pub(crate) fn add(a: &Expr, b: &Expr) -> Expr {
    ops::add(a, b)
}

/// `a - b`.
pub(crate) fn sub(a: &Expr, b: &Expr) -> Expr {
    ops::sub(a, b)
}

/// `a * b`.
pub(crate) fn mul(a: &Expr, b: &Expr) -> Expr {
    ops::mul(a, b)
}

/// `a / b`.
pub(crate) fn div(a: &Expr, b: &Expr) -> Expr {
    ops::div(a, b)
}

/// `-a`.
pub(crate) fn neg(a: &Expr) -> Expr {
    ops::neg(a)
}

/// `a ** b`.
pub(crate) fn pow(a: &Expr, b: &Expr) -> Expr {
    ops::pow(a, b)
}

/// `exp(a)`, of a matrix too.
pub(crate) fn exp(a: &Expr) -> Expr {
    functions::exp(a)
}

/// `m.exp()` for a 1x1 matrix: `exp(v)` of its eigenvalue `v`, with the basis
/// `[1]` on both sides. (Larger ones wait for `jordan_form`.)
pub(crate) fn matrix_exp(m: &Mat) -> Mat {
    if m.shape() != (1, 1) {
        not_ported("matrices: exp");
    }
    let e = m.get(0, 0);
    if e.has_cls(C::Float) {
        // jordan_form: nsimplify, and evalf after it
        not_ported("matrices: exp with Floats");
    }
    let value = if e.is_Rational() {
        e.clone()
    } else {
        eigenvalue(&e)
    };
    // The nullspace of m - value*eye(1) must be [1]. (The pivot search asks
    // simplify(e - value) == 0, which cancels a rational function.)
    let rest = ops::sub(&e, &value);
    if rest.is_zero() != Some(true) && polytools::cancel(&rest) != s::zero() {
        not_ported("matrices: exp, an eigenvalue that is not found to be one");
    }
    let mut r = functions::exp(&value);
    if e.is_real() == Some(true) {
        r = functions::re(&r);
    }
    Mat::new(m.cls, 1, 1, vec![r])
}

/// The key of `Matrix([[e]]).eigenvals()`: the root of `lamda - e`.
fn eigenvalue(e: &Expr) -> Expr {
    let x = dummy(Some("lamda"), &[]);
    let p = Poly::with_gens(&ops::sub(&x, e), std::slice::from_ref(&x));
    let roots = polyroots::roots(&p.expr(), &[], &RootsOptions::default());
    match roots.iter().next() {
        Some((v, _)) if roots.len() == 1 => v.clone(),
        _ => not_ported("matrices: eigenvals without roots"),
    }
}

/// `a[i, j]`.
pub(crate) fn item(a: &Expr, i: &Expr, j: &Expr) -> Expr {
    mex::getitem(a, i, j)
}

/// `MatrixElement(a, i, j)`.
pub(crate) fn element(a: &Expr, i: &Expr, j: &Expr) -> Expr {
    mex::matrix_element(a, i, j)
}

/// `besselk(nu, z)` (`sympy.functions.special.bessel`).
pub(crate) fn besselk(nu: &Expr, z: &Expr) -> Expr {
    functions::call(C::Besselk, vec![nu.clone(), z.clone()])
}

/// `a.inv()`.
pub(crate) fn inv(a: &Expr) -> Expr {
    match a.as_mat() {
        Some(m) => m.inv(None, false).to_expr(),
        None => mex::inverse(a),
    }
}

/// `a.det()` of an explicit matrix; `det(a)` of any.
pub(crate) fn det(a: &Expr) -> Expr {
    mex::det(a)
}

/// `a.transpose()` (`a.T`).
pub(crate) fn transpose(a: &Expr) -> Expr {
    mex::transpose_method(a)
}

/// `Inverse(a)`.
pub(crate) fn inverse_node(a: &Expr) -> Expr {
    mex::inverse_node(a)
}

/// `Transpose(a)`.
pub(crate) fn transpose_node(a: &Expr) -> Expr {
    mex::transpose_node(a)
}

/// `Trace(a)`.
pub(crate) fn trace_node(a: &Expr) -> Expr {
    mex::trace_node(a)
}

/// `Determinant(a)`.
pub(crate) fn determinant_node(a: &Expr) -> Expr {
    mex::determinant(a)
}

/// `ZeroMatrix(n, m)`.
pub(crate) fn zero_matrix(n: &Expr, m: &Expr) -> Expr {
    mex::special::zero_matrix(n, m)
}

/// `MatrixSet(n, m, S.Reals)`.
pub(crate) fn matrix_set(n: &Expr, m: &Expr) -> Expr {
    mex::others::matrix_set(n, m, &sets::reals())
}

/// `multigamma(x, p)` (`sympy.functions.special.gamma_functions`).
pub(crate) fn multigamma(x: &Expr, p: &Expr) -> Expr {
    // multigamma.eval always answers
    if p.is_positive() == Some(false) || p.is_integer() == Some(false) {
        raise(
            ErrorKind::ValueError,
            "Order parameter p must be positive integer.",
        );
    }
    let one = s::one();
    let k = crate::symbol::dummy(Some("k"), &[]);
    let half = ops::div(&ops::sub(&one, &k), &Expr::integer(2));
    let factor = functions::call(C::Gamma, vec![ops::add(x, &half)]);
    let product = crate::concrete::product(
        &factor,
        &[Limit::Seq(vec![
            Some(k),
            Some(one.clone()),
            Some(p.clone()),
        ])],
    );
    let quarter = ops::div(&ops::mul(p, &ops::sub(p, &one)), &Expr::integer(4));
    ops::mul(&ops::pow(&s::pi(), &quarter), &product).doit(&functions::Hints::default())
}

/// `a.is_diagonalizable()`.
pub(crate) fn is_diagonalizable(a: &Expr) -> bool {
    dispatch::method(&Obj::Expr(a.clone()), "is_diagonalizable", vec![], vec![]).truthy()
}

/// `a.diagonalize()`.
pub(crate) fn diagonalize(a: &Expr) -> (Expr, Expr) {
    let pair = dispatch::method(&Obj::Expr(a.clone()), "diagonalize", vec![], vec![]);
    let pair = dispatch::iterate(&pair);
    (sympify_expr(&pair[0]), sympify_expr(&pair[1]))
}

/// `a.eigenvals(multiple=True)`.
pub(crate) fn eigenvals(a: &Expr) -> Vec<Expr> {
    let multiple = vec![("multiple".to_string(), Obj::Bool(true))];
    let v = dispatch::method(&Obj::Expr(a.clone()), "eigenvals", vec![], multiple);
    dispatch::iterate(&v).iter().map(sympify_expr).collect()
}

/// `M` or `M + M.H`, hermitian; `None` if it is not square.
fn hermitian(a: &Expr) -> Option<Mat> {
    let m = mat(a);
    if m.is_hermitian() == Some(true) {
        return Some(m.clone());
    }
    m.is_square().then(|| m.add(&m.adjoint()))
}

/// `_is_positive_definite(a)` (`sympy/matrices/eigen.py`).
pub(crate) fn is_positive_definite(a: &Expr) -> Option<bool> {
    let Some(m) = hermitian(a) else {
        return Some(false);
    };
    if let Some(v) = m.fuzzy_positive_definite() {
        return Some(v);
    }
    // _is_positive_definite_GE
    let mut m = m.as_mutable();
    let n = m.rows();
    for i in 0..n {
        let pivot = m.get(i, i);
        let positive = pivot.is_positive();
        if positive != Some(true) {
            return positive;
        }
        if i + 1 == n {
            break;
        }
        for j in i + 1..n {
            let a = m.block(j..j + 1, i + 1..n).scalar_rmul(&pivot);
            let b = m.block(i..i + 1, i + 1..n).scalar_rmul(&m.get(j, i));
            m.copyin(j, i + 1, &a.sub(&b));
        }
    }
    Some(true)
}

/// `_is_positive_semidefinite(a)`.
pub(crate) fn is_positive_semidefinite(a: &Expr) -> Option<bool> {
    let Some(m) = hermitian(a) else {
        return Some(false);
    };
    // _fuzzy_positive_semidefinite
    let n = m.rows();
    let nonnegative = crate::assume::fuzzy_and((0..n).map(|i| m.get(i, i).is_nonnegative()));
    if nonnegative == Some(false) {
        return Some(false);
    }
    if nonnegative == Some(true) && m.is_diagonally_dominant(false) == Some(true) {
        return Some(true);
    }
    // _is_positive_semidefinite_cholesky: with complete pivoting
    let mut m = m.as_mutable();
    for k in 0..n {
        let diagonal: Vec<Expr> = (k..n).map(|i| m.get(i, i)).collect();
        let pivot = determinant::find_reasonable_pivot(&diagonal, ISZERO, SIMPLIFY);
        if pivot.assumed_nonzero {
            return None;
        }
        let Some((offset, value)) = pivot.at else {
            for i in k + 1..n {
                for j in k..n {
                    match m.get(i, j).is_zero() {
                        None => return None,
                        Some(false) => return Some(false),
                        Some(true) => {}
                    }
                }
            }
            return Some(true);
        };
        let first = m.get(k, k);
        if first.is_negative() == Some(true) || value.is_negative() == Some(true) {
            return Some(false);
        }
        if first.is_nonnegative() != Some(true) || value.is_nonnegative() != Some(true) {
            return None;
        }
        if offset > 0 {
            m.col_swap(k, k + offset);
            m.row_swap(k, k + offset);
        }
        let root = super::stochastic::sqrt(&m.get(k, k));
        m.set(k, k, root.clone());
        if k + 1 < n {
            let row = m.block(k..k + 1, k + 1..n).scalar_div(&root);
            m.copyin(k, k + 1, &row);
            let rest = m.block(k + 1..n, k + 1..n);
            let rest = rest.sub(&row.adjoint().matmul(&row));
            m.copyin(k + 1, k + 1, &rest);
        }
    }
    m.get(n - 1, n - 1).is_nonnegative()
}
