//! `sympy.matrices.expressions`: matrices without explicit entries.
//!
//! A matrix expression is an ordinary node with the args SymPy gives it.
//! This module has what every class answers (`shape`, `doit`, `_entry`,
//! `_eval_transpose`, ...), with one `match` on the class for each method;
//! the constructors and `canonicalize` rules are in the other files.
//!
//! An explicit immutable matrix is a matrix expression too, and is answered
//! for by [`Mat`].

pub mod asks;
pub mod blockmatrix;
pub(crate) mod derivatives;
pub mod hadamard;
pub mod kronecker;
pub mod matadd;
pub mod matmul;
pub mod matpow;
pub(crate) mod named;
pub mod others;
pub(crate) mod permutation;
pub mod special;

use crate::construct::raw;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::Hints;
use crate::generated::{ClassId as C, Tag};
use crate::matrices::{Mat, MatClass, py_sum};
use crate::numbers::s;
use crate::ops;

pub use matadd::mat_add;
pub use matmul::{as_coeff_matrices, as_coeff_mmul, mat_mul};
pub use matpow::mat_pow;
pub use others::{
    adjoint_node, determinant, inverse_node, matrix_element, matrix_symbol, trace_node,
    transpose_node,
};

/// `isinstance(e, MatrixExpr)`, which explicit immutable matrices are too.
pub fn is_matrix(e: &Expr) -> bool {
    e.is_a(Tag::MatrixExpr)
}

/// `e.is_MatrixExpr`: `DenseMatrix` says `False`.
pub fn is_matrix_expr(e: &Expr) -> bool {
    is_matrix(e) && !e.is_cls(C::ImmutableDenseMatrix)
}

pub(crate) fn is_explicit(e: &Expr) -> bool {
    e.as_mat().is_some()
}

/// `isinstance(e, MatPow)`.
pub(crate) fn is_matpow(e: &Expr) -> bool {
    matches!(e.cls(), C::MatPow | C::MatInverse)
}

/// `isinstance(e, ZeroMatrix)`.
pub(crate) fn is_zero_matrix(e: &Expr) -> bool {
    matches!(e.cls(), C::ZeroMatrix | C::GenericZeroMatrix)
}

/// `isinstance(e, BlockMatrix)`.
pub(crate) fn is_block(e: &Expr) -> bool {
    matches!(e.cls(), C::BlockMatrix | C::BlockDiagMatrix)
}

/// `MatrixSymbol.name`.
pub fn name(e: &Expr) -> String {
    match e.arg(0).name() {
        Some(n) => n.to_string(),
        None => raise(ErrorKind::AttributeError, "name"),
    }
}

/// `x == True` for the answer of a comparison.
pub(crate) fn is_true(e: &Expr) -> bool {
    *e == s::true_()
}

pub(crate) fn is_false(e: &Expr) -> bool {
    *e == s::false_()
}

pub(crate) fn number(n: usize) -> Expr {
    Expr::integer(n as i64)
}

/// Python's `min(r, c)`, or `None` where it raises `TypeError`.
fn py_min(r: &Expr, c: &Expr) -> Option<Expr> {
    let lt = ops::lt(c, r);
    if is_true(&lt) {
        Some(c.clone())
    } else if is_false(&lt) {
        Some(r.clone())
    } else {
        None
    }
}

/// `diagonal_length` of `DiagonalMatrix` and `DiagonalOf`.
pub(crate) fn diagonal_length(arg: &Expr) -> Option<Expr> {
    let (r, c) = shape(arg);
    match (r.is_Integer(), c.is_Integer()) {
        (true, true) => py_min(&r, &c),
        (true, false) => Some(r),
        (false, true) => Some(c),
        _ if r == c => Some(r),
        _ => py_min(&r, &c),
    }
}

/// `e.shape`.
pub fn shape(e: &Expr) -> (Expr, Expr) {
    if e.info().area
        && let Some(s) = crate::stats::matrix::shape(e)
    {
        return s;
    }
    // (MatrixSolve, of an area, has its own `shape` below)
    if !e.is_cls(C::MatrixSolve) {
        e.check_own("shape");
    }
    if let Some(m) = e.as_mat() {
        return (number(m.rows()), number(m.cols()));
    }
    let arg = |i: usize| e.arg(i).clone();
    match e.cls() {
        C::MatrixSymbol => (arg(1), arg(2)),
        C::ZeroMatrix | C::OneMatrix | C::FunctionMatrix | C::MatrixSet => (arg(0), arg(1)),
        C::Identity | C::DFT | C::IDFT => (arg(0), arg(0)),
        C::GenericIdentity | C::GenericZeroMatrix => raise(
            ErrorKind::TypeError,
            format!("{} does not have a specified shape", e.class_name()),
        ),
        C::MatAdd
        | C::HadamardProduct
        | C::MatPow
        | C::MatInverse
        | C::DiagonalMatrix
        | C::MatrixPermute
        | C::Factorization
        | C::LofLU
        | C::UofLU
        | C::LofCholesky
        | C::UofCholesky
        | C::QofQR
        | C::RofQR
        | C::EigenVectors
        | C::EigenValues
        | C::UofSVD
        | C::SofSVD
        | C::VofSVD => shape(e.arg(0)),
        C::ElementwiseApplyFunction | C::MatrixSolve => shape(e.arg(1)),
        C::HadamardPower => {
            if e.arg(0).is_Matrix() {
                shape(e.arg(0))
            } else {
                shape(e.arg(1))
            }
        }
        C::MatMul => {
            let m: Vec<&Expr> = e.args().iter().filter(|a| a.is_Matrix()).collect();
            (rows(m[0]), cols(m[m.len() - 1]))
        }
        C::MatTranspose | C::MatAdjoint => {
            let (r, c) = shape(e.arg(0));
            (c, r)
        }
        C::KroneckerProduct => {
            let (mut r, mut c) = shape(e.arg(0));
            for m in &e.args()[1..] {
                r = ops::mul(&r, &rows(m));
                c = ops::mul(&c, &cols(m));
            }
            (r, c)
        }
        C::BlockMatrix | C::BlockDiagMatrix => blockmatrix::shape(e),
        C::DiagonalOf => {
            let m = diagonal_length(e.arg(0))
                .unwrap_or_else(|| not_ported("DiagonalOf.shape without a length"));
            (m, s::one())
        }
        C::DiagMatrix => {
            let (r, c) = shape(e.arg(0));
            let dim = if r.is_cls(C::One) { c } else { r };
            (dim.clone(), dim)
        }
        C::MatrixSlice => {
            let size = |x: &Expr| {
                let n = ops::sub(x.arg(1), x.arg(0));
                if x.arg(2).is_cls(C::One) {
                    n
                } else {
                    crate::functions::call(C::Floor, vec![ops::div(&n, x.arg(2))])
                }
            };
            (size(e.arg(1)), size(e.arg(2)))
        }
        C::PermutationMatrix => {
            let n = number(permutation::array(e).len());
            (n.clone(), n)
        }
        C::CompanionMatrix => {
            let n = number(named::companion_size(e));
            (n.clone(), n)
        }
        _ if e.info().area => not_ported(format!("{}.shape", e.class_name())),
        _ if is_matrix(e) => raise(ErrorKind::NotImplementedError, ""),
        _ => raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'shape'", e.class_name()),
        ),
    }
}

pub fn rows(e: &Expr) -> Expr {
    shape(e).0
}

pub fn cols(e: &Expr) -> Expr {
    shape(e).1
}

/// Whether `e.rows` and `e.cols` are Python's ints: an explicit matrix's
/// are, and most classes give the ones of an arg.
pub fn int_shape(e: &Expr) -> (bool, bool) {
    let swap = |(a, b)| (b, a);
    match e.cls() {
        C::MatTranspose | C::MatAdjoint => swap(int_shape(e.arg(0))),
        C::MatPow | C::MatInverse | C::HadamardPower | C::MatAdd | C::HadamardProduct => {
            int_shape(e.arg(0))
        }
        C::ElementwiseApplyFunction | C::MatrixSolve => int_shape(e.arg(1)),
        C::MatMul => {
            let mut m = e.args().iter().filter(|a| is_matrix(a));
            let first = m.next().expect("a matrix");
            (
                int_shape(first).0,
                int_shape(m.next_back().unwrap_or(first)).1,
            )
        }
        C::KroneckerProduct | C::BlockDiagMatrix => {
            let all: Vec<_> = e.args().iter().map(int_shape).collect();
            (all.iter().all(|s| s.0), all.iter().all(|s| s.1))
        }
        C::BlockMatrix => {
            let blocks = e.arg(0).as_mat().expect("the blocks");
            (
                (0..blocks.rows()).all(|i| int_shape(&blocks.get(i, 0)).0),
                (0..blocks.cols()).all(|j| int_shape(&blocks.get(0, j)).1),
            )
        }
        C::PermutationMatrix | C::CompanionMatrix => (true, true),
        c if named::is_factorization(c) => int_shape(e.arg(0)),
        C::MatrixPermute => int_shape(e.arg(0)),
        _ => {
            let int = e.as_mat().is_some_and(|m| !m.integer_size);
            (int, int)
        }
    }
}

/// `e.is_square`.
pub fn is_square(e: &Expr) -> Option<bool> {
    if matches!(e.cls(), C::Identity | C::GenericIdentity) {
        return Some(true);
    }
    if let Some(m) = e.as_mat() {
        return Some(m.is_square());
    }
    let (r, c) = shape(e);
    // isinstance(rows, Integer) and isinstance(cols, Integer)
    if r.is_Integer() && c.is_Integer() && int_shape(e) == (false, false) {
        Some(r == c)
    } else {
        (r == c).then_some(true)
    }
}

/// `e._is_shape_symbolic()`.
pub fn is_shape_symbolic(e: &Expr) -> bool {
    let (r, c) = shape(e);
    !r.is_Integer() || !c.is_Integer()
}

/// `e.is_Identity`.
pub fn is_identity(e: &Expr) -> Option<bool> {
    if let Some(m) = e.as_mat() {
        return Some(m.is_identity());
    }
    match e.cls() {
        C::Identity | C::GenericIdentity => Some(true),
        C::OneMatrix => Some(is_true(&special::is_1x1(e))),
        C::BlockMatrix | C::BlockDiagMatrix => Some(blockmatrix::is_identity(e)),
        C::PermutationMatrix => Some(crate::combinatorics::perm::is_identity(permutation::array(
            e,
        ))),
        _ if is_matrix(e) => None,
        _ => Some(false),
    }
}

/// `cls._check_dim(dim)`.
pub(crate) fn check_dim(dim: &Expr) {
    // check_assumptions(dim, integer=True, nonnegative=True)
    let mut ok = Some(true);
    if dim.is_Float() {
        ok = Some(false);
    } else {
        for v in [dim.is_integer(), dim.is_nonnegative()] {
            match v {
                Some(true) => {}
                Some(false) => {
                    ok = Some(false);
                    break;
                }
                None => ok = None,
            }
        }
    }
    if ok == Some(false) {
        raise(
            ErrorKind::ValueError,
            format!("The dimension specification {dim} should be a nonnegative integer."),
        );
    }
}

// ---------------------------------------------------------------------------
// doit

pub(crate) fn is_deep(hints: &Hints) -> bool {
    crate::derivative::is_deep(hints)
}

pub(crate) fn shallow() -> Hints {
    Hints::flags(&[("deep", false)])
}

/// The args, evaluated if `hints` say `deep`.
fn doit_args(e: &Expr, hints: &Hints) -> Vec<Expr> {
    if is_deep(hints) {
        e.args().iter().map(|a| a.doit(hints)).collect()
    } else {
        e.args().to_vec()
    }
}

/// `e.doit()`.
pub fn doit(e: &Expr) -> Expr {
    e.doit(&Hints::default())
}

/// `e.doit(**hints)` for a matrix expression, or a `Trace`, `Determinant`,
/// `Permanent`, `DotProduct` or `MatrixElement`.
pub(crate) fn doit_with(e: &Expr, hints: &Hints) -> Expr {
    if let Some(m) = e.as_mat() {
        return m.applyfunc(&mut |x| x.doit(hints)).to_expr();
    }
    let deep = is_deep(hints);
    let first = || {
        if deep {
            e.arg(0).doit(hints)
        } else {
            e.arg(0).clone()
        }
    };
    match e.cls() {
        C::MatrixSymbol
        | C::Identity
        | C::GenericIdentity
        | C::ZeroMatrix
        | C::GenericZeroMatrix
        | C::DiagonalMatrix
        | C::DiagonalOf
        | C::BlockMatrix
        | C::BlockDiagMatrix
        | C::MatrixSlice
        | C::FunctionMatrix
        | C::DFT
        | C::IDFT
        | C::CompanionMatrix => {
            // Basic.doit
            if deep && !e.args().is_empty() {
                construct(e, doit_args(e, hints))
            } else {
                e.clone()
            }
        }
        // Basic.doit
        C::MatrixSolve => match deep {
            true => crate::codegen::ast::rebuild(e, doit_args(e, hints)),
            false => e.clone(),
        },
        C::MatAdd => matadd::canonicalize(&mat_add(doit_args(e, hints))),
        C::MatMul => matmul::canonicalize(&mat_mul(doit_args(e, hints))),
        C::MatPow => matpow::doit(e, hints),
        C::KroneckerProduct => {
            kronecker::canonicalize(&kronecker::kronecker_product_new(doit_args(e, hints)))
        }
        C::HadamardProduct => hadamard::doit(e, hints),
        C::OneMatrix => special::one_matrix(doit_args(e, hints), true),
        C::MatInverse => {
            if hints.get("inv_expand") == Some(&crate::functions::HintValue::Bool(false)) {
                return e.clone();
            }
            inverse(&first())
        }
        C::MatTranspose => {
            let arg = first();
            crate::functions::eval_transpose_of(&arg).unwrap_or_else(|| transpose_node(&arg))
        }
        C::MatAdjoint => crate::functions::adjoint(&first()),
        C::MatTrace => {
            let arg = e.arg(0);
            if deep {
                let arg = arg.doit(hints);
                eval_trace(&arg).unwrap_or_else(|| trace_node(&arg))
            } else if is_explicit(arg) {
                trace(arg)
            } else {
                trace_node(arg)
            }
        }
        C::MatDeterminant => eval_determinant(&first()),
        C::MatPermanent => match e.arg(0).as_mat() {
            Some(m) => m.per(),
            None => e.clone(),
        },
        C::MatrixElement => {
            let v = doit_args(e, hints);
            getitem(&v[0], &v[1], &v[2])
        }
        C::DotProduct => others::dot_product_doit(e),
        C::DiagMatrix => others::diag_matrix_doit(e),
        C::ElementwiseApplyFunction => others::elementwise_doit(e, hints),
        // (HadamardPower)
        C::HadamardPower if deep => {
            let v = doit_args(e, hints);
            hadamard::hadamard_power_new(&v[0], &v[1])
        }
        C::HadamardPower => e.clone(),
        C::PermutationMatrix => permutation::doit(e),
        C::MatrixPermute => permutation::permute_doit(e, deep, hints),
        c if named::is_factorization(c) => {
            if deep {
                raw(e.cls(), doit_args(e, hints))
            } else {
                e.clone()
            }
        }
        _ => not_ported(format!("{}.doit", e.class_name())),
    }
}

/// `e.func(*args)`.
pub(crate) fn construct(e: &Expr, args: Vec<Expr>) -> Expr {
    try_construct(e.cls(), args)
        .unwrap_or_else(|| not_ported(format!("{}.func(*args)", e.class_name())))
}

/// `cls(*args)` for a class of this package.
pub(crate) fn try_construct(cls: C, args: Vec<Expr>) -> Option<Expr> {
    let count = |low: usize, high: usize| {
        if !(low..=high).contains(&args.len()) {
            raise(
                ErrorKind::TypeError,
                "__new__() takes another number of positional arguments",
            );
        }
    };
    let one = || {
        count(1, 1);
        &args[0]
    };
    Some(match cls {
        C::MatAdd => mat_add(args),
        C::MatMul => mat_mul(args),
        C::MatPow => {
            count(2, 2);
            mat_pow(&args[0], &args[1])
        }
        C::MatInverse => {
            count(1, 2);
            let e = others::inverse_node(&args[0]);
            if args.len() == 2 {
                raw(C::MatInverse, vec![e.arg(0).clone(), args[1].clone()])
            } else {
                e
            }
        }
        C::MatrixSymbol => {
            count(3, 3);
            matrix_symbol(&args[0], &args[1], &args[2])
        }
        C::MatrixElement => {
            count(3, 3);
            matrix_element(&args[0], &args[1], &args[2])
        }
        C::MatTranspose | C::MatAdjoint | C::DiagonalMatrix | C::DiagonalOf => {
            // MatrixExpr.__new__ takes any args
            raw(cls, args)
        }
        C::MatTrace => trace_node(one()),
        C::MatDeterminant => determinant(one()),
        C::MatPermanent => others::permanent(one()),
        C::Identity => special::identity(one()),
        C::GenericIdentity | C::GenericZeroMatrix => {
            count(0, 0);
            raw(cls, args)
        }
        C::ZeroMatrix => {
            count(2, 2);
            special::zero_matrix(&args[0], &args[1])
        }
        C::OneMatrix => {
            count(2, 2);
            special::one_matrix(args, false)
        }
        C::HadamardProduct => hadamard::hadamard_product_new(args),
        C::HadamardPower => {
            count(2, 2);
            hadamard::hadamard_power_new(&args[0], &args[1])
        }
        C::KroneckerProduct => kronecker::kronecker_product_new(args),
        C::BlockMatrix => blockmatrix::block_matrix_of(one()),
        C::BlockDiagMatrix => raw(cls, args),
        C::DiagMatrix => others::diag_matrix(one()),
        C::MatrixSlice => {
            count(3, 3);
            others::matrix_slice_of(&args[0], &args[1], &args[2])
        }
        C::FunctionMatrix => {
            count(3, 3);
            others::function_matrix(&args[0], &args[1], &args[2])
        }
        C::DotProduct => {
            count(2, 2);
            others::dot_product(&args[0], &args[1])
        }
        C::ElementwiseApplyFunction => {
            count(2, 2);
            others::elementwise(&args[0], &args[1])
        }
        C::MatrixSet => {
            count(3, 3);
            others::matrix_set(&args[0], &args[1], &args[2])
        }
        C::PermutationMatrix => permutation::matrix(one()),
        C::CompanionMatrix => named::companion(one()),
        C::DFT | C::IDFT => named::fourier(cls, one()),
        C::MatrixPermute => {
            count(2, 3);
            permutation::permute(&args[0], &args[1], args.get(2).unwrap_or(&s::zero()))
        }
        // MatrixExpr.__new__ takes any args
        c if named::is_factorization(c) => raw(cls, args),
        C::ImmutableDenseMatrix | C::ImmutableSparseMatrix => {
            return explicit_from_args(cls, &args);
        }
        _ => return None,
    })
}

/// An immutable matrix from its own `args`.
pub(crate) fn explicit_from_args(cls: C, args: &[Expr]) -> Option<Expr> {
    let [r, c, entries] = args else {
        return None;
    };
    let size = |e: &Expr| {
        e.is_Integer()
            .then(|| e.p().as_usize())
            .flatten()
            .unwrap_or_else(|| raise(ErrorKind::ValueError, format!("{e} is not an integer")))
    };
    let (r, c) = (size(r), size(c));
    match (cls, entries.cls()) {
        (C::ImmutableDenseMatrix, C::Tuple) => {
            if entries.args().len() != r * c {
                raise(
                    ErrorKind::ValueError,
                    "List length should be equal to rows*columns",
                );
            }
            Some(Mat::new(MatClass::ImmutableDense, r, c, entries.args().to_vec()).to_expr())
        }
        (C::ImmutableSparseMatrix, C::Tuple) if entries.args().len() == r * c => {
            Some(Mat::new(MatClass::ImmutableSparse, r, c, entries.args().to_vec()).to_expr())
        }
        (C::ImmutableSparseMatrix, C::Dict) => {
            let items = crate::containers::dict_items(entries)
                .into_iter()
                .map(|(k, v)| ((size(k.arg(0)), size(k.arg(1))), v))
                .collect::<Vec<_>>();
            if items.iter().any(|((i, j), _)| *i >= r || *j >= c) {
                raise(
                    ErrorKind::ValueError,
                    "The location is out of the designated range",
                );
            }
            Some(Mat::from_dok(MatClass::ImmutableSparse, r, c, items).to_expr())
        }
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// the `_eval_` methods

/// `transpose(e)`: `Transpose(e).doit(deep=False)`.
pub fn transpose(e: &Expr) -> Expr {
    transpose_node(e).doit(&shallow())
}

/// `e.transpose()`.
pub fn transpose_method(e: &Expr) -> Expr {
    match e.as_mat() {
        Some(m) => m.transpose().to_expr(),
        None => transpose(e),
    }
}

/// `e._eval_transpose()`.
pub(crate) fn eval_transpose(e: &Expr) -> Option<Expr> {
    if let Some(m) = e.as_mat() {
        return Some(m.transpose().to_expr());
    }
    let map = |f: fn(&Expr) -> Expr| e.args().iter().map(f).collect::<Vec<_>>();
    Some(match e.cls() {
        C::MatAdd => doit(&mat_add(map(transpose))),
        C::MatMul => {
            let (coeff, m) = as_coeff_matrices(e);
            let mut v = vec![coeff];
            v.extend(m.iter().rev().map(transpose));
            doit(&mat_mul(v))
        }
        C::MatPow => mat_pow(&transpose_method(e.arg(0)), e.arg(1)),
        C::MatInverse => inverse_node(&transpose_method(e.arg(0))),
        C::MatTranspose => e.arg(0).clone(),
        C::MatAdjoint => crate::functions::conjugate(e.arg(0)),
        C::Identity | C::GenericIdentity | C::DiagMatrix => e.clone(),
        C::ZeroMatrix => special::zero_matrix(e.arg(1), e.arg(0)),
        C::OneMatrix => special::one_matrix(vec![e.arg(1).clone(), e.arg(0).clone()], false),
        C::HadamardProduct => hadamard::hadamard_product_new(map(transpose)),
        C::HadamardPower => hadamard::hadamard_power_new(&transpose(e.arg(0)), e.arg(1)),
        C::KroneckerProduct => doit(&kronecker::kronecker_product_new(map(transpose))),
        C::BlockDiagMatrix => raw(C::BlockDiagMatrix, map(transpose_method)),
        C::BlockMatrix => {
            let b = blockmatrix::blocks(e);
            let t = b.like(b.rows(), b.cols(), |i, j| transpose(&b.get(i, j)));
            blockmatrix::block_matrix(&t.transpose())
        }
        C::ElementwiseApplyFunction => {
            others::elementwise(e.arg(0), &doit(&transpose_node(e.arg(1))))
        }
        C::PermutationMatrix => permutation::inverse(e),
        // Trace: self
        C::MatTrace => e.clone(),
        _ => transpose_node(e),
    })
}

/// `e._eval_conjugate()`.
pub(crate) fn eval_conjugate(e: &Expr) -> Option<Expr> {
    if let Some(m) = e.as_mat() {
        return Some(m.conjugate().to_expr());
    }
    let conjugate = crate::functions::conjugate;
    Some(match e.cls() {
        C::MatPow => mat_pow(&conjugate(e.arg(0)), e.arg(1)),
        C::MatInverse => inverse_node(&conjugate(e.arg(0))),
        C::MatTranspose => crate::functions::adjoint(e.arg(0)),
        C::MatAdjoint => transpose_method(e.arg(0)),
        C::Identity | C::GenericIdentity | C::ZeroMatrix | C::GenericZeroMatrix | C::OneMatrix => {
            e.clone()
        }
        C::KroneckerProduct => doit(&kronecker::kronecker_product_new(
            e.args().iter().map(conjugate).collect(),
        )),
        _ => adjoint_node(&transpose_node(e)),
    })
}

/// `e._eval_adjoint()`.
pub(crate) fn eval_adjoint(e: &Expr) -> Option<Expr> {
    if let Some(m) = e.as_mat() {
        return Some(m.adjoint().to_expr());
    }
    let adjoint = crate::functions::adjoint;
    Some(match e.cls() {
        C::MatAdd => doit(&mat_add(e.args().iter().map(adjoint).collect())),
        C::MatMul => doit(&mat_mul(e.args().iter().rev().map(adjoint).collect())),
        C::MatPow => mat_pow(&adjoint(e.arg(0)), e.arg(1)),
        C::MatInverse => inverse_node(&adjoint(e.arg(0))),
        C::MatTranspose => crate::functions::conjugate(e.arg(0)),
        C::MatAdjoint => e.arg(0).clone(),
        C::Identity | C::GenericIdentity => e.clone(),
        C::ZeroMatrix => special::zero_matrix(e.arg(1), e.arg(0)),
        C::OneMatrix => special::one_matrix(vec![e.arg(1).clone(), e.arg(0).clone()], false),
        C::KroneckerProduct => doit(&kronecker::kronecker_product_new(
            e.args().iter().map(adjoint).collect(),
        )),
        C::BlockMatrix => blockmatrix::block_matrix(&blockmatrix::blocks(e).adjoint()),
        C::BlockDiagMatrix => blockmatrix::block_matrix(&blockmatrix::blocks(e).adjoint()),
        C::PermutationMatrix => permutation::inverse(e),
        _ => adjoint_node(e),
    })
}

/// `e.inverse()`.
pub fn inverse(e: &Expr) -> Expr {
    if let Some(m) = e.as_mat() {
        if !m.is_square() {
            crate::matrices::non_square();
        }
        // _eval_inverse(): the method defaults to GE, or LDL for a sparse one
        let method = if m.cls.is_sparse() { "LDL" } else { "GE" };
        return m.inv(Some(method), false).to_expr();
    }
    if !is_matrix(e) {
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'inverse'", e.class_name()),
        );
    }
    if is_square(e) == Some(false) {
        raise(
            ErrorKind::NonSquareMatrixError,
            "Inverse of non-square matrix",
        );
    }
    let singular = || -> ! {
        raise(
            ErrorKind::NonInvertibleMatrixError,
            "Matrix det == 0; not invertible.",
        )
    };
    match e.cls() {
        C::MatInverse => e.arg(0).clone(),
        C::MatPow => mat_pow(e.arg(0), &ops::neg(e.arg(1))),
        C::MatMul => {
            let square = |a: &Expr| !is_matrix(a) || is_square(a) == Some(true);
            if !e.args().iter().all(square) {
                return inverse_node(e);
            }
            let v = e
                .args()
                .iter()
                .rev()
                .map(|a| {
                    if is_matrix(a) {
                        inverse(a)
                    } else {
                        ops::pow(a, &s::negative_one())
                    }
                })
                .collect();
            doit(&mat_mul(v))
        }
        C::Identity | C::GenericIdentity => e.clone(),
        C::ZeroMatrix | C::GenericZeroMatrix => singular(),
        C::OneMatrix => {
            let c = special::is_1x1(e);
            if is_true(&c) {
                special::identity(&s::one())
            } else if is_false(&c) {
                singular()
            } else {
                inverse_node(e)
            }
        }
        C::KroneckerProduct => {
            let factors =
                || kronecker::kronecker_product_new(e.args().iter().map(inverse).collect());
            crate::error::catch_kind(ErrorKind::ShapeError, factors)
                .unwrap_or_else(|| inverse_node(e))
        }
        C::BlockDiagMatrix => {
            if !e.args().iter().all(|m| is_square(m) == Some(true)) {
                singular();
            }
            raw(C::BlockDiagMatrix, e.args().iter().map(inverse).collect())
        }
        C::PermutationMatrix => permutation::inverse(e),
        C::DFT => named::fourier(C::IDFT, e.arg(0)),
        C::IDFT => named::fourier(C::DFT, e.arg(0)),
        _ => inverse_node(e),
    }
}

/// `e._eval_power(exp)`.
pub(crate) fn eval_power(e: &Expr, exp: &Expr) -> Expr {
    let singular = || {
        if is_true(&ops::lt(exp, &s::zero())) {
            raise(
                ErrorKind::NonInvertibleMatrixError,
                "Matrix det == 0; not invertible",
            );
        }
    };
    match e.cls() {
        C::Identity | C::GenericIdentity => e.clone(),
        C::ZeroMatrix | C::GenericZeroMatrix => {
            singular();
            e.clone()
        }
        C::OneMatrix => {
            if is_true(&special::is_1x1(e)) {
                return special::identity(&s::one());
            }
            singular();
            if asks::integer(exp) == Some(true) {
                return ops::mul(&ops::pow(e.arg(0), &ops::sub(exp, &s::one())), e);
            }
            mat_pow(e, exp)
        }
        C::PermutationMatrix => match exp.is_Integer() {
            true => permutation::doit(&permutation::power(e, &exp.p())),
            false => not_ported("a power of a Permutation that is no Integer"),
        },
        _ => mat_pow(e, exp),
    }
}

/// `trace(e)`: `Trace(e).doit()`.
pub fn trace(e: &Expr) -> Expr {
    doit(&trace_node(e))
}

/// `e._eval_trace()`.
fn eval_trace(e: &Expr) -> Option<Expr> {
    if let Some(m) = e.as_mat() {
        return Some(m.trace());
    }
    Some(match e.cls() {
        C::MatAdd => doit(&crate::add::add(e.args().iter().map(trace).collect())),
        C::MatMul => {
            let (factor, m) = as_coeff_mmul(e);
            if factor.is_cls(C::One) {
                return None;
            }
            ops::mul(&factor, &trace(&doit(&m)))
        }
        C::MatTranspose => trace_node(e.arg(0)),
        C::MatAdjoint => crate::functions::conjugate(&trace_node(e.arg(0))),
        C::ZeroMatrix | C::GenericZeroMatrix => s::zero(),
        C::Identity | C::OneMatrix | C::GenericIdentity => rows(e),
        C::KroneckerProduct => crate::mul::mul(e.args().iter().map(trace).collect()),
        C::BlockMatrix | C::BlockDiagMatrix => {
            let b = blockmatrix::blocks(e);
            if blockmatrix::row_sizes(e) != blockmatrix::col_sizes(e) {
                return None;
            }
            let v = (0..b.rows()).map(|i| trace(&b.get(i, i))).collect();
            crate::add::add(v)
        }
        C::FunctionMatrix => doit(&trace_node(e).rewrite("Sum")),
        _ if is_matrix(e) => return None,
        _ => raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute '_eval_trace'", e.class_name()),
        ),
    })
}

/// `det(e)`: `Determinant(e).doit()`.
pub fn det(e: &Expr) -> Expr {
    doit(&determinant(e))
}

/// `e._eval_determinant()`.
fn eval_determinant(e: &Expr) -> Expr {
    if let Some(m) = e.as_mat() {
        return m.det("bareiss");
    }
    match e.cls() {
        C::MatMul => matmul::eval_determinant(e),
        C::MatInverse => ops::div(&s::one(), &det(e.arg(0))),
        C::MatTranspose => det(e.arg(0)),
        C::ZeroMatrix | C::GenericZeroMatrix => s::zero(),
        C::Identity | C::GenericIdentity => s::one(),
        C::OneMatrix => {
            let c = special::is_1x1(e);
            if is_true(&c) {
                s::one()
            } else if is_false(&c) {
                s::zero()
            } else {
                determinant(e)
            }
        }
        C::KroneckerProduct => {
            if !e.args().iter().all(|a| is_square(a) == Some(true)) {
                return determinant(e);
            }
            let m = rows(e);
            crate::mul::mul(
                e.args()
                    .iter()
                    .map(|a| ops::pow(&det(a), &ops::div(&m, &rows(a))))
                    .collect(),
            )
        }
        C::BlockMatrix => blockmatrix::eval_determinant(e),
        C::BlockDiagMatrix => {
            if e.args().iter().all(|a| is_square(a) == Some(true)) {
                crate::mul::mul(e.args().iter().map(det).collect())
            } else {
                s::zero()
            }
        }
        C::PermutationMatrix => permutation::determinant(e),
        _ => determinant(e),
    }
}

/// `e._eval_as_real_imag()`.
pub(crate) fn as_real_imag(e: &Expr) -> (Expr, Expr) {
    match e.cls() {
        C::ZeroMatrix => (e.clone(), e.clone()),
        C::Identity | C::OneMatrix => {
            let (r, c) = shape(e);
            (e.clone(), special::zero_matrix(&r, &c))
        }
        C::ImmutableDenseMatrix | C::ImmutableSparseMatrix => {
            let m = e.as_mat().expect("a matrix");
            let part = |head| m.applyfunc(&mut |x| crate::functions::call(head, vec![x.clone()]));
            (part(C::Re).to_expr(), part(C::Im).to_expr())
        }
        C::BlockMatrix => {
            let blocks = e.arg(0).as_mat().expect("the blocks");
            let part = |head| {
                let part = blocks.applyfunc(&mut |b| crate::functions::call(head, vec![b.clone()]));
                raw(C::BlockMatrix, vec![part.to_expr()])
            };
            (part(C::Re), part(C::Im))
        }
        C::FunctionMatrix => {
            // re(Matrix(self)), im(Matrix(self))
            let m = as_explicit(e).to_expr();
            as_real_imag(&m)
        }
        C::BlockDiagMatrix => not_ported(format!("{}._eval_as_real_imag", e.class_name())),
        _ => {
            let c = eval_conjugate(e).expect("a matrix");
            let two_i = ops::mul(&Expr::integer(2), &s::imaginary_unit());
            (
                ops::mul(&s::half(), &ops::add(e, &c)),
                ops::div(&ops::sub(e, &c), &two_i),
            )
        }
    }
}

// ---------------------------------------------------------------------------
// entries

/// The keywords of `_entry`: `expand=`, and the counter behind
/// `dummy_generator=`.
#[derive(Clone, Copy, Default)]
pub(crate) struct EntryOptions<'a> {
    pub expand: Option<bool>,
    pub dummies: Option<&'a std::cell::Cell<usize>>,
}

/// `e[i, j]` of any matrix.
pub fn getitem(e: &Expr, i: &Expr, j: &Expr) -> Expr {
    if let Some(m) = e.as_mat() {
        return explicit_item(m, i, j);
    }
    if !is_matrix(e) {
        raise(
            ErrorKind::TypeError,
            format!("'{}' object is not subscriptable", e.class_name()),
        );
    }
    if !valid_index(e, i, j) {
        raise(ErrorKind::IndexError, format!("Invalid indices ({i}, {j})"));
    }
    entry(e, i, j, EntryOptions::default())
}

fn explicit_item(m: &Mat, i: &Expr, j: &Expr) -> Expr {
    let place = |e: &Expr, n: usize| {
        let v = e.p().as_i64().unwrap_or(i64::MAX);
        let n = n as i64;
        if !(-n..n).contains(&v) {
            raise(ErrorKind::IndexError, "Index out of range");
        }
        v.rem_euclid(n) as usize
    };
    if i.is_Integer() && j.is_Integer() {
        return m.get(place(i, m.rows()), place(j, m.cols()));
    }
    let symbolic = |e: &Expr| e.is_a(Tag::Expr) && !e.is_number();
    if symbolic(i) || symbolic(j) {
        for (e, n) in [(i, m.rows()), (j, m.cols())] {
            // (`i < 0` and `i >= shape`)
            if is_true(&ops::lt(e, &s::zero())) || is_true(&ops::ge(e, &number(n))) {
                raise(ErrorKind::ValueError, "index out of boundary");
            }
        }
        return matrix_element(&m.to_expr(), i, j);
    }
    raise(ErrorKind::IndexError, format!("Invalid index a[{i}]"))
}

/// `e.valid_index(i, j) != False`.
pub(crate) fn valid_index(e: &Expr, i: &Expr, j: &Expr) -> bool {
    if e.is_cls(C::DiagonalOf) && diagonal_length(e.arg(0)).is_none() {
        // self.rows is None
        let one = s::one();
        return !is_false(&ops::ge(j, &ops::neg(&one))) && !is_false(&ops::lt(j, &one));
    }
    let (r, c) = shape(e);
    let ok = |x: Expr| !is_false(&x);
    ok(ops::ge(i, &ops::neg(&r)))
        && ok(ops::lt(i, &r))
        && ok(ops::ge(j, &ops::neg(&c)))
        && ok(ops::lt(j, &c))
}

/// `e._entry(i, j, **options)`.
pub(crate) fn entry(e: &Expr, i: &Expr, j: &Expr, o: EntryOptions<'_>) -> Expr {
    if let Some(m) = e.as_mat() {
        return explicit_item(m, i, j);
    }
    let delta = |v: Vec<Expr>| crate::functions::call(C::KroneckerDelta, v);
    match e.cls() {
        C::MatrixSymbol | C::RandomMatrixSymbol => matrix_element(e, i, j),
        C::ZeroMatrix | C::GenericZeroMatrix => s::zero(),
        C::OneMatrix => s::one(),
        C::Identity => {
            let eq = crate::relational::equality(i, j);
            if is_true(&eq) {
                s::one()
            } else if is_false(&eq) {
                s::zero()
            } else {
                let range =
                    crate::containers::tuple(vec![s::zero(), ops::sub(e.arg(0), &s::one())]);
                delta(vec![i.clone(), j.clone(), range])
            }
        }
        C::MatAdd => crate::add::add(e.args().iter().map(|a| entry(a, i, j, o)).collect()),
        C::HadamardProduct => crate::mul::mul(e.args().iter().map(|a| entry(a, i, j, o)).collect()),
        C::MatMul => matmul::entry(e, i, j, o),
        C::MatPow | C::MatInverse => matpow::entry(e, i, j),
        C::PermutationMatrix => delta(vec![
            crate::combinatorics::perm::apply(e.arg(0), i),
            j.clone(),
        ]),
        C::MatrixPermute => permutation::permute_entry(e, i, j),
        C::MatTranspose => entry(
            e.arg(0),
            j,
            i,
            EntryOptions {
                expand: Some(o.expand.unwrap_or(false)),
                ..o
            },
        ),
        C::MatAdjoint => crate::functions::conjugate(&entry(e.arg(0), j, i, o)),
        C::HadamardPower => {
            let part = |x: &Expr| {
                if x.is_Matrix() {
                    entry(x, i, j, o)
                } else {
                    x.clone()
                }
            };
            ops::pow(&part(e.arg(0)), &part(e.arg(1)))
        }
        C::KroneckerProduct => {
            let (mut i, mut j) = (i.clone(), j.clone());
            let mut result = s::one();
            for m in e.args().iter().rev() {
                let (r, c) = shape(m);
                let (qi, ri) = (ops::floordiv(&i, &r), ops::rem(&i, &r));
                let (qj, rj) = (ops::floordiv(&j, &c), ops::rem(&j, &c));
                result = ops::mul(&result, &getitem(m, &ri, &rj));
                (i, j) = (qi, qj);
            }
            result
        }
        C::BlockMatrix | C::BlockDiagMatrix => blockmatrix::entry(e, i, j),
        C::DiagonalMatrix => {
            let arg = e.arg(0);
            if let Some(n) = diagonal_length(arg)
                && (is_true(&crate::relational::greater_than(i, &n))
                    || is_true(&crate::relational::greater_than(j, &n)))
            {
                return s::zero();
            }
            let eq = crate::relational::equality(i, j);
            if is_true(&eq) {
                getitem(arg, i, i)
            } else if is_false(&eq) {
                s::zero()
            } else {
                ops::mul(&getitem(arg, i, j), &delta(vec![i.clone(), j.clone()]))
            }
        }
        C::DiagonalOf => entry(e.arg(0), i, i, o),
        C::DiagMatrix => {
            let v = e.arg(0);
            let r = if rows(v).is_cls(C::One) {
                entry(v, &s::zero(), j, o)
            } else {
                entry(v, i, &s::zero(), o)
            };
            if i == j {
                r
            } else {
                ops::mul(&r, &delta(vec![i.clone(), j.clone()]))
            }
        }
        C::MatrixSlice => {
            let at = |x: &Expr, i: &Expr| ops::add(&ops::mul(i, x.arg(2)), x.arg(0));
            entry(e.arg(0), &at(e.arg(1), i), &at(e.arg(2), j), o)
        }
        C::FunctionMatrix => crate::functions::lambda::call(e.arg(2), &[i.clone(), j.clone()]),
        C::DFT | C::IDFT => named::fourier_entry(e, i, j),
        C::CompanionMatrix => named::companion_entry(e, i, j),
        C::ElementwiseApplyFunction => {
            crate::functions::lambda::call(e.arg(0), &[entry(e.arg(1), i, j, o)])
        }
        c if c == C::MatrixSolve || named::is_factorization(c) => raise(
            ErrorKind::NotImplementedError,
            format!("Indexing not implemented for {}", e.class_name()),
        ),
        _ => not_ported(format!("{}._entry", e.class_name())),
    }
}

/// `e.as_explicit()`.
pub fn as_explicit(e: &Expr) -> Mat {
    let dense = MatClass::ImmutableDense;
    if is_shape_symbolic(e) {
        if e.is_cls(C::OneMatrix) {
            raise(ErrorKind::ValueError, "not an integer");
        }
        raise(
            ErrorKind::ValueError,
            "Matrix with symbolic shape cannot be represented explicitly.",
        );
    }
    let (r, c) = shape(e);
    let size = |n: &Expr| {
        n.p()
            .as_usize()
            .filter(|n| *n < 1 << 16)
            .unwrap_or_else(|| not_ported("a matrix of this size"))
    };
    let (r, c) = (size(&r), size(&c));
    match e.cls() {
        C::OneMatrix => crate::matrices::special::ones(dense, r, c),
        C::DiagMatrix if e.as_mat().is_none() => {
            let v = explicit(e.arg(0)).flat();
            let mut m = crate::matrices::special::zeros(MatClass::Dense, v.len(), v.len());
            for (i, x) in v.into_iter().enumerate() {
                if is_matrix(&x) {
                    not_ported("DiagMatrix.as_explicit of matrices");
                }
                m.set(i, i, x);
            }
            m
        }
        _ => {
            let get = |i, j| getitem(e, &number(i), &number(j));
            Mat::from_fn(dense, r, if r == 0 { 0 } else { c }, get)
        }
    }
}

/// The explicit form of `e`, which may be explicit already.
pub(crate) fn explicit(e: &Expr) -> Mat {
    match e.as_mat() {
        Some(m) => m.clone(),
        None => as_explicit(e),
    }
}

// ---------------------------------------------------------------------------
// Add and Mul

/// `get_postprocessor(Mul)` and `get_postprocessor(Add)`: what `Add` and
/// `Mul` of matrices become.
pub(crate) fn postprocess(e: Expr) -> Expr {
    let is_mul = match e.cls() {
        C::Mul => true,
        C::Add => false,
        _ => return e,
    };
    // (only Mul has a postprocessor for tensors)
    let tensor = is_mul && e.args().iter().any(crate::tensor::tensor::is_tens_expr);
    if !e.args().iter().any(is_matrix) {
        return if tensor {
            crate::tensor::tensor::tens_mul(e.args().to_vec(), false)
        } else {
            e
        };
    }
    if tensor {
        not_ported("a Mul of a matrix and a tensor");
    }
    let (mut matrices, mut rest): (Vec<Expr>, Vec<Expr>) =
        e.args().iter().cloned().partition(is_matrix);
    let from_args = |v: Vec<Expr>| {
        crate::construct::assoc_from_args(if is_mul { C::Mul } else { C::Add }, v, None)
    };
    if !is_mul {
        let sum = mat_add(matrices).doit(&shallow());
        if rest.is_empty() {
            return sum;
        }
        rest.push(sum);
        return from_args(rest);
    }
    if !rest.is_empty()
        && let Some(m) = matrices.iter_mut().find(|m| !is_matrix_expr(m))
    {
        *m = ops::mul(m, &from_args(std::mem::take(&mut rest)));
    }
    matrices.insert(0, from_args(rest));
    mat_mul(matrices).doit(&shallow())
}

/// `sum(map(count, args))` of factors.
pub(crate) fn total(v: Vec<Expr>) -> Expr {
    py_sum(v)
}

/// `e.has(*patterns)`.
pub(crate) fn has(e: &Expr, patterns: &[crate::basic::Pattern]) -> bool {
    crate::basic::has(e, patterns)
}

// ---------------------------------------------------------------------------
// `sympy.strategies.rl`

/// `rm_id(isid)(e)`.
pub(crate) fn rm_id(e: &Expr, isid: impl Fn(&Expr) -> bool) -> Expr {
    let kept: Vec<Expr> = e.args().iter().filter(|a| !isid(a)).cloned().collect();
    if kept.len() == e.args().len() {
        e.clone()
    } else if kept.is_empty() {
        raw(e.cls(), vec![e.arg(0).clone()])
    } else {
        raw(e.cls(), kept)
    }
}

/// `unpack(e)`.
pub(crate) fn unpack(e: &Expr) -> Expr {
    match e.args() {
        [a] => a.clone(),
        _ => e.clone(),
    }
}

/// `flatten(e)`.
pub(crate) fn flatten(e: &Expr) -> Expr {
    let mut args = Vec::new();
    for a in e.args() {
        if a.cls() == e.cls() {
            args.extend(a.args().iter().cloned());
        } else {
            args.push(a.clone());
        }
    }
    raw(e.cls(), args)
}
