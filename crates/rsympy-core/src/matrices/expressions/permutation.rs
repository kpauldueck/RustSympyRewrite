//! `sympy.matrices.expressions.permutation`: `PermutationMatrix` and
//! `MatrixPermute`.

use rsympy_num::Int;

use super::{getitem, is_identity, number, rows, shape, special};
use crate::combinatorics::perm;
use crate::construct::raw;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::Hints;
use crate::generated::ClassId as C;
use crate::numbers::{py_eq, s};

/// `PermutationMatrix(perm)`.
pub(super) fn matrix(p: &Expr) -> Expr {
    if p.permutation().is_none() {
        raise(
            ErrorKind::ValueError,
            format!("{p} must be a SymPy Permutation instance."),
        );
    }
    raw(C::PermutationMatrix, vec![p.clone()])
}

/// The array form of a `PermutationMatrix`'s permutation.
pub(super) fn array(e: &Expr) -> &[usize] {
    e.arg(0).permutation().expect("a Permutation")
}

/// `self.args[0]**exp`, as a matrix.
pub(super) fn power(e: &Expr, exp: &Int) -> Expr {
    matrix(&perm::permutation(perm::pow(array(e), exp)))
}

pub(super) fn inverse(e: &Expr) -> Expr {
    power(e, &Int::from(-1))
}

pub(super) fn doit(e: &Expr) -> Expr {
    match is_identity(e) {
        Some(true) => special::identity(&rows(e)),
        _ => e.clone(),
    }
}

pub(super) fn determinant(e: &Expr) -> Expr {
    match perm::parity(array(e)) {
        0 => s::one(),
        _ => s::negative_one(),
    }
}

/// `combine_permutations(mul)` for its args.
pub(super) fn combine(args: &[Expr]) -> Vec<Expr> {
    let mut result: Vec<Expr> = Vec::new();
    for b in args {
        if let Some(a) = result.last_mut()
            && a.is_cls(C::PermutationMatrix)
            && b.is_cls(C::PermutationMatrix)
        {
            *a = matrix(&perm::permutation(perm::mul(array(a), array(b))));
        } else {
            result.push(b.clone());
        }
    }
    result
}

/// `self._eval_rewrite_as_BlockDiagMatrix()`.
pub(crate) fn as_block_diag(e: &Expr) -> Expr {
    // Stage 1. Decompose the cycles into the blockable form.
    let mut picks: Vec<Vec<Vec<usize>>> = Vec::new();
    let (mut a, mut b, mut c) = (0, 0, 0);
    // (the cycles of the block that is not complete yet)
    let mut open: Option<Vec<Vec<usize>>> = None;
    for cycle in perm::full_cyclic_form(array(e)) {
        let l = cycle.len();
        let m = *cycle.iter().max().expect("no cycle is empty");
        match open.take() {
            None if m + 1 > a + l => {
                (b, c) = (m, l);
                open = Some(vec![cycle]);
            }
            None => {
                picks.push(vec![cycle]);
                a += l;
            }
            Some(mut v) => {
                v.push(cycle);
                let last = m.max(b);
                if last + 1 == a + c + l {
                    picks.push(v);
                    a = last + 1;
                } else {
                    b = last;
                    c += l;
                    open = Some(v);
                }
            }
        }
    }
    // Stage 2. Normalize each decomposed cycles and build matrix.
    let mut p = 0;
    let block = |pick: Vec<Vec<usize>>| {
        let cycles: Vec<Vec<usize>> = (pick.iter())
            .map(|v| v.iter().map(|i| i - p).collect())
            .collect();
        p += pick.iter().map(Vec::len).sum::<usize>();
        matrix(&perm::permutation(perm::from_cycles(&cycles, None)))
    };
    raw(C::BlockDiagMatrix, picks.into_iter().map(block).collect())
}

/// `MatrixPermute(mat, perm, axis)`.
pub(crate) fn permute(mat: &Expr, p: &Expr, axis: &Expr) -> Expr {
    let bad = |m: String| -> ! { raise(ErrorKind::ValueError, m) };
    if !mat.is_Matrix() {
        bad(format!("{p} must be a SymPy matrix instance."));
    }
    let p = match p.cls() {
        C::PermutationMatrix => p.arg(0),
        _ => p,
    };
    let Some(a) = p.permutation() else {
        bad(format!(
            "{p} must be a SymPy Permutation or a PermutationMatrix instance"
        ));
    };
    let size = shape(mat);
    let size = if py_eq(axis, &s::zero()) {
        size.0
    } else if py_eq(axis, &s::one()) {
        size.1
    } else {
        bad("The axis must be 0 or 1.".to_string());
    };
    let p = if size == number(a.len()) {
        p.clone()
    } else {
        let Some(n) = size.is_Integer().then(|| size.p().as_usize()).flatten() else {
            not_ported("MatrixPermute of a matrix of symbolic size");
        };
        perm::permutation(perm::resize(a, n))
    };
    raw(C::MatrixPermute, vec![mat.clone(), p, axis.clone()])
}

/// `MatrixPermute.doit`.
pub(super) fn permute_doit(e: &Expr, deep: bool, hints: &Hints) -> Expr {
    let (p, axis) = (e.arg(1), e.arg(2));
    let mat = match deep {
        true => e.arg(0).doit(hints),
        false => e.arg(0).clone(),
    };
    let a = p.permutation().expect("a Permutation");
    if perm::is_identity(a) {
        return mat;
    }
    if is_identity(&mat) == Some(true) {
        let m = matrix(p);
        return if axis.is_cls(C::Zero) { m } else { inverse(&m) };
    }
    match mat.cls() {
        C::ZeroMatrix | C::GenericZeroMatrix | C::OneMatrix => mat,
        C::MatrixPermute if mat.arg(2) == axis => {
            let b = mat.arg(1).permutation().expect("a Permutation");
            permute(mat.arg(0), &perm::permutation(perm::mul(a, b)), axis)
        }
        _ => e.clone(),
    }
}

/// `MatrixPermute._entry(i, j)`.
pub(super) fn permute_entry(e: &Expr, i: &Expr, j: &Expr) -> Expr {
    let (mat, p) = (e.arg(0), e.arg(1));
    match py_eq(e.arg(2), &s::zero()) {
        true => getitem(mat, &perm::apply(p, i), j),
        false => getitem(mat, i, &perm::apply(p, j)),
    }
}

/// `MatrixPermute._eval_rewrite_as_MatMul()`, the matrix rewritten.
pub(crate) fn as_mat_mul(e: &Expr, mat: Expr) -> Expr {
    let m = matrix(e.arg(1));
    super::mat_mul(match py_eq(e.arg(2), &s::zero()) {
        true => vec![m, mat],
        false => vec![mat, inverse(&m)],
    })
}
