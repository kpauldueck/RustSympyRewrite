//! `matpow.py`.

use std::cell::RefCell;

use super::*;

/// `MatPow(base, exp)`.
pub fn mat_pow(base: &Expr, exp: &Expr) -> Expr {
    if !base.is_Matrix() {
        raise(ErrorKind::TypeError, "MatPow base should be a matrix");
    }
    if is_square(base) == Some(false) {
        raise(
            ErrorKind::NonSquareMatrixError,
            format!("Power of non-square matrix {base}"),
        );
    }
    raw(C::MatPow, vec![base.clone(), exp.clone()])
}

pub(crate) fn doit(e: &Expr, hints: &Hints) -> Expr {
    let v = doit_args(e, hints);
    let (mut base, mut exp) = (v[0].clone(), v[1].clone());
    while is_matpow(&base) {
        exp = ops::mul(&exp, base.arg(1));
        base = base.arg(0).clone();
    }
    if is_explicit(&base) {
        return ops::pow(&base, &exp);
    }
    match exp.cls() {
        C::One => return base,
        C::Zero => return special::identity(&rows(&base)),
        C::NegativeOne => return inverse_node(&base).doit(hints),
        _ => {}
    }
    if !is_matrix(&base) {
        not_ported("MatPow.doit of no matrix");
    }
    eval_power(&base, &exp)
}

/// `MatPow._entry(i, j)`.
pub(crate) fn entry(e: &Expr, i: &Expr, j: &Expr) -> Expr {
    let a = super::doit(e);
    if !is_matpow(&a) {
        return getitem(&a, i, j);
    }
    let exp = a.arg(1);
    if exp.is_Integer() && exp.is_positive() == Some(true) {
        let n = exp
            .p()
            .as_usize()
            .filter(|n| *n < 1000)
            .unwrap_or_else(|| not_ported("an entry of a large matrix power"));
        return getitem(&mat_mul(vec![a.arg(0).clone(); n]), i, j);
    }
    if is_shape_symbolic(e) {
        return matrix_element(e, i, j);
    }
    getitem(&explicit_matrix(&a), i, j)
}

thread_local! {
    /// The latest answers of [`explicit_matrix`], which SymPy caches.
    static EXPLICIT: RefCell<Vec<(Expr, Expr)>> = const { RefCell::new(Vec::new()) };
}

pub(crate) fn clear_cache() {
    EXPLICIT.with(|c| c.borrow_mut().clear());
}

/// `MatPow._get_explicit_matrix()`.
fn explicit_matrix(a: &Expr) -> Expr {
    let found = EXPLICIT.with(|c| {
        let c = c.borrow();
        c.iter().find(|(k, _)| k == a).map(|(_, m)| m.clone())
    });
    found.unwrap_or_else(|| {
        let m = as_explicit(a.arg(0)).pow(a.arg(1), None).to_expr();
        EXPLICIT.with(|c| {
            let mut c = c.borrow_mut();
            if c.len() >= 16 {
                c.remove(0);
            }
            c.push((a.clone(), m.clone()));
        });
        m
    })
}
