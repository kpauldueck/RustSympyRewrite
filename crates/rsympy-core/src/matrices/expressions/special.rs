//! `special.py`: `ZeroMatrix`, `Identity`, `OneMatrix`.

use super::*;

/// `ZeroMatrix(m, n)`.
pub fn zero_matrix(m: &Expr, n: &Expr) -> Expr {
    check_dim(m);
    check_dim(n);
    raw(C::ZeroMatrix, vec![m.clone(), n.clone()])
}

/// `Identity(n)`.
pub fn identity(n: &Expr) -> Expr {
    check_dim(n);
    raw(C::Identity, vec![n.clone()])
}

/// `OneMatrix(m, n, evaluate=evaluate)`.
pub fn one_matrix(args: Vec<Expr>, evaluate: bool) -> Expr {
    check_dim(&args[0]);
    check_dim(&args[1]);
    let e = raw(C::OneMatrix, args);
    if evaluate && is_true(&is_1x1(&e)) {
        return identity(&s::one());
    }
    e
}

/// `Eq(m, 1) & Eq(n, 1)`.
pub(crate) fn is_1x1(e: &Expr) -> Expr {
    let eq = |x: &Expr| crate::relational::equality(x, &s::one());
    crate::logic::boolalg::and(vec![eq(e.arg(0)), eq(e.arg(1))])
}
