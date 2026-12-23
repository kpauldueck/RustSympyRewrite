//! `sympy.solvers.solveset.linear_coeffs`.

use crate::error::{ErrorKind, catch_kind};
use crate::expr::Expr;
use crate::numbers::s;
use crate::polys::matrices::linsolve::eq_to_dict;

/// `linear_coeffs(eq, *syms)` for distinct `syms`: the coefficient of each
/// symbol, then the constant term. `None` where SymPy raises
/// `NonlinearError` (a `ValueError`).
pub fn linear_coeffs(eq: &Expr, syms: &[Expr]) -> Option<Vec<Expr>> {
    let (c, mut d) = catch_kind(ErrorKind::PolyNonlinearError, || eq_to_dict(eq, syms))?;
    let mut rv: Vec<Expr> = syms
        .iter()
        .map(|k| d.remove(k).unwrap_or_else(s::zero))
        .collect();
    rv.push(c);
    Some(rv)
}
