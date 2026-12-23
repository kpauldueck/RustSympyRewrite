//! What `sympy.stats` needs from packages that are ported elsewhere: one
//! thin wrapper each, to be connected when the port is there.

use crate::concrete::Limit;
use crate::error::not_ported;
use crate::expr::Expr;

/// `solveset(f, symbol, domain=S.Complexes)` (`sympy.solvers.solveset`).
pub(crate) fn solveset(_f: &Expr, _symbol: &Expr, _domain: Option<&Expr>) -> Expr {
    not_ported("solvers: solveset")
}

/// `integrate(f, *limits)` (`sympy.integrals.integrals`).
pub(crate) fn integrate(_f: &Expr, _limits: &[Limit]) -> Expr {
    not_ported("integrals: integrate")
}

/// `summation(f, *limits)` (`sympy.concrete.summations`).
pub(crate) fn summation(_f: &Expr, _limits: &[Limit]) -> Expr {
    not_ported("sums: summation")
}

/// `list(linsolve(system, *symbols))[0]` (`sympy.solvers.solveset`) of the
/// augmented matrix `system`, whose solution is unique or has free symbols.
pub(crate) fn linsolve_augmented(_system: &[Vec<Expr>]) -> Vec<Expr> {
    not_ported("solvers: linsolve")
}

/// `beta(x, y)` (`sympy.functions.special.beta_functions`).
pub(crate) fn beta(_x: &Expr, _y: &Expr) -> Expr {
    not_ported("functions: beta")
}
