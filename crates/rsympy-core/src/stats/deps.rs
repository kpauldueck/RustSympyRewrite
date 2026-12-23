//! What `sympy.stats` needs from packages that are ported elsewhere: one
//! thin wrapper each, to be connected when the port is there.

use crate::error::not_ported;
use crate::expr::Expr;

/// `solveset(f, symbol, domain=S.Complexes)` (`sympy.solvers.solveset`).
pub(crate) fn solveset(_f: &Expr, _symbol: &Expr, _domain: Option<&Expr>) -> Expr {
    not_ported("solvers: solveset")
}

/// `simplify(expr)` (`sympy.simplify.simplify`).
pub(crate) fn simplify(_expr: &Expr) -> Expr {
    not_ported("simplify: simplify")
}

/// `beta(x, y)` (`sympy.functions.special.beta_functions`).
pub(crate) fn beta(_x: &Expr, _y: &Expr) -> Expr {
    not_ported("functions: beta")
}
