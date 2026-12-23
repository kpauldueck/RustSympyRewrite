//! The calls of `simplify`, `series` and `calculus` into code that is not
//! in this crate yet (`sympy.polys`, solvers, integrals). Each is one
//! function with SymPy's name, so connecting the real one changes one line.

use crate::error::not_ported;
use crate::expr::Expr;

/// `cancel(e)`.
pub fn cancel(_e: &Expr) -> Expr {
    not_ported("cancel (sympy.polys)")
}

/// `factor(e)`.
pub fn factor(_e: &Expr) -> Expr {
    not_ported("factor (sympy.polys)")
}

/// `together(e)` with its defaults.
pub fn together(_e: &Expr) -> Expr {
    not_ported("together (sympy.polys)")
}

/// `gcd(a, b)` of two expressions.
pub fn gcd(_a: &Expr, _b: &Expr) -> Expr {
    not_ported("gcd (sympy.polys)")
}

/// `lcm(a, b)` of two expressions.
pub fn lcm(_a: &Expr, _b: &Expr) -> Expr {
    not_ported("lcm (sympy.polys)")
}

/// `apart(e, x)`.
pub fn apart(_e: &Expr, _x: Option<&Expr>) -> Expr {
    not_ported("apart (sympy.polys)")
}

/// `nsimplify(e)` with its defaults.
pub fn nsimplify(_e: &Expr) -> Expr {
    not_ported("nsimplify (sympy.simplify)")
}

/// `ratsimp(e)`; raises `PolynomialError`.
pub fn ratsimp(_e: &Expr) -> Expr {
    not_ported("ratsimp (sympy.simplify)")
}

/// `e.simplify()` with its defaults.
pub fn simplify(_e: &Expr) -> Expr {
    not_ported("simplify (sympy.simplify)")
}

/// A solution of `solveset(e, x)`: the one that `dict(zip((x,), solveset(e, x)))`
/// takes (`Order._eval_subs`).
pub fn solveset_first(_e: &Expr, _x: &Expr) -> Expr {
    not_ported("solveset (sympy.solvers)")
}
