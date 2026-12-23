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

/// `reduced(f, g, field=True, expand=False)`: the quotients and the
/// remainder; `None` for ComputationFailed.
pub fn reduced(_f: &Expr, _g: &[Expr]) -> Option<(Vec<Expr>, Expr)> {
    not_ported("reduced (sympy.polys)")
}

/// `minimal_polynomial(e)` is a Symbol, so `e` is 0; `None` for
/// NotAlgebraic and NotImplementedError.
pub fn minimal_polynomial_is_symbol(_e: &Expr) -> Option<bool> {
    not_ported("minimal_polynomial (sympy.polys)")
}

/// `solve(e, s, simplify=False)` for an expression linear or polynomial in
/// a surd `s`; `None` for NotImplementedError.
pub fn solve_unsimplified(_e: &Expr, _s: &Expr) -> Option<Vec<Expr>> {
    not_ported("solve (sympy.solvers)")
}
