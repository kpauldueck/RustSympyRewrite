//! The calls of `simplify`, `series` and `calculus` into code that is not
//! in this crate yet (`sympy.polys`, solvers, integrals). Each is one
//! function with SymPy's name, so connecting the real one changes one line.

use crate::error::not_ported;
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::py::PyDict;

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

/// `integrate(f, limits)` with `limits` a symbol or `Tuple(x, a, b)`.
pub fn integrate(f: &Expr, _limits: &Expr) -> Expr {
    if f.is_cls(C::Zero) {
        return f.clone();
    }
    not_ported("integrate (sympy.integrals)")
}

/// `apart(e, x)`.
pub fn apart(_e: &Expr, _x: Option<&Expr>) -> Expr {
    not_ported("apart (sympy.polys)")
}

/// `apart(e, x, full=full)`.
pub fn apart_with(e: &Expr, x: Option<&Expr>, full: bool) -> Expr {
    if full {
        not_ported("apart(full=True) (sympy.polys)");
    }
    apart(e, x)
}

/// `roots(p, k)`: each root and its multiplicity, as an Integer.
pub fn roots(_p: &Expr, _k: &Expr) -> PyDict<Expr, Expr> {
    not_ported("roots (sympy.polys)")
}

/// The solution in `linsolve(eqs, syms)`, a Tuple, or `None` for an empty set.
pub fn linsolve(_eqs: &[Expr], _syms: &[Expr]) -> Option<Expr> {
    not_ported("linsolve (sympy.solvers)")
}

/// `rsolve(f, y, init)` with the initial values as `(y(i), value)`.
pub fn rsolve(_f: &Expr, _y: &Expr, _init: &[(Expr, Expr)]) -> Option<Expr> {
    not_ported("rsolve (sympy.solvers)")
}
