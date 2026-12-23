//! The calls of `simplify`, `series` and `calculus` into code that is not
//! in this crate yet (`sympy.polys`, solvers, integrals). Each is one
//! function with SymPy's name, so connecting the real one changes one line.

use crate::error::not_ported;
use crate::expr::Expr;

/// `cancel(e)`.
pub fn cancel(_e: &Expr) -> Expr {
    not_ported("cancel (sympy.polys)")
}

/// `factor(e)`. A Rational multiple of a NumberSymbol is its own
/// factorization.
pub fn factor(e: &Expr) -> Expr {
    let (c, g) = e.as_coeff_Mul(true);
    if c.is_Rational() && g.is_NumberSymbol() {
        return e.clone();
    }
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

/// `degree(f, gen)` for an integer degree.
pub fn degree(f: &Expr, x: &Expr) -> usize {
    match crate::univariate::coeffs(f, x) {
        Some(c) if !c.is_empty() => c.len() - 1,
        _ => not_ported("degree (sympy.polys)"),
    }
}

/// `lcm_list(seq)`: of Rationals, `QQ.lcm` one after the other.
pub fn lcm_list(seq: &[Expr]) -> Expr {
    if seq.is_empty() || !seq.iter().all(Expr::is_Rational) {
        not_ported("lcm_list (sympy.polys)");
    }
    // Field.lcm: ZZ.lcm(a.p*b.q, b.p*a.q)/(a.q*b.q)
    seq[1..].iter().fold(seq[0].clone(), |a, b| {
        let p = (&a.p() * &b.q()).lcm(&(&b.p() * &a.q()));
        Expr::rational(p, &a.q() * &b.q())
    })
}

/// `simplify(e)` with its defaults.
pub fn simplify(_e: &Expr) -> Expr {
    not_ported("simplify (sympy.simplify)")
}

/// `a.equals(b)`: equal objects at once, the rest is `Expr.equals`' work
/// with `simplify` and `minimal_polynomial`.
pub fn equals(a: &Expr, b: &Expr) -> Option<bool> {
    if a == b {
        return Some(true);
    }
    not_ported("Expr.equals")
}

/// `limit(e, z, z0, dir)`.
pub fn limit(_e: &Expr, _z: &Expr, _z0: &Expr, _dir: &str) -> Expr {
    not_ported("limit (sympy.series.limits)")
}

/// `singularities(expression, symbol, domain)`; no `domain`: the Reals for
/// a real symbol, else the Complexes.
pub fn singularities(_e: &Expr, _symbol: &Expr, _domain: Option<&Expr>) -> Expr {
    not_ported("singularities (sympy.calculus)")
}

/// `solveset(f, symbol, domain)`.
pub fn solveset(_f: &Expr, _symbol: Option<&Expr>, _domain: &Expr) -> Expr {
    not_ported("solveset (sympy.solvers)")
}

/// `solveset_real(f, symbol)`.
pub fn solveset_real(f: &Expr, symbol: &Expr) -> Expr {
    solveset(f, Some(symbol), &crate::sets::reals())
}

/// `solve_univariate_inequality(expr, gen, relational, domain)`.
pub fn solve_univariate_inequality(
    _expr: &Expr,
    _gen: &Expr,
    _relational: bool,
    _domain: &Expr,
) -> Expr {
    not_ported("solve_univariate_inequality (sympy.solvers)")
}

/// `decompogen(f, symbol)`.
pub fn decompogen(_f: &Expr, _symbol: &Expr) -> Vec<Expr> {
    not_ported("decompogen (sympy.solvers)")
}

/// `compogen(g_s, symbol)`.
pub fn compogen(_g_s: &[Expr], _symbol: &Expr) -> Expr {
    not_ported("compogen (sympy.solvers)")
}
