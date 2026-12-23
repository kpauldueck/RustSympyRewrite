//! The calls of `simplify`, `series` and `calculus` into code that is not
//! in this crate yet (`sympy.polys`, solvers, integrals). Each is one
//! function with SymPy's name, so connecting the real one changes one line.

use crate::error::not_ported;
use crate::expr::Expr;
use crate::exprtools::{factor_terms, gcd_terms_seq};
use crate::generated::{ClassId as C, Tag};
use crate::py::PyDict;

/// `cancel(e)`.
pub fn cancel(e: &Expr) -> Expr {
    if e.is_Number()
        || e.is_Relational()
        || !e.is_a(Tag::Expr)
        || !e.has_cls(C::Piecewise) && is_cancelled(e)
    {
        return e.clone();
    }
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

/// Whether `cancel(e)` is known to be `e`: a term, or a sum of terms with
/// nothing in a denominator but integers.
fn is_cancelled(e: &Expr) -> bool {
    if !e.is_Add() {
        return is_term(e, true);
    }
    let gaussian = |t: &Expr| {
        t.mul_args()
            .iter()
            .all(|f| f.is_Rational() || f.is_cls(C::ImaginaryUnit))
    };
    e.args().iter().all(gaussian)
        || e.args()
            .iter()
            .all(|t| is_term(t, false) && !t.mul_args().iter().any(|f| f.is_cls(C::ImaginaryUnit)))
}

/// A rational times a product of rational powers of atoms and functions,
/// each a polynomial generator.
fn is_term(e: &Expr, denominators: bool) -> bool {
    let generator = |g: &Expr| {
        g.is_commutative() == Some(true)
            && !g.is_Number()
            && (g.is_Atom()
                || g.is_Function()
                    && !g.is_a(Tag::ExpBase)
                    && !g.is_Piecewise()
                    && g.args().iter().all(|a| {
                        a.is_a(Tag::Expr) && factor_terms(a, true, false, false, true) == *a
                    }))
    };
    e.mul_args().iter().all(|f| {
        let power = f.is_Pow()
            && f.arg(1).is_Rational()
            && (denominators || f.arg(1).p().is_positive())
            && (f.arg(0).is_Integer() || generator(f.arg(0)));
        f.is_Rational() || generator(f) || power
    })
}

/// `together(e)` with its defaults (`sympy.polys.rationaltools`).
pub fn together(e: &Expr) -> Expr {
    if e.is_Atom() || e.is_Function() {
        e.clone()
    } else if e.is_Add() {
        let terms: Vec<Expr> = e.args().iter().map(together).collect();
        gcd_terms_seq(&terms, false, true, true)
    } else if e.is_Pow() {
        e.func(vec![together(e.arg(0)), e.arg(1).clone()])
    } else {
        e.func(e.args().iter().map(together).collect())
    }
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

/// `nsimplify(e)` with its defaults.
pub fn nsimplify(e: &Expr) -> Expr {
    crate::nsimplify::nsimplify(e, &Default::default())
}

/// `ratsimp(e)`; raises `PolynomialError`.
pub fn ratsimp(_e: &Expr) -> Expr {
    not_ported("ratsimp (sympy.simplify)")
}

/// `e.simplify()` with its defaults.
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
/// A solution of `solveset(e, x)`: the one that `dict(zip((x,), solveset(e, x)))`
/// takes (`Order._eval_subs`).
pub fn solveset_first(_e: &Expr, _x: &Expr) -> Expr {
    not_ported("solveset")
}

/// `Poly(e, gen).all_coeffs()`; `None` when `Poly` raises
/// `PolynomialError`.
pub fn poly_all_coeffs(_e: &Expr, _gen: &Expr) -> Option<Vec<Expr>> {
    not_ported("Poly.all_coeffs (sympy.polys)")
}

/// `e.gammasimp()`.
pub fn gammasimp(_e: &Expr) -> Expr {
    not_ported("gammasimp (sympy.simplify)")
}
