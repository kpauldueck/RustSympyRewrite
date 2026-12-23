//! The calls of `simplify`, `series` and `calculus` into code that is not
//! in this crate yet (`sympy.polys`, solvers, integrals). Each is one
//! function with SymPy's name, so connecting the real one changes one line.

use crate::error::not_ported;
use crate::expr::Expr;
use crate::exprtools::{factor_terms, gcd_terms_seq};
use crate::generated::{ClassId as C, Tag};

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

/// `factor(e)`.
pub fn factor(_e: &Expr) -> Expr {
    not_ported("factor (sympy.polys)")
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

/// `Poly(e, gen).all_coeffs()`; `None` when `Poly` raises
/// `PolynomialError`.
pub fn poly_all_coeffs(_e: &Expr, _gen: &Expr) -> Option<Vec<Expr>> {
    not_ported("Poly.all_coeffs (sympy.polys)")
}

/// `e.gammasimp()`.
pub fn gammasimp(_e: &Expr) -> Expr {
    not_ported("gammasimp (sympy.simplify)")
}
