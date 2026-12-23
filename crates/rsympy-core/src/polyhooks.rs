//! The calls of `simplify`, `series` and `calculus` into code that is not
//! in this crate yet (`sympy.polys`, solvers, integrals). Each is one
//! function with SymPy's name, so connecting the real one changes one line.

use crate::error::not_ported;
use crate::expr::Expr;
use crate::exprtools::{factor_terms, gcd_terms_seq};
use crate::functions::Hints;
use crate::generated::{ClassId as C, Tag};
use crate::simplify::signsimp;

/// `cancel(e)`.
pub fn cancel(e: &Expr) -> Expr {
    // built with evaluate=False: 1 + I*I
    if e.is_Add() && e.args().iter().all(is_gaussian) {
        let terms = e.args().iter().map(|t| match t.is_Mul() {
            true => crate::mul::mul(t.args().to_vec()),
            false => t.clone(),
        });
        return crate::add::add(terms.collect());
    }
    if e.is_Number() || e.is_Relational() || !e.is_a(Tag::Expr) {
        return e.clone();
    }
    if !e.has_cls(C::Piecewise) {
        let made = !e.mul_args().iter().any(Expr::is_Add);
        let e = expand_generators(e);
        if is_cancelled(&e) || is_quotient(&e, made) {
            return e;
        }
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

/// `e` with the functions among its factors as `cancel` has them in a Poly:
/// after `signsimp`, `factor_terms` and `expand`. `log(4)/x` is
/// `2*log(2)/x` there.
fn expand_generators(e: &Expr) -> Expr {
    let expands = |f: &Expr| f.is_Function() && !f.is_a(Tag::ExpBase);
    let expand = |f: &Expr| {
        if expands(f) {
            f.expand(true, &Hints::default())
        } else if f.is_Pow() && expands(f.arg(0)) {
            crate::power::pow(&f.arg(0).expand(true, &Hints::default()), f.arg(1))
        } else {
            f.clone()
        }
    };
    let term = |t: &Expr| {
        let has_function = |f: &Expr| expands(f) || f.is_Pow() && expands(f.arg(0));
        if !t.mul_args().iter().any(has_function) {
            return t.clone();
        }
        let t = factor_terms(&signsimp(t, None), true, false, false, true);
        let old = t.mul_args().to_vec();
        let factors: Vec<Expr> = old.iter().map(expand).collect();
        match factors == old {
            true => t,
            false => crate::mul::mul(factors),
        }
    };
    if !e.is_Add() {
        return term(e);
    }
    let terms: Vec<Expr> = e.args().iter().map(term).collect();
    match terms == e.args() {
        true => e.clone(),
        false => crate::add::add(terms),
    }
}

/// Whether `cancel(e)` is known to be `e`: a term, or a sum of terms with
/// nothing in a denominator but integers.
fn is_cancelled(e: &Expr) -> bool {
    // a sum or product built with evaluate=False is worked out
    let evaluated = |e: &Expr| !(e.is_Add() || e.is_Mul()) || e.func(e.args().to_vec()) == *e;
    if !evaluated(e) || e.is_Add() && !e.args().iter().all(evaluated) {
        return false;
    }
    if !e.is_Add() {
        return is_term(e, true);
    }
    e.args()
        .iter()
        .all(|t| is_term(t, false) && !t.mul_args().iter().any(|f| f.is_cls(C::ImaginaryUnit)))
}

/// A product of Rationals and `I`.
fn is_gaussian(t: &Expr) -> bool {
    let known = |f: &Expr| f.is_Rational() || f.is_cls(C::ImaginaryUnit);
    t.mul_args().iter().all(known)
}

/// Whether `e` is `S/(g*h**2*..)` for a sum `S` with integer coefficients
/// and generators `g`, `h` that are not in `S`: that has no common factor.
/// `made` says that the sum comes from `expand`, after the denominators of
/// `e` were taken apart: `1/log(5)` is a generator like another in it.
fn is_quotient(e: &Expr, made: bool) -> bool {
    let factors = e.mul_args().to_vec();
    let (sums, others): (Vec<&Expr>, Vec<&Expr>) = factors.iter().partition(|f| f.is_Add());
    let [sum] = sums[..] else {
        return false;
    };
    let term = |t: &Expr| {
        t.mul_args().iter().all(|f| {
            let base =
                if f.is_Pow() && f.arg(1).is_Integer() && (made || f.arg(1).p().is_positive()) {
                    f.arg(0)
                } else {
                    f
                };
            f.is_Integer() || is_generator(base)
        })
    };
    let denominator = |f: &&Expr| {
        f.is_Pow()
            && f.arg(1).is_Integer()
            && f.arg(1).p().is_negative()
            && is_generator(f.arg(0))
            && !sum.has(f.arg(0))
    };
    !others.is_empty() && others.iter().all(denominator) && sum.args().iter().all(term)
}

/// What a Poly has as a generator, if it has no `expand` hint left to follow.
fn is_generator(g: &Expr) -> bool {
    g.is_commutative() == Some(true)
        && !g.is_Number()
        && !g.is_cls(C::ImaginaryUnit)
        && (g.is_Atom()
            || g.is_Function()
                && !g.is_a(Tag::ExpBase)
                && !g.is_Piecewise()
                && g.expand(true, &Hints::default()) == *g)
}

/// A rational times a product of rational powers of atoms and functions,
/// each a polynomial generator.
fn is_term(e: &Expr, denominators: bool) -> bool {
    e.mul_args().iter().all(|f| {
        let power = f.is_Pow()
            && f.arg(1).is_Rational()
            && (denominators || f.arg(1).p().is_positive())
            && (f.arg(0).is_Integer() || is_generator(f.arg(0)));
        f.is_Rational() || f.is_cls(C::ImaginaryUnit) || is_generator(f) || power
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
