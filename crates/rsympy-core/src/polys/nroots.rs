//! `Poly.nroots`, with `mpmath.polyroots`; and `to_rational_coeffs`
//! (`sympy.polys.polytools`).

use rsympy_mpf::ctx::Value;
use rsympy_mpf::{FZERO, dps_to_prec, from_float, from_int, mpf_sign};
use rsympy_mpf::{
    Mpc, Mpf, Rnd, from_man_exp, mpc_abs, mpc_add, mpc_div, mpc_mul, mpc_pos, mpc_sub, mpf_abs,
    mpf_cmp, mpf_div, mpf_pos,
};
use rsympy_num::Int;

use super::domains::{convert_expr, ex_domain};
use super::poly::Poly;
use crate::add::add;
use crate::error::{ErrorKind, not_ported, raise};
use crate::evalf::{evalf, from_mpmath};
use crate::expr::Expr;
use crate::exprtools::{Exponent, Factors};
use crate::numbers::s;
use crate::ops;
use crate::polyhooks::simplify;

const N: Rnd = Rnd::Nearest;

/// `Poly.nroots(n=n, maxsteps=maxsteps, cleanup=cleanup)`.
pub fn nroots(f: &Poly, n: i64, maxsteps: usize, cleanup: bool) -> Vec<Expr> {
    if !f.is_univariate() {
        raise(
            ErrorKind::MultivariatePolynomialError,
            format!("Cannot compute numerical roots of {}", f.expr()),
        );
    }
    let degree = f.degree(0).unwrap_or(-1);
    if degree <= 0 {
        return vec![];
    }
    // For integer and rational coefficients, convert them to integers only
    // (for accuracy). Otherwise just try to convert the coefficients to
    // mpmath.mpc and raise an exception if the conversion fails.
    let coeffs = f.all_coeffs();
    let coeffs: Vec<Mpc> = if f.dom().is_zz() || f.dom().is_qq() {
        let parts: Vec<(Int, Int)> = coeffs
            .iter()
            .map(|c| {
                let q = c.as_rational().expect("a rational coefficient");
                (q.numer().clone(), q.denom().clone())
            })
            .collect();
        let fac = parts.iter().fold(Int::from(1), |l, (_, q)| l.lcm(q));
        let int = |(p, q): &(Int, Int)| from_int(&(p * &fac.div_exact(q)), 0, Rnd::Floor);
        parts.iter().map(|c| (int(c), FZERO)).collect()
    } else {
        coeffs
            .iter()
            .map(|c| {
                let (re, im) = evalf(c, n).as_real_imag();
                (real(&re, f), real(&im, f))
            })
            .collect()
    };
    let prec = dps_to_prec(n);
    // We need to add extra precision to guard against losing accuracy.
    // 10 times the degree of the polynomial seems to work well.
    // If roots did not converge try again with more extra precision.
    let roots = polyroots(&coeffs, maxsteps, cleanup, prec, degree * 10)
        .or_else(|| polyroots(&coeffs, maxsteps, cleanup, prec, degree * 15));
    let Some(mut roots) = roots else {
        raise(
            ErrorKind::NoConvergence,
            format!("convergence to root failed; try n < {n} or maxsteps > {maxsteps}"),
        )
    };
    // Mpmath puts real roots first, then complex ones (as does all_roots)
    // so we make sure this convention holds here, too.
    roots.sort_by(|(a, b), (c, d)| {
        let abs = |x: &Mpf| mpf_abs(x, prec, N);
        (*b != FZERO)
            .cmp(&(*d != FZERO))
            .then_with(|| mpf_cmp(a, c).cmp(&0))
            .then_with(|| mpf_cmp(&abs(b), &abs(d)).cmp(&0))
            .then_with(|| mpf_sign(b).cmp(&mpf_sign(d)))
    });
    let expr = |(re, im): Mpc| {
        let value = if im == FZERO {
            Value::Mpf(re)
        } else {
            Value::Mpc((re, im))
        };
        from_mpmath(&value, prec)
    };
    roots.into_iter().map(expr).collect()
}

/// What `mpmath.mpc` takes: a number.
fn real(e: &Expr, f: &Poly) -> Mpf {
    if let Some((m, _)) = e.as_float() {
        return m.clone();
    }
    if e.is_Integer() {
        let q = e.as_rational().expect("an integer");
        return from_int(q.numer(), 0, Rnd::Floor);
    }
    if e.is_number() {
        not_ported(format!("mpmath's conversion of {e}"));
    }
    raise(
        ErrorKind::DomainError,
        format!(
            "Numerical domain expected, got {}",
            super::domains::name(f.dom())
        ),
    )
}

/// `complex(0.4, 0.9)**n` as CPython computes it for a small `n`.
fn start(n: usize) -> Mpc {
    if n > 100 {
        not_ported("nroots of a polynomial of this degree");
    }
    let prod = |a: (f64, f64), b: (f64, f64)| (a.0 * b.0 - a.1 * b.1, a.0 * b.1 + a.1 * b.0);
    let (mut r, mut p, mut mask) = ((1.0, 0.0), (0.4, 0.9), 1);
    while mask <= n {
        if n & mask != 0 {
            r = prod(r, p);
        }
        mask <<= 1;
        p = prod(p, p);
    }
    let exact = |x: f64| from_float(x, 53, N);
    (exact(r.0), exact(r.1))
}

/// `mpmath.polyroots(coeffs, maxsteps, cleanup, error=False, extraprec)`:
/// the Durand-Kerner method. `None` for `NoConvergence`. A real root has
/// the imaginary part 0.
///
/// (A real number is a complex one here: with the imaginary part 0 the
/// operations round alike.)
fn polyroots(
    coeffs: &[Mpc],
    maxsteps: usize,
    cleanup: bool,
    orig: i64,
    extraprec: i64,
) -> Option<Vec<Mpc>> {
    let tol = from_man_exp(&Int::from(1), 1 - orig, orig, N); // eps
    let prec = orig + extraprec;
    let small = |x: &Mpf| mpf_cmp(x, &tol) < 0;
    let deg = coeffs.len() - 1;
    // Must be monic
    let lead = &coeffs[0];
    let one = from_int(&Int::from(1), 0, Rnd::Floor);
    let real = coeffs.iter().all(|c| c.1 == FZERO);
    let coeffs: Vec<Mpc> = if *lead == (one.clone(), FZERO) {
        coeffs.to_vec()
    } else if real {
        let div = |c: &Mpc| mpf_div(&c.0, &lead.0, prec, N).expect("not zero");
        coeffs.iter().map(|c| (div(c), FZERO)).collect()
    } else {
        let div = |c: &Mpc| mpc_div(c, lead, prec, N).expect("not zero");
        coeffs.iter().map(div).collect()
    };
    let f = |x: &Mpc| {
        let rest = coeffs[1..].iter();
        rest.fold(coeffs[0].clone(), |p, c| {
            mpc_add(c, &mpc_mul(x, &p, prec, N), prec, N)
        })
    };
    let mut roots: Vec<Mpc> = (0..deg).map(start).collect();
    let mut err = vec![one; deg];
    let converged = |err: &[Mpf]| {
        // (max: the first of equals)
        let first = err[0].clone();
        let max =
            err[1..]
                .iter()
                .fold(first, |m, e| if mpf_cmp(e, &m) > 0 { e.clone() } else { m });
        small(&max)
    };
    // Durand-Kerner iteration until convergence
    for _ in 0..maxsteps {
        if converged(&err) {
            break;
        }
        for i in 0..deg {
            let p = roots[i].clone();
            let mut x = f(&p);
            for (j, r) in roots.iter().enumerate() {
                let d = mpc_sub(&p, r, prec, N);
                if i != j && d != (FZERO, FZERO) {
                    // (a ZeroDivisionError is skipped)
                    x = mpc_div(&x, &d, prec, N).expect("not zero");
                }
            }
            roots[i] = mpc_sub(&p, &x, prec, N);
            err[i] = mpc_abs(&x, prec, N);
        }
    }
    if !converged(&err) {
        return None;
    }
    let abs = |x: &Mpf| mpf_abs(x, prec, N);
    // Remove small real or imaginary parts
    if cleanup {
        for r in &mut roots {
            if small(&mpc_abs(r, prec, N)) {
                *r = (FZERO, FZERO);
            } else if small(&abs(&r.1)) {
                r.1 = FZERO;
            } else if small(&abs(&r.0)) {
                *r = (FZERO, mpf_pos(&r.1, prec, N));
            }
        }
    }
    roots.sort_by(|a, b| {
        let im = mpf_cmp(&abs(&a.1), &abs(&b.1)).cmp(&0);
        im.then_with(|| mpf_cmp(&a.0, &b.0).cmp(&0))
    });
    Some(roots.iter().map(|r| mpc_pos(r, orig, N)).collect())
}

/// What [`to_rational_coeffs`] finds: `f(x) = lc*alpha**n * g(y)` for
/// `x = alpha*y`, or `f(x) = g(y)` for `x = y + beta`.
pub enum Rationalized {
    Rescaled { lc: Expr, alpha: Expr, g: Poly },
    Translated { beta: Expr, g: Poly },
}

/// `to_rational_coeffs(f)`: try to transform a polynomial to have rational
/// coefficients.
pub fn to_rational_coeffs(f: &Poly) -> Option<Rationalized> {
    if !f.dom().is_ex() || !has_square_roots(f) {
        return None;
    }
    if f.gens.len() != 1 || !f.gens[0].is_Atom() {
        not_ported("to_rational_coeffs with such generators"); // (None, f)
    }
    let f1 = f.monic(true);
    if let Some((alpha, g)) = try_rescale(f, &f1) {
        return Some(Rationalized::Rescaled {
            lc: f.lc(),
            alpha,
            g,
        });
    }
    let (beta, g) = try_translate(f, &f1)?;
    Some(Rationalized::Translated { beta, g })
}

/// `_try_rescale(f, f1)`: `x -> alpha*x`.
fn try_rescale(f: &Poly, f1: &Poly) -> Option<(Expr, Poly)> {
    let coeffs: Vec<Expr> = f1.all_coeffs()[1..].iter().map(simplify).collect();
    let [.., c2, c1] = coeffs.as_slice() else {
        return None;
    };
    if !c2.truthy() {
        return None;
    }
    let rescale1_x = simplify(&ops::div(c2, c1));
    let mut coeffs1 = Vec::new();
    for (i, c) in coeffs.iter().enumerate() {
        let power = ops::pow(&rescale1_x, &Expr::integer(i as i64 + 1));
        let c = simplify(&ops::mul(c, &power));
        if c.is_rational() != Some(true) {
            return None;
        }
        coeffs1.push(c);
    }
    let rescale_x = simplify(&ops::div(&s::one(), &rescale1_x));
    let x = &f.gens[0];
    let n = coeffs.len();
    let power = |k: usize| ops::pow(x, &Expr::integer(k as i64));
    let mut v = vec![power(n)];
    v.extend((1..=n).map(|i| ops::mul(&coeffs1[i - 1], &power(n - i))));
    Some((rescale_x, Poly::with_gens(&add(v), &[])))
}

/// `_try_translate(f, f1)`: `x -> x + alpha`.
fn try_translate(f: &Poly, f1: &Poly) -> Option<(Expr, Poly)> {
    let n = f.degree(0).expect("not zero");
    let c = simplify(&f1.all_coeffs()[1]);
    if !c.is_Add() || c.is_rational() == Some(true) {
        return None;
    }
    let nonrat = c.args().iter().filter(|z| z.is_rational() != Some(true));
    let nonrat = add(nonrat.cloned().collect());
    let alpha = ops::div(&ops::neg(&nonrat), &Expr::integer(n));
    let a = convert_expr(f1.dom(), &alpha);
    debug_assert!(*f1.dom() == ex_domain());
    let g = f1.per(f1.rep.shift(&a));
    Some((alpha, g))
}

/// `_has_square_roots(p)`: whether `p` is a sum with square roots but no
/// other root.
fn has_square_roots(p: &Poly) -> bool {
    let mut has_sq = false;
    for y in p.coeffs(None) {
        for x in y.add_args() {
            let factors = Factors::from_expr(&x).factors;
            let roots: Vec<Int> = factors
                .iter()
                .filter(|(b, _)| b.is_number())
                .filter_map(|(_, wx)| match wx {
                    // (an int has no q, but is no Rational either)
                    Exponent::Int(_) => None,
                    Exponent::Expr(w) => Some(w.as_rational()?.denom().clone()),
                })
                .filter(|q| *q >= Int::from(2))
                .collect();
            let two = Int::from(2);
            has_sq |= roots.iter().min() == Some(&two);
            if roots.iter().any(|q| *q > two) {
                return false;
            }
        }
    }
    has_sq
}
