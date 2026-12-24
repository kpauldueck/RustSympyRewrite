//! `Poly.nroots`, with `mpmath.polyroots`; and `to_rational_coeffs`
//! (`sympy.polys.polytools`).

use rsympy_mpf::ctx as mp;
use rsympy_mpf::polynomials::{polyroots, sort_by_lt};
use rsympy_mpf::pynum::{self, N};
use rsympy_num::Int;

use super::domains::{convert_expr, ex_domain};
use super::poly::Poly;
use crate::add::add;
use crate::error::{ErrorKind, catch, not_ported, raise, raise_ctx, reraise};
use crate::evalf::{evalf, from_mpmath};
use crate::expr::Expr;
use crate::exprtools::{Exponent, Factors};
use crate::functions::special::mpmath_args;
use crate::numbers::s;
use crate::ops;
use crate::polyhooks::simplify;

/// The key of the real roots first, then the complex ones.
fn before(a: &N, b: &N) -> bool {
    let kind = |r: &N| i64::from(r.im().truthy());
    if kind(a) != kind(b) {
        return kind(a) < kind(b);
    }
    let sign = |x: &N| pynum::sign(&x.im());
    let keys = [
        (a.re(), b.re()),
        (a.im().abs(), b.im().abs()),
        (sign(a), sign(b)),
    ];
    match keys.iter().find(|(x, y)| x != y) {
        Some((x, y)) => x < y,
        None => false,
    }
}

/// `f.nroots(n=n, maxsteps=maxsteps, cleanup=cleanup)`.
pub fn nroots(f: &Poly, n: i64, maxsteps: usize, cleanup: bool) -> Vec<Expr> {
    if f.gens.len() != 1 {
        raise(
            ErrorKind::MultivariatePolynomialError,
            format!("Cannot compute numerical roots of {}", f.expr()),
        );
    }
    let degree = match f.degree(0) {
        Some(d) if d > 0 => d,
        _ => return vec![],
    };
    // For integer and rational coefficients, convert them to integers only
    // (for accuracy). Otherwise just try to convert the coefficients to
    // mpmath.mpc and raise an exception if the conversion fails.
    let all = f.all_coeffs();
    let coeffs: Vec<N> = if f.dom().is_zz() || f.dom().is_qq() {
        let fac = all.iter().fold(Int::ONE, |l, c| l.lcm(&c.q()));
        all.iter()
            .map(|c| {
                let q = fac.floor_div(&c.q()).expect("a denominator");
                N::I(&c.p() * &q)
            })
            .collect()
    } else {
        let parts: Vec<(Expr, Expr)> = all.iter().map(|c| evalf(c, n).as_real_imag()).collect();
        if parts.iter().any(|(a, b)| !a.is_Number() || !b.is_Number()) {
            raise(
                ErrorKind::DomainError,
                format!("Numerical domain expected, got {:?}", f.dom()),
            );
        }
        mp::workdps(n, || {
            let part = |x: &Expr| {
                let v = mpmath_args(std::slice::from_ref(x), mp::prec()).remove(0);
                v.value().real()
            };
            parts
                .iter()
                .map(|(a, b)| (part(a), part(b)).into())
                .collect()
        })
    };
    mp::workdps(n, || {
        // We need to add extra precision to guard against losing accuracy.
        // 10 times the degree of the polynomial seems to work well.
        let run = |extra: i64| {
            catch(|| {
                pynum::attempt(|| polyroots(&coeffs, maxsteps as i64, cleanup, degree * extra))
                    .unwrap_or_else(|e| raise_ctx(e))
            })
        };
        // If roots did not converge try again with more extra precision.
        let roots = run(10).or_else(|e| match e.kind {
            ErrorKind::NoConvergence => run(15),
            _ => Err(e),
        });
        let mut roots = match roots {
            Ok(v) => v,
            Err(e) if e.kind == ErrorKind::NoConvergence => raise(
                ErrorKind::NoConvergence,
                format!("convergence to root failed; try n < {n} or maxsteps > {maxsteps}"),
            ),
            Err(e) => reraise(e),
        };
        // Mpmath puts real roots first, then complex ones (as does
        // all_roots) so we make sure this convention holds here, too.
        sort_by_lt(&mut roots, before);
        roots
            .iter()
            .map(|r| from_mpmath(&r.value(), mp::prec()))
            .collect()
    })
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
