//! `to_rational_coeffs` of `sympy.polys.polytools`.

use rsympy_num::Int;

use super::domains::convert_expr;
use super::poly::Poly;
use crate::add::add;
use crate::error::not_ported;
use crate::expr::Expr;
use crate::exprtools::{Exponent, Factors};
use crate::numbers::s;
use crate::ops;
use crate::polyhooks::simplify;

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
