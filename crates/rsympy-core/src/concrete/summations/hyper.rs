//! `eval_sum_hyper`: infinite sums as hypergeometric functions.

use crate::basic::{Pattern, is_illegal};
use crate::error::not_ported;
use crate::expr::Expr;
use crate::exprtools::fraction;
use crate::functions::piecewise::piecewise;
use crate::generated::ClassId as C;
use crate::logic::boolalg::and;
use crate::numbers::{py_eq, s};
use crate::symbol::dummy;

use super::super::{Limit, hooks, sum};

/// `_eval_sum_hyper(f, i, a)`: the sum of `f` for `i` from `a` to infinity,
/// and the condition under which it converges.
fn eval_sum_hyper_(f: &Expr, i: &Expr, a: &Expr) -> Option<(Expr, Expr)> {
    if !py_eq(a, &s::zero()) {
        return eval_sum_hyper_(&f.subs(i, &(i + a)), i, &s::zero());
    }

    if py_eq(&f.subs(i, &s::zero()), &s::zero()) {
        let d = dummy(Some("i"), &hooks::POSITIVE_INTEGER);
        if hooks::simplifies_to_zero(&f.subs(i, &d)) {
            return Some((s::zero(), s::true_()));
        }
        return eval_sum_hyper_(&f.subs(i, &(i + 1)), i, &s::zero());
    }

    let mut hs = hooks::hypersimp(f, i)?;
    if hs.is_Float() {
        hs = hooks::nsimplify(&hs);
    }

    let (numer, denom) = fraction(&hooks::factor(&hs), false);

    let deps = [Pattern::Expr(i.clone())];
    let mut ab = Vec::new();
    let mut params: Vec<Vec<Expr>> = Vec::new();
    for part in [numer, denom] {
        let (mut c, factors) = part.as_coeff_mul_deps(&deps);
        let mut ps = Vec::new();
        for fac in factors {
            let (fac, mul) = if fac.is_Pow() {
                let mul = fac.arg(1).as_int()?;
                (fac.arg(0).clone(), mul.as_i64().unwrap_or(i64::MAX))
            } else {
                (fac, 1)
            };
            let p = match hooks::poly(&fac, i) {
                hooks::InPoly::Coeffs(p) => p,
                _ => not_ported("_eval_sum_hyper: Poly (sympy.polys)"),
            };
            let [n, m] = p.as_slice() else {
                return None;
            };
            c = c * m.powi(mul);
            ps.extend(std::iter::repeat_n(
                n / m,
                usize::try_from(mul).unwrap_or(0),
            ));
        }
        ab.push(c);
        params.push(ps);
    }

    // Add "1" to numerator parameters, to account for implicit n! in
    // hypergeometric series.
    params[0].push(s::one());
    let x = &ab[0] / &ab[1];
    let (h, convergence) = hooks::hyper_sum(&params[0], &params[1], &x);
    let f = hooks::combsimp(f);
    Some((f.subs(i, &s::zero()) * h, convergence))
}

/// `eval_sum_hyper(f, (i, a, b))`.
pub fn eval_sum_hyper(f: &Expr, i_a_b: &Expr) -> Option<Expr> {
    let (i, a, b) = (i_a_b.arg(0), i_a_b.arg(1), i_a_b.arg(2));

    if hooks::is_hypergeometric(f, i) == Some(false) {
        return None;
    }

    if (b - a).is_Integer() {
        // We are never going to do better than doing the sum in the obvious way
        return None;
    }

    let old_sum = || sum(f, &[Limit::Expr(i_a_b.clone())]);
    let or_old =
        |res: Expr, cond: Expr| Some(piecewise(vec![(res, cond), (old_sum(), s::true_())]));
    let false_ = s::false_();

    if !b.is_cls(C::Infinity) {
        if a.is_cls(C::NegativeInfinity) {
            if let Some((res, cond)) = eval_sum_hyper_(&f.subs(i, &-i), i, &-b) {
                return or_old(res, cond);
            }
        } else {
            // sum(x.count(_) for _ in _illegal), of an expression and of
            // the pair _eval_sum_hyper returns
            let had = f.preorder().iter().filter(|e| is_illegal(e)).count();
            let count =
                |r: &(Expr, Expr)| usize::from(is_illegal(&r.0)) + usize::from(is_illegal(&r.1));
            // check that no extra illegals are introduced
            let res1 = eval_sum_hyper_(f, i, a).filter(|r| count(r) <= had)?;
            let res2 = eval_sum_hyper_(f, i, &(b + 1)).filter(|r| count(r) <= had)?;
            let cond = and(vec![res1.1, res2.1]);
            if cond == false_ {
                return None;
            }
            return or_old(res1.0 - res2.0, cond);
        }
    }

    if a.is_cls(C::NegativeInfinity) {
        let res1 = eval_sum_hyper_(&f.subs(i, &-i), i, &s::one());
        let res2 = eval_sum_hyper_(f, i, &s::zero());
        let ((res1, cond1), (res2, cond2)) = res1.zip(res2)?;
        let cond = and(vec![cond1, cond2]);
        if cond == false_ || crate::sets::as_set::as_set(&cond).is_cls(C::EmptySet) {
            return None;
        }
        return or_old(res1 + res2, cond);
    }

    // Now b == oo, a != -oo
    let (r, c) = eval_sum_hyper_(f, i, a)?;
    if c == false_ {
        if r.is_number() {
            let f = f.subs(i, &(dummy(Some("i"), &hooks::POSITIVE_INTEGER) + a));
            if f.is_positive() == Some(true) || f.is_zero() == Some(true) {
                return Some(s::infinity());
            } else if f.is_negative() == Some(true) {
                return Some(s::negative_infinity());
            }
        }
        return None;
    }
    or_old(r, c)
}
