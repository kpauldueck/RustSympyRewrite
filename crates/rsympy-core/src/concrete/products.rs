//! `sympy.concrete.products`.

use crate::error::{ErrorKind, catch_kind, raise};
use crate::expr::Expr;
use crate::exprtools::factor_terms;
use crate::functions::factorials::rf;
use crate::functions::{Hints, exp, log};
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::powsimp::{Combine, powsimp};

use super::hooks;
use super::summations::{is_convergent, sum_range, summation, with_matching_dummies};
use super::with_int_limits::{LimitRef, reversed_limits};
use super::{Limit, limit3, limits, with_limits};

/// `product(f, *symbols)`.
pub fn product(f: &Expr, symbols: &[Limit]) -> Expr {
    let prod = super::product(f, symbols);
    if prod.is_cls(C::Product) {
        prod.doit(&Hints::flags(&[("deep", false)]))
    } else {
        prod
    }
}

/// `Product.doit(**hints)`.
pub(crate) fn doit(e: &Expr, hints: &Hints) -> Expr {
    // first make sure any definite limits have product
    // variables with matching assumptions
    if let Some(did) = with_matching_dummies(e, hints) {
        return did;
    }

    let mut f = e.arg(0).clone();
    for (index, limit) in limits(e).iter().enumerate() {
        let (i, mut a, mut b) = (limit.arg(0), limit.arg(1).clone(), limit.arg(2).clone());
        let dif = &b - &a;
        if dif.is_integer() == Some(true) && dif.is_negative() == Some(true) {
            (a, b) = (&b + 1, &a - 1);
            f = ops::reflected::div(&s::one(), &f);
        }
        match eval_product(&f, i, &a, &b) {
            Some(g) if !g.is_cls(C::NaN) => f = g,
            _ => {
                return with_limits(e.cls(), &powsimp(&f, Combine::All), &limits(e)[index..]);
            }
        }
    }
    if crate::derivative::is_deep(hints) {
        f.doit(hints)
    } else {
        powsimp(&f, Combine::All)
    }
}

/// `Product._eval_product(term, (k, a, n))`.
pub fn eval_product(term: &Expr, k: &Expr, a: &Expr, n: &Expr) -> Option<Expr> {
    let product = |f: &Expr| super::product(f, &[Limit::Expr(limit3(k, a, n))]);
    let count = || n - a + 1;
    if !term.free_symbols().contains(k) {
        if (term - 1).is_zero() == Some(true) {
            return Some(s::one());
        }
        return Some(term.pow(&count()));
    }
    if a == n {
        return Some(term.subs(k, a));
    }

    if term.has_cls(C::KroneckerDelta) && super::delta::has_simple_delta(term, k) {
        return Some(super::delta::deltaproduct(term, &limit3(k, a, n)));
    }

    let dif = n - a;
    let definite = dif.is_Integer();
    if definite
        && dif
            .as_int()
            .is_some_and(|d| *d < rsympy_num::Int::from(100))
    {
        return Some(eval_product_direct(term, k, a, n));
    } else if term.is_polynomial(std::slice::from_ref(k)) == Some(true) {
        // (a term that is not commutative is no Poly, and roots(None) raises)
        let poly = hooks::as_poly(term, k).unwrap_or_else(|| {
            raise(
                ErrorKind::AttributeError,
                "'NoneType' object has no attribute 'is_Poly'",
            )
        });
        let mut big_a = s::one();
        let mut found = 0;
        for (r, m) in hooks::roots(&poly).iter() {
            found += m;
            big_a = big_a * rf(&(a - r), &count()).powi(*m);
        }
        if Some(found) < poly.degree(0) {
            // B = self.func(quo(poly, Q.as_poly(k)), (k, a, n)).doit(): the
            // quotient is a Poly
            raise(
                ErrorKind::AttributeError,
                "'Poly' object has no attribute 'is_polynomial'",
            );
        }
        return Some(poly.lc().pow(&count()) * big_a);
    } else if term.is_Add() {
        let factored = factor_terms(term, false, false, true, true);
        if factored.is_Mul() {
            return eval_product(&factored, k, a, n);
        }
    } else if term.is_Mul() {
        // Factor in part without the summation variable and part with
        let (without_k, with_k) = term.as_coeff_mul_deps(&[crate::basic::Pattern::Expr(k.clone())]);
        if with_k.len() >= 2 {
            // More than one term including k, so still a multiplication
            let (mut exclude, mut include) = (Vec::new(), Vec::new());
            for t in with_k {
                match eval_product(&t, k, a, n) {
                    Some(p) => exclude.push(p),
                    None => include.push(t),
                }
            }
            if exclude.is_empty() {
                return None;
            }
            let arg = crate::mul::new_rawargs(term, include);
            let big_a = crate::mul::mul(exclude);
            let big_b = product(&arg).doit(&Hints::default());
            return Some(without_k.pow(&count()) * big_a * big_b);
        }
        // Just a single term
        let Some(only) = with_k.first() else {
            raise(ErrorKind::IndexError, "tuple index out of range")
        };
        let p =
            eval_product(only, k, a, n).unwrap_or_else(|| product(only).doit(&Hints::default()));
        return Some(without_k.pow(&count()) * p);
    } else if term.is_Pow() {
        let (base, exponent) = (term.arg(0), term.arg(1));
        if !base.has(k) {
            let s = summation(exponent, &[Limit::Expr(limit3(k, a, n))]);
            return Some(base.pow(&s));
        } else if !exponent.has(k)
            && let Some(p) = eval_product(base, k, a, n)
        {
            return Some(p.pow(exponent));
        }
    } else if term.is_cls(C::Product) {
        let evaluated = term.doit(&Hints::default());
        return Some(match eval_product(&evaluated, k, a, n) {
            None => product(&evaluated),
            Some(f) => f,
        });
    }

    if definite {
        return Some(eval_product_direct(term, k, a, n));
    }
    None
}

/// `Product._eval_product_direct(term, (k, a, n))`.
fn eval_product_direct(term: &Expr, k: &Expr, a: &Expr, n: &Expr) -> Expr {
    let count = n - a + 1;
    crate::mul::mul(sum_range(&count).map(|i| term.subs(k, &(a + i))).collect())
}

/// `Product._eval_rewrite_as_Sum(...)`.
pub(crate) fn rewrite_sum(e: &Expr, _args: &[Expr], _h: &Hints) -> Option<Expr> {
    Some(exp(&with_limits(C::Sum, &log(e.arg(0)), limits(e))))
}

/// `Product._eval_simplify(**kwargs)`.
pub fn eval_simplify(e: &Expr, hints: &Hints) -> Expr {
    let rv = crate::simplify::sums::product_simplify(e, hints);
    if hints.is_set("doit") {
        rv.doit(&Hints::default())
    } else {
        rv
    }
}

/// `Product.is_convergent()`.
pub fn product_is_convergent(e: &Expr) -> Expr {
    let term = e.arg(0);
    let sum = |f: &Expr| with_limits(C::Sum, f, limits(e));
    let log_sum = log(term);
    if let Some(v) = catch_kind(ErrorKind::NotImplementedError, || {
        is_convergent(&sum(&log_sum))
    }) {
        return v;
    }
    if super::summations::is_absolutely_convergent(&sum(&(term - 1))) == s::true_() {
        return s::true_();
    }
    raise(
        ErrorKind::NotImplementedError,
        format!("The algorithm to find the product convergence of {term} is not yet implemented"),
    )
}

/// `Product.reverse_order(*indices)`.
pub fn reverse_order(e: &Expr, indices: &[LimitRef]) -> Expr {
    let (sign, limits) = reversed_limits(e, indices);
    with_limits(C::Product, &e.arg(0).powi(sign), &limits)
}
