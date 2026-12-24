//! `FormalPowerSeriesProduct`, `FormalPowerSeriesCompose` and
//! `FormalPowerSeriesInverse`: their terms up to an order.
//!
//! The args are the series they are made of.

use super::{
    bell_coeff_seq, check_same_point, coeff_bell, fact_seq, formula, is_formal, part, parts,
    sign_seq, variable_and_formula, x, zero_coeff,
};
use crate::add::add as new_add;
use crate::construct;
use crate::discrete::Number;
use crate::discrete::convolutions::{Options, convolution};
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::series::sequences;
use crate::series::series_class::count;

/// The ValueErrors of `product` and `compose`.
fn check_operand(a: &Expr, b: &Expr) {
    if !is_formal(b) {
        raise(
            ErrorKind::ValueError,
            "Both series should be an instance of FormalPowerSeries class.",
        );
    }
    check_same_point(a, b);
    if !crate::numbers::py_eq(x(a), x(b)) {
        raise(
            ErrorKind::ValueError,
            "Both series should have the same symbol.",
        );
    }
}

/// `a.product(b)`.
pub fn product(a: &Expr, b: &Expr) -> Expr {
    check_operand(a, b);
    construct::raw(C::FormalPowerSeriesProduct, vec![a.clone(), b.clone()])
}

/// `a.compose(b)`: `a(b(x))`.
pub fn compose(a: &Expr, b: &Expr) -> Expr {
    check_operand(a, b);
    let free = [crate::basic::Pattern::Expr(x(b).clone())];
    if !zero_coeff(b).as_coeff_mul_deps(&free).0.is_cls(C::Zero) {
        raise(
            ErrorKind::ValueError,
            "The formal power series of the inner function should not have any constant \
             coefficient term.",
        );
    }
    construct::raw(C::FormalPowerSeriesCompose, vec![a.clone(), b.clone()])
}

/// `a.inverse()`: `1/a`.
pub fn inverse(a: &Expr) -> Expr {
    if zero_coeff(a).is_zero() == Some(true) {
        raise(
            ErrorKind::ValueError,
            "Constant coefficient should exist for an inverse of a formal power series to exist.",
        );
    }
    construct::raw(C::FormalPowerSeriesInverse, vec![a.clone()])
}

/// `series.ffps`: the first series.
pub fn ffps(e: &Expr) -> &Expr {
    part(e, 0)
}

/// `series.gfps`: the second series.
pub fn gfps(e: &Expr) -> &Expr {
    if e.is_cls(C::FormalPowerSeriesInverse) {
        raise(
            ErrorKind::ValueError,
            "Only one function is considered while performing inverse of a formal power series.",
        );
    }
    part(e, 1)
}

/// `series.function`.
pub(super) fn function(e: &Expr) -> Expr {
    let f = super::function(ffps(e));
    match e.cls() {
        C::FormalPowerSeriesProduct => ops::mul(&f, &super::function(gfps(e))),
        C::FormalPowerSeriesCompose => f.subs(x(ffps(e)), &super::function(gfps(e))),
        C::FormalPowerSeriesInverse => ops::div(&s::one(), &f),
        // FiniteFormalPowerSeries: self.args[0]
        _ => ffps(e).clone(),
    }
}

/// `series._eval_terms(n)`: the terms of degree below `n`.
pub(super) fn eval_terms(e: &Expr, n: &Expr) -> Expr {
    let first = ffps(e);
    let power = |i: i64| sequences::coeff(parts(first).1, &Expr::integer(i));
    let last = count(n).as_i64().unwrap_or(i64::MAX);
    let composition = |outer: &Expr, inner: &Expr| {
        let factorials = fact_seq(first);
        let mut terms = vec![zero_coeff(first)];
        for i in 1..last {
            let at = Expr::integer(i);
            let seq = ops::mul(outer, &coeff_bell(inner, &at));
            let sum = new_add(sequences::slice(&seq, None, Some(&at), None));
            let term = ops::div(&sum, &sequences::coeff(&factorials, &at));
            terms.push(ops::mul(&term, &power(i)));
        }
        new_add(terms)
    };
    match e.cls() {
        C::FormalPowerSeriesProduct => {
            let from_zero = |series: &Expr| -> Vec<Number> {
                let (k, f) = variable_and_formula(parts(series).0);
                let seq = formula(&f, &k, s::zero(), s::infinity());
                let items = sequences::slice(&seq, None, Some(n), None);
                items.into_iter().map(Number::Expr).collect()
            };
            let (a, b) = (from_zero(first), from_zero(gfps(e)));
            let coefficients = convolution(&a, &b, &Options::default());
            let terms = (0..last)
                .zip(&coefficients)
                .map(|(i, c)| ops::mul(&c.to_expr(), &power(i)));
            new_add(terms.collect())
        }
        C::FormalPowerSeriesCompose => composition(&bell_coeff_seq(first), gfps(e)),
        C::FormalPowerSeriesInverse => composition(&aux_seq(e), first),
        _ => raise(
            ErrorKind::NotImplementedError,
            format!("({e})._eval_terms()"),
        ),
    }
}

/// `series.aux_seq` of an inverse.
pub fn aux_seq(e: &Expr) -> Expr {
    let first = ffps(e);
    let k = sequences::variables(parts(first).1).swap_remove(0);
    let exponent = ops::neg(&ops::add(&k, &s::one()));
    let powers = ops::pow(&zero_coeff(first), &exponent);
    let powers = formula(&powers, &k, s::one(), s::infinity());
    ops::mul(&ops::mul(&sign_seq(first), &fact_seq(first)), &powers)
}
