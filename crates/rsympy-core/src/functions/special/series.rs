//! What the series methods of the special functions have in common.

use crate::error::{ErrorKind, catch_kind, raise};
use crate::functions::floor;
use crate::numbers::float_to_rational;
use crate::order::order;
use crate::series::function::range_stop;
use crate::series::hooks::prelude::*;

/// `Rational(p, 2)`.
pub(super) fn half_of(p: &Expr) -> Expr {
    let p = if p.is_Float() {
        float_to_rational(p)
    } else {
        p.clone()
    };
    if !p.is_Rational() {
        raise(ErrorKind::TypeError, format!("invalid input: {p}"));
    }
    p / 2
}

/// `try: _, exp = z.leadterm(x)`; `None` for `except (ValueError,
/// NotImplementedError)`.
pub(super) fn leading_exponent(z: &Expr, x: &Expr) -> Option<Expr> {
    catch_kind(ErrorKind::ValueError, || {
        catch_kind(ErrorKind::NotImplementedError, || {
            leadterm(z, x, None, &s::zero()).1
        })
    })
    .flatten()
}

/// `Order(x**n, x)`.
pub(super) fn order_of(x: &Expr, n: &Expr) -> Expr {
    order(&ops::pow(x, n), std::slice::from_ref(x))
}

/// The end of `range(.., (newn + 1)//2)`.
pub(super) fn terms_needed(newn: &Expr) -> i64 {
    range_stop(&floor(&((newn + 1) / 2)))
}

/// `[first, next(first, k), next(.., k'), ...]` for the `k` in `range`.
pub(super) fn product_terms(
    first: Expr,
    range: std::ops::Range<i64>,
    mut next: impl FnMut(Expr, i64) -> Expr,
) -> Vec<Expr> {
    let mut terms = vec![first];
    for k in range {
        let last = terms.last().expect("not empty").clone();
        terms.push(next(last, k));
    }
    terms
}

/// `point in (S.Infinity, S.NegativeInfinity)`.
pub(super) fn at_infinities(point: &Expr) -> bool {
    is_any(point, &[C::Infinity, C::NegativeInfinity])
}
