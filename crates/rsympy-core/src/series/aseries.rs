//! `Expr.aseries`: asymptotic expansion, by Gruntz's algorithm.

use crate::basic::{Pattern, has};
use crate::error::{ErrorKind, catch_kind, not_ported, raise};
use crate::expand::expand_mul;
use crate::expr::Expr;
use crate::facts::Fact;
use crate::functions::{exp, exponential::is_exp, log};
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::order::order_at;
use crate::symbol::dummy;
use rsympy_num::InOrder;

use super::expr::{as_leading_term, get_o, remove_o, series};
use super::gruntz::{mrv, rewrite};

/// `self.args[0]`, which is the exponent of an `exp`.
fn first_arg(e: &Expr) -> &Expr {
    e.args()
        .first()
        .unwrap_or_else(|| raise(ErrorKind::IndexError, "tuple index out of range"))
}

/// `e.aseries(x, n, bound, hir)`: the asymptotic series expansion of `e` for
/// `x -> oo`.
///
/// This algorithm is directly induced from the limit computational algorithm
/// provided by Gruntz. The overall idea is first to look for the most rapidly
/// varying subexpression `w` of `e` and then to expand `e` in a series in
/// `w`. Then the same thing is recursively done on the leading coefficient
/// till we get constant coefficients. If the most rapidly varying
/// subexpression of `e` is `e` itself, the algorithm tries to find a
/// normalised representation of the mrv set and rewrites `e` using it.
pub fn aseries(e: &Expr, x: Option<&Expr>, n: i64, bound: i64, hir: bool) -> Expr {
    let Some(x) = x else {
        raise(
            ErrorKind::AttributeError,
            "'NoneType' object has no attribute 'is_positive'",
        )
    };
    if x.is_positive().is_none() && x.is_negative().is_none() {
        let xpos = dummy(Some("x"), &[(Fact::Positive, true)]);
        return aseries(&e.subs(x, &xpos), Some(&xpos), n, bound, hir).subs(&xpos, x);
    }
    expand_about_infinity(e, x, n, bound, hir, &mut Vec::new())
}

/// [`aseries`] for an `x` with a known sign. `active` has the calls that
/// wait for this one: `exp(x).aseries(x, bound=2)` comes back to itself, and
/// SymPy recurses until Python gives up.
fn expand_about_infinity(
    e: &Expr,
    x: &Expr,
    n: i64,
    bound: i64,
    hir: bool,
    active: &mut Vec<(Expr, i64, bool)>,
) -> Expr {
    let call = (e.clone(), bound, hir);
    if active.contains(&call) {
        raise(
            ErrorKind::RecursionError,
            "maximum recursion depth exceeded",
        );
    }
    active.push(call);
    let result = expand_leading(e, x, n, bound, hir, active);
    active.pop();
    result
}

fn expand_leading(
    e: &Expr,
    x: &Expr,
    n: i64,
    bound: i64,
    hir: bool,
    active: &mut Vec<(Expr, i64, bool)>,
) -> Expr {
    let Some((om, exps)) = catch_kind(ErrorKind::PoleError, || mrv(e, x)) else {
        return e.clone();
    };

    // We move one level up by replacing `x` by `exp(x)`, and then
    // computing the asymptotic series for f(exp(x)). Then asymptotic series
    // can be obtained by moving one-step back, by replacing x by ln(x).
    if om.vars.contains_key(x) {
        let s =
            expand_about_infinity(&e.subs(x, &exp(x)), x, n, bound, hir, active).subs(x, &log(x));
        if get_o(&s).is_some() {
            let rest = ops::div(&s::one(), &ops::pow(x, &Expr::integer(n)));
            return ops::add(&s, &order_at(&rest, vec![(x.clone(), s::infinity())]));
        }
        return s;
    }

    let k = dummy(Some("k"), &[(Fact::Positive, true)]);
    // f is rewritten in terms of omega
    let (mut func, mut logw) = rewrite(&exps, &om, x, &k);

    if om.vars.contains_key(e) {
        if bound <= 0 {
            return e.clone();
        }
        if !is_exp(e) || !e.is_cls(C::Exp) {
            not_ported("Expr.aseries of a most rapidly varying power");
        }
        let s = expand_about_infinity(e.arg(0), x, n, bound, false, active);
        if s.args().is_empty() {
            raise(ErrorKind::TypeError, "a missing argument");
        }
        let s = s.func(s.args().iter().map(remove_o).collect());
        let inverse = ops::div(&s::one(), x);
        let res = catch_kind(ErrorKind::PoleError, || {
            let at_zero = as_leading_term(&s.subs(x, &inverse), x, None, &s::zero());
            exp(&at_zero.subs(x, &inverse))
        });
        let res = res.unwrap_or_else(|| e.clone());

        func = ops::div(&exp(&ops::sub(e.arg(0), first_arg(&res))), &k);
        logw = log(&ops::div(&s::one(), &res));
    }

    let zero = s::zero();
    let series = expand_mul(&series(&func, Some(&k), &zero, n, "+", None, &zero), true);
    // Hierarchical series
    if hir {
        return series.subs(&k, &exp(&logw));
    }

    let o = get_o(&series);
    let mut terms: Vec<_> = remove_o(&series)
        .add_args()
        .into_iter()
        .map(|t| {
            let (coeff, expo) = t.as_coeff_exponent(&k);
            (crate::rounding::expr_int(&expo), t, coeff, expo)
        })
        .collect();
    terms.in_order_by(|a, b| a.0.cmp(&b.0));
    let mut s = s::zero();
    let mut has_ord = false;

    // Then we recursively expand these coefficients one by one into
    // their asymptotic series in terms of their most rapidly varying subexpressions.
    for (_, t, coeff, expo) in terms {
        if has(&coeff, &[Pattern::Expr(x.clone())]) {
            // Recursive step
            let snew = expand_about_infinity(&coeff, x, n, bound - 1, false, active);
            if get_o(&snew).is_some() {
                if has_ord {
                    break;
                }
                has_ord = true;
            }
            s = ops::add(&s, &ops::mul(&snew, &ops::pow(&k, &expo)));
        } else {
            s = ops::add(&s, &t);
        }
    }

    match o {
        Some(o) if !has_ord => ops::add(&s, &o),
        _ => s,
    }
    .subs(&k, &exp(&logw))
}
