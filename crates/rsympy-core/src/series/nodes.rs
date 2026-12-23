//! The series methods of `Derivative`, `Subs` (`core.function`) and
//! `Integral` (`integrals.integrals`).

use crate::add::add;
use crate::basic::Pattern;
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;

use super::expr::{as_leading_term, get_o, remove_o};
use super::lseries::{Terms, series_terms};
use super::outside::integrate;
use super::protocol::nseries_to;

/// `d.variables`.
fn variables(d: &Expr) -> Vec<Expr> {
    crate::derivative::variables(d)
}

/// `Derivative(f, *variables)`.
fn derive(f: &Expr, variables: &[Expr]) -> Expr {
    crate::derivative::derivative(f, variables)
}

/// `Derivative._eval_nseries(x, n, logx, cdir)`.
pub(super) fn derivative_eval_nseries(e: &Expr, x: &Expr, n: &Expr, logx: Option<&Expr>) -> Expr {
    let arg = nseries_to(e.arg(0), x, n, logx, &s::zero());
    let dx = variables(e);
    let mut rv: Vec<Expr> = remove_o(&arg)
        .add_args()
        .iter()
        .map(|a| derive(a, &dx))
        .collect();
    if let Some(o) = get_o(&arg) {
        rv.push(ops::div(&o, x));
    }
    add(rv)
}

/// `Derivative._eval_as_leading_term(x, logx, cdir)`.
pub(super) fn derivative_eval_as_leading_term(e: &Expr, x: &Expr) -> Expr {
    let dx = variables(e);
    let mut d = s::zero();
    for leading_term in series_terms(e.arg(0), x) {
        d = crate::derivative::diff_function(&leading_term, &dx, crate::derivative::EVALUATED);
        if d != s::zero() {
            break;
        }
    }
    d
}

/// `Derivative._eval_lseries(x, logx, cdir)`.
pub(super) fn derivative_eval_lseries(terms: Terms, e: &Expr) -> Terms {
    let dx = variables(e);
    Box::new(terms.map(move |term| derive(&term, &dx)))
}

/// The variables and the point of a `Subs`.
fn subs_parts(e: &Expr) -> (&[Expr], &[Expr]) {
    (e.arg(1).args(), e.arg(2).args())
}

/// `Subs._eval_nseries(x, n, logx, cdir)`.
pub(super) fn subs_eval_nseries(e: &Expr, x: &Expr, n: &Expr, logx: Option<&Expr>) -> Expr {
    let (vars, point) = subs_parts(e);
    // x may be the variable being substituted into
    let other = point.iter().position(|p| p == x).map_or(x, |i| &vars[i]);
    let arg = nseries_to(e.arg(0), other, n, logx, &s::zero());
    let terms = remove_o(&arg).add_args();
    let rv = terms.iter().map(|a| {
        let mut args = vec![a.clone()];
        args.extend_from_slice(&e.args()[1..]);
        e.func(args)
    });
    let rv = add(rv.collect());
    match get_o(&arg) {
        Some(o) => ops::add(&rv, &o.subs(other, x)),
        None => rv,
    }
}

/// `Subs._eval_as_leading_term(x, logx, cdir)`.
pub(super) fn subs_eval_as_leading_term(e: &Expr, x: &Expr) -> Expr {
    let (vars, point) = subs_parts(e);
    let zero = s::zero();
    if let Some(i) = point.iter().position(|p| p == x) {
        return as_leading_term(e.arg(0), &vars[i], None, &zero);
    }
    if vars.contains(x) {
        // if `x` is a dummy variable, it means it won't exist after the
        // substitution has been performed:
        return e.clone();
    }
    // The variable is independent of the substitution:
    as_leading_term(e.arg(0), x, None, &zero)
}

/// The variable to expand an Integral's function in: `x`, or the
/// integration variable of the first limit with `x` in its bounds.
pub(super) fn integral_variable(e: &Expr, x: &Expr) -> Expr {
    crate::concrete::limits(e)
        .iter()
        .find(|l| l.args()[1..].contains(x))
        .map_or_else(|| x.clone(), |l| l.arg(0).clone())
}

/// `Integral._eval_nseries(x, n, logx, cdir)`.
pub(super) fn integral_eval_nseries(e: &Expr, x: &Expr, n: &Expr, logx: Option<&Expr>) -> Expr {
    let symb = integral_variable(e, x);
    let (terms, order) = nseries_to(e.arg(0), &symb, n, logx, &s::zero())
        .as_coeff_add_deps(&[Pattern::Class(C::Order)]);
    let order = add(order.iter().map(|o| o.subs(&symb, x)).collect());
    ops::add(
        &integrate(&terms, crate::concrete::limits(e)),
        &ops::mul(&order, x),
    )
}

/// `Integral._eval_as_leading_term(x, logx, cdir)`.
pub(super) fn integral_eval_as_leading_term(e: &Expr, x: &Expr) -> Expr {
    let mut last = None;
    for leading_term in series_terms(e.arg(0), x) {
        let found = leading_term != s::zero();
        last = Some(leading_term);
        if found {
            break;
        }
    }
    let leading_term = last.expect("lseries yields a term");
    integrate(&leading_term, &e.args()[1..])
}
