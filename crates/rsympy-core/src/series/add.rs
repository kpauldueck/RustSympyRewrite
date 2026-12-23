//! The series methods of `core.add.Add`.

use crate::add::{add, from_args};
use crate::basic::{Pattern, has};
use crate::error::{ErrorKind, catch, raise, reraise};
use crate::expand::expand_mul;
use crate::expr::Expr;
use crate::functions::Hints;
use crate::functions::piecewise::piecewise_fold;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::ops;
use crate::order::{contains, order};
use crate::polyhooks::cancel;
use crate::powsimp::{Combine, powsimp};
use crate::symbol::dummy;

use super::expr::{as_leading_term, except_not_implemented, get_o, getn, remove_o};
use super::outside::trigsimp;
use super::protocol::{eval_nseries_to, nseries_to};

/// `Add._eval_nseries(x, n, logx, cdir)`.
pub(super) fn eval_nseries(e: &Expr, x: &Expr, n: &Expr, logx: Option<&Expr>, cdir: &Expr) -> Expr {
    let terms = e.args().iter().map(|t| nseries_to(t, x, n, logx, cdir));
    add(terms.collect())
}

/// `x in o` for an Order `o`.
fn is_in(x: &Expr, o: &Expr) -> bool {
    contains(o, x)
        .unwrap_or_else(|| raise(ErrorKind::TypeError, "contains did not evaluate to a bool"))
}

/// `Add._eval_as_leading_term(x, logx, cdir)`.
pub(super) fn eval_as_leading_term(e: &Expr, x: &Expr, logx: Option<&Expr>, cdir: &Expr) -> Expr {
    let o = get_o(e).unwrap_or_else(|| order(&s::zero(), &[]));
    let mut old = remove_o(e);

    if has(&old, &[Pattern::Class(C::Piecewise)]) {
        old = piecewise_fold(&old, Some(true));
    }

    // This expansion is the last part of expand_log. expand_log also calls
    // expand_mul with factor=True, which would be more expensive
    if e.args().iter().any(|a| a.is_cls(C::Log)) {
        let logflags = Hints::flags(&[
            ("log", true),
            ("mul", false),
            ("power_exp", false),
            ("power_base", false),
            ("multinomial", false),
            ("basic", false),
            ("force", false),
            ("factor", false),
        ]);
        old = old.expand(true, &logflags);
    }
    let expr = expand_mul(&old, true);

    if !expr.is_Add() {
        return as_leading_term(&expr, x, logx, cdir);
    }

    let infinite = expr.args().iter().filter(|t| t.is_infinite() == Some(true));
    let infinite: Vec<Expr> = infinite.cloned().collect();

    let logx_or_dummy = logx.cloned().unwrap_or_else(|| dummy(Some("logx"), &[]));
    let leading_terms = expr
        .args()
        .iter()
        .map(|t| as_leading_term(t, x, Some(&logx_or_dummy), cdir))
        .collect::<Vec<_>>();

    // (`not min` is never true)
    let mut min = order(&s::zero(), &[]);
    let mut new_expr = s::zero();
    let least = catch(|| {
        for term in &leading_terms {
            let order = order(term, std::slice::from_ref(x));
            if !is_in(&order, &min) {
                min = order;
                new_expr = term.clone();
            } else if is_in(&min, &order) {
                new_expr = ops::add(&new_expr, term);
            }
        }
    });
    match least {
        Ok(()) => {}
        Err(err) if err.kind.is_subclass_of(ErrorKind::TypeError) => return expr,
        Err(err) => reraise(err),
    }

    if logx.is_none() {
        new_expr = new_expr.subs(&logx_or_dummy, &crate::functions::log(x));
    }

    let mut is_zero = new_expr.is_zero();
    if is_zero.is_none() {
        new_expr = cancel(&trigsimp(&new_expr));
        is_zero = new_expr.is_zero();
    }
    if is_zero == Some(true) {
        // simple leading term analysis gave us cancelled terms but we have to send
        // back a term, so compute the leading term (via series)
        let n0 = match except_not_implemented(|| getn(&min)) {
            None => s::one(),
            Some(Some(n0)) => n0,
            Some(None) => raise(
                ErrorKind::AttributeError,
                "'NoneType' object has no attribute 'has'",
            ),
        };
        let n0 = if n0.has_a(Tag::Symbol) { s::one() } else { n0 };
        let mut incr = s::one();
        let two = Expr::integer(2);
        loop {
            let n = ops::add(&n0, &incr);
            let res = cancel(&eval_nseries_to(&old, x, &n, logx, cdir));
            let res = trigsimp(&powsimp(&res, Combine::All));
            if !res.is_Order() {
                return as_leading_term(&res, x, logx, cdir);
            }
            incr = ops::mul(&incr, &two);
        }
    }
    if new_expr.is_cls(C::NaN) {
        // old.func._from_args(infinite) + o
        if !old.is_Add() {
            crate::error::not_ported("Add._eval_as_leading_term: _from_args of another class");
        }
        return ops::add(&from_args(infinite, None), &o);
    }
    new_expr
}

/// `Add.extract_leading_order(symbols, point)`: the leading terms, each with
/// its order.
pub fn extract_leading_order(
    e: &Expr,
    symbols: &[Expr],
    point: Option<&[Expr]>,
) -> Vec<(Expr, Expr)> {
    let zeros = vec![s::zero(); symbols.len()];
    let point = point.filter(|p| !p.is_empty()).unwrap_or(&zeros);
    let vp: Vec<Expr> = symbols
        .iter()
        .zip(point)
        .map(|(v, p)| crate::derivative::pair(v, p))
        .collect();
    let mut lst: Vec<(Expr, Expr)> = Vec::new();
    for ef in e.args() {
        let of = order(ef, &vp);
        if lst
            .iter()
            .any(|(_, o)| contains(o, &of) == Some(true) && *o != of)
        {
            continue;
        }
        let mut new_lst = vec![(ef.clone(), of.clone())];
        for (e, o) in lst {
            if !(contains(&of, &o) == Some(true) && o != of) {
                new_lst.push((e, o));
            }
        }
        lst = new_lst;
    }
    lst
}
