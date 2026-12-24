//! The series methods of `core.mul.Mul`.

use crate::basic::{Pattern, has};
use crate::error::{ErrorKind, catch, raise, reraise};
use crate::expr::Expr;
use crate::exprtools::{py_ge, py_gt, py_lt};
use crate::functions::{Hints, ceiling};
use crate::generated::ClassId as C;
use crate::mul::mul;
use crate::numbers::s;
use crate::ops;
use crate::polys::polytools::degree;

use super::expr::{as_leading_term, getn, leadterm, order_term};
use super::protocol::nseries_to;

/// `itertools.product(*lists)`: every choice of one item from each list, the
/// last list varying fastest.
pub(super) fn product<T: Clone>(lists: &[Vec<T>]) -> Vec<Vec<T>> {
    lists.iter().fold(vec![Vec::new()], |chosen, list| {
        chosen
            .iter()
            .flat_map(|start| {
                list.iter().map(|item| {
                    let mut c = start.clone();
                    c.push(item.clone());
                    c
                })
            })
            .collect()
    })
}

/// `except ValueError: return term, S.Zero` around `term.leadterm(x)`.
pub(super) fn leadterm_or_whole(term: &Expr, x: &Expr) -> (Expr, Expr) {
    match catch(|| leadterm(term, x, None, &s::zero())) {
        Ok(lt) => lt,
        Err(e) if e.kind.is_subclass_of(ErrorKind::ValueError) => (term.clone(), s::zero()),
        Err(e) => reraise(e),
    }
}

/// `coeff_exp(term, x)` in `Mul._eval_nseries`.
fn coeff_exp(term: &Expr, x: &Expr) -> (Expr, Expr) {
    let lt = term.as_coeff_exponent(x);
    if lt.0.has(x) {
        return leadterm_or_whole(term, x);
    }
    lt
}

/// `max_degree(e, x)`: the degree in `x`, were nothing to cancel.
fn max_degree(e: &Expr, x: &Expr) -> Expr {
    if e == x {
        return s::one();
    }
    if e.is_Atom() {
        return s::zero();
    }
    if e.is_Add() {
        let mut degrees = e.args().iter().map(|a| max_degree(a, x));
        let first = degrees
            .next()
            .unwrap_or_else(|| raise(ErrorKind::ValueError, "max() iterable argument is empty"));
        return degrees.fold(first, |m, d| if py_gt(&d, &m) { d } else { m });
    }
    if e.is_Mul() {
        return crate::add::add(e.args().iter().map(|a| max_degree(a, x)).collect());
    }
    if e.is_Pow() {
        return ops::mul(&max_degree(e.arg(0), x), e.arg(1));
    }
    s::zero()
}

/// `Mul._eval_nseries(x, n, logx, cdir)`.
pub(super) fn eval_nseries(e: &Expr, x: &Expr, n: &Expr, logx: Option<&Expr>, cdir: &Expr) -> Expr {
    let zero = s::zero();
    let mut n = n.clone();
    let mut ords: Vec<(Expr, Expr)> = Vec::new();
    // sum(t[1] for t in ords if t[1].is_number)
    let sum_of_numbers = |ords: &[(Expr, Expr)]| {
        let numbers = ords.iter().map(|(_, m)| m).filter(|m| m.is_number());
        numbers.fold(s::zero(), |sum, m| ops::add(&sum, m))
    };

    let facs = catch(|| {
        for t in e.args() {
            let (coeff, exp) = leadterm(t, x, None, &zero);
            if coeff.has(x) {
                raise(ErrorKind::ValueError, "");
            }
            ords.push((t.clone(), exp));
        }
        let n0 = sum_of_numbers(&ords);
        let mut facs = Vec::new();
        for (t, m) in &ords {
            let m = if m.is_number() { m } else { &zero };
            let n1 = ceiling(&ops::add(&ops::sub(&n, &n0), m));
            let s = nseries_to(t, x, &n1, logx, cdir);
            if let Some(ns) = getn(&s)
                && py_lt(&ns, &n1)
            {
                // less than expected: reduce n
                n = ops::sub(&n, &ops::sub(&n1, &ns));
            }
            facs.push(s);
        }
        facs
    });
    let facs = match facs {
        Ok(facs) => facs,
        Err(err)
            if err.kind == ErrorKind::PoleError
                || err.kind == ErrorKind::NotImplementedError
                || err.kind.is_subclass_of(ErrorKind::ValueError)
                || err.kind.is_subclass_of(ErrorKind::TypeError) =>
        {
            let mut n0 = sum_of_numbers(&ords);
            if n0.is_nonnegative() == Some(true) {
                n0 = s::zero();
            }
            let n1 = ceiling(&ops::sub(&n, &n0));
            let facs = e.args().iter().map(|t| nseries_to(t, x, &n1, logx, cdir));
            let expanded = mul(facs.collect()).expand(true, &Hints::default());
            let res = crate::powsimp::powsimp_deep_exp(&expanded);
            if has(&res, &[Pattern::Class(C::Order)]) {
                return ops::add(&res, &order_term(x, &n));
            }
            return res;
        }
        Err(err) => reraise(err),
    };

    let mut res = s::zero();
    let ords2: Vec<Vec<Expr>> = facs.iter().map(Expr::add_args).collect();
    for fac in product(&ords2) {
        let (coeffs, powers): (Vec<Expr>, Vec<Expr>) =
            fac.iter().map(|term| coeff_exp(term, x)).unzip();
        let power = powers.iter().fold(s::zero(), |sum, p| ops::add(&sum, p));
        if ops::sub(&power, &n).is_negative() == Some(true) {
            res = ops::add(&res, &ops::mul(&mul(coeffs), &ops::pow(x, &power)));
        }
    }

    if e.is_polynomial(std::slice::from_ref(x)) == Some(true) {
        let done = catch(|| {
            if py_ge(&max_degree(e, x), &n) || degree(e, x) != degree(&res, x) {
                ops::add(&res, &order_term(x, &n))
            } else {
                res.clone()
            }
        });
        match done {
            Ok(res) => return res,
            Err(err) if err.kind.is_subclass_of(ErrorKind::PolynomialError) => {}
            Err(err) => reraise(err),
        }
    }

    if res != *e {
        if ops::sub(e, &res).subs(x, &zero) == zero && py_gt(&n, &zero) {
            let lt = eval_as_leading_term(e, x, logx, cdir);
            if lt == zero {
                return res;
            }
        }
        res = ops::add(&res, &order_term(x, &n));
    }
    res
}

/// `Mul._eval_as_leading_term(x, logx, cdir)`.
pub(super) fn eval_as_leading_term(e: &Expr, x: &Expr, logx: Option<&Expr>, cdir: &Expr) -> Expr {
    let terms = e.args().iter().map(|t| as_leading_term(t, x, logx, cdir));
    mul(terms.collect())
}
