//! The series methods of `core.mul.Mul`.

use std::collections::BTreeMap;

use rsympy_num::Rational;

use crate::add::add;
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
use super::protocol::nseries;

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

/// The exponent `p` of `O(x**p)` for `x` to 0.
fn order_exponent(e: &Expr, x: &Expr) -> Option<Rational> {
    let at_zero = e.is_cls(C::Order) && e.args().len() == 2 && *e.arg(1).arg(0) == *x;
    if !at_zero || !e.arg(1).arg(1).is_cls(C::Zero) {
        return None;
    }
    let (b, p) = e.arg(0).as_base_exp();
    match p.as_rational() {
        Some(p) if b == *x => Some(p),
        _ => e.arg(0).is_cls(C::One).then(|| Rational::from(0)),
    }
}

/// [`product_below`] for sums of `c*x**p` and `O(x**p)` with rational
/// numbers, given as `(c, p)` and `(O(x**p), 0)`: a product of polynomials.
fn rational_product_below(facs: &[Vec<(Expr, Expr)>], x: &Expr, bound: &Rational) -> Option<Expr> {
    let zero = || Rational::from(0);
    // the polynomials, and the exponents of the orders
    let mut polys: Vec<Vec<(Rational, Rational)>> = Vec::new();
    let mut orders: Vec<Option<Rational>> = Vec::new();
    for fac in facs {
        let (mut poly, mut order) = (Vec::new(), None);
        for (c, p) in fac {
            let p = p.as_rational()?;
            match c.as_rational() {
                Some(c) => poly.push((c, p)),
                None if order.is_none() && p.is_zero() => order = Some(order_exponent(c, x)?),
                None => return None,
            }
        }
        polys.push(poly);
        orders.push(order);
    }

    // The least exponent of a product with an order in it: for both cases,
    // without and with one so far, the sums of the exponents of the other
    // terms and of all.
    let mut least: Vec<(bool, Rational, Rational)> = vec![(false, zero(), zero())];
    for (poly, order) in polys.iter().zip(&orders) {
        let low = poly.iter().map(|(_, p)| p).min();
        let mut next = Vec::new();
        for (with, known, all) in &least {
            if let Some(p) = low {
                next.push((*with, known + p, all + p));
            }
            if let Some(p) = order {
                next.push((true, known.clone(), all + p));
            }
        }
        if next.len() > 4096 {
            return None;
        }
        least = next;
    }
    let least = least.into_iter().filter(|(with, p, _)| *with && p < bound);
    let least = least.map(|(_, _, all)| all).min();

    let mut out: BTreeMap<Rational, Rational> = BTreeMap::new();
    out.insert(zero(), Rational::from(1));
    for poly in &polys {
        let mut next = BTreeMap::new();
        for (c, p) in poly {
            for (q, d) in &out {
                let sum = next.entry(q + p).or_insert_with(zero);
                *sum = &*sum + &(d * c);
            }
        }
        out = next;
    }
    let below = out.iter().filter(|(p, _)| *p < bound);
    let mut terms: Vec<Expr> = below
        .map(|(p, c)| {
            let p = ops::pow(x, &Expr::from_rational(p));
            ops::mul(&Expr::from_rational(c), &p)
        })
        .collect();
    terms.extend(least.map(|p| order_term(x, &Expr::from_rational(&p))));
    Some(add(terms))
}

/// The terms of the product of the sums `facs` with a power of `x` below `n`:
/// the loop over `product(*ords2)` in `Mul._eval_nseries`.
fn product_below(facs: &[Expr], x: &Expr, n: &Expr) -> Expr {
    let terms = |fac: &Expr| fac.add_args().iter().map(|t| coeff_exp(t, x)).collect();
    let facs: Vec<Vec<(Expr, Expr)>> = facs.iter().map(terms).collect();
    let all = || facs.iter().flatten();
    let number = |e: &Expr| e.as_rational();
    let bound = number(n).filter(|_| all().all(|(_, p)| p.is_Rational()));
    let Some(bound) = bound else {
        let mut res = s::zero();
        for fac in product(&facs) {
            let power = fac.iter().fold(s::zero(), |sum, (_, p)| ops::add(&sum, p));
            if ops::sub(&power, n).is_negative() == Some(true) {
                let coeffs = mul(fac.iter().map(|(c, _)| c.clone()).collect());
                res = ops::add(&res, &ops::mul(&coeffs, &ops::pow(x, &power)));
            }
        }
        return res;
    };
    if let Some(res) = rational_product_below(&facs, x, &bound) {
        return res;
    }

    // the least power that the factors from each one on add
    let mut least = vec![Rational::from(0)];
    for fac in facs.iter().rev() {
        let own = fac
            .iter()
            .filter_map(|(_, p)| number(p))
            .min()
            .expect("a term");
        least.push(&own + least.last().expect("not empty"));
    }
    least.reverse();
    // (the terms in the order of `product`)
    fn walk(
        facs: &[Vec<(Expr, Expr)>],
        least: &[Rational],
        room: &Rational,
        chosen: &mut Vec<Expr>,
        found: &mut dyn FnMut(&[Expr], &Rational),
    ) {
        if least[0] >= *room {
            return;
        }
        let Some((fac, rest)) = facs.split_first() else {
            return found(chosen, room);
        };
        for (c, p) in fac {
            chosen.push(c.clone());
            let room = room - &p.as_rational().expect("a rational number");
            walk(rest, &least[1..], &room, chosen, found);
            chosen.pop();
        }
    }
    let mut res = s::zero();
    walk(
        &facs,
        &least,
        &bound,
        &mut Vec::new(),
        &mut |coeffs, room| {
            let power = Expr::from_rational(&(&bound - room));
            res = ops::add(&res, &ops::mul(&mul(coeffs.to_vec()), &ops::pow(x, &power)));
        },
    );
    res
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
            let s = nseries(t, x, &n1, logx, cdir);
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
            let facs = e.args().iter().map(|t| nseries(t, x, &n1, logx, cdir));
            let expanded = mul(facs.collect()).expand(true, &Hints::default());
            let res = crate::powsimp::powsimp_deep_exp(&expanded);
            if has(&res, &[Pattern::Class(C::Order)]) {
                return ops::add(&res, &order_term(x, &n));
            }
            return res;
        }
        Err(err) => reraise(err),
    };

    let mut res = product_below(&facs, x, &n);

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
