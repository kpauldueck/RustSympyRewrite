//! `simplify` for `Sum` and `Product`: the helpers in
//! `sympy/simplify/simplify.py` and the `_eval_simplify` methods in
//! `sympy/concrete`.

use crate::add::add;
use crate::concrete::{limits, with_limits};
use crate::containers::tuple;
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::exprtools::factor_terms;
use crate::functions::Hints;
use crate::generated::ClassId as C;
use crate::mul::mul;
use crate::numbers::s;
use crate::ops;
use crate::py::PyDict;

use super::pipeline::{SimplifyOptions, simplify, simplify_with};

/// `expand(e)`.
fn expand(e: &Expr) -> Expr {
    e.expand(true, &Hints::default())
}

fn is_sum(e: &Expr) -> bool {
    e.is_cls(C::Sum)
}

/// `sum_simplify(s, **kwargs)`: the main function for Sum simplification.
pub fn sum_simplify(e: &Expr, opts: &SimplifyOptions) -> Expr {
    let mut e = e.clone();
    if !e.is_Add() {
        let reps: PyDict<Expr, Expr> = e
            .atoms_where(Expr::is_Add)
            .into_iter()
            .filter(|a| a.has_cls(C::Sum))
            .map(|a| (a.clone(), sum_simplify(&a, opts)))
            .collect();
        e = e.xreplace(&reps);
    }
    e = expand(&e);
    if !e.is_Add() {
        return e;
    }

    let mut s_t = Vec::new(); // Sum Terms
    let mut o_t = Vec::new(); // Other Terms
    for term in e.args() {
        let (sum_terms, other): (Vec<Expr>, Vec<Expr>) =
            term.mul_args().into_iter().partition(is_sum);
        if sum_terms.is_empty() {
            o_t.push(term.clone());
            continue;
        }
        let mut factors = vec![mul(other)];
        factors.extend(sum_terms.iter().map(|s| sum_eval_simplify(s, opts)));
        s_t.push(mul(factors));
    }

    let mut terms = vec![sum_combine(s_t)];
    terms.extend(o_t);
    add(terms)
}

/// `Sum._eval_simplify(**kwargs)`.
pub(super) fn sum_eval_simplify(e: &Expr, opts: &SimplifyOptions) -> Expr {
    let function = simplify_with(e.arg(0), opts);
    // split the function into adds
    let mut s_t = Vec::new(); // Sum Terms
    let mut o_t = Vec::new(); // Other Terms
    for term in expand(&function).add_args() {
        if term.has_cls(C::Sum) {
            // if there is an embedded sum here
            // it is of the form x * (Sum(whatever))
            // hence we make a Mul out of it, and simplify all interior sum terms
            let subterms = expand(&term).mul_args();
            let out_terms = subterms.iter().map(|t| {
                if is_sum(t) {
                    sum_eval_simplify(t, opts)
                } else {
                    t.clone()
                }
            });
            // turn it back into a Mul
            s_t.push(mul(out_terms.collect()));
        } else {
            o_t.push(term);
        }
    }
    // next try to combine any interior sums for further simplification
    let mut terms = vec![sum_combine(s_t)];
    terms.extend(o_t);
    factor_sum(&with_limits(C::Sum, &add(terms), limits(e)))
}

/// `sum_combine(s_t)`: simplifies a list of sums by combining limits and
/// functions; the simplified sum.
pub fn sum_combine(mut s_t: Vec<Expr>) -> Expr {
    let n = s_t.len();
    let mut used = vec![false; n];
    for method in [CombineBy::Limits, CombineBy::Functions] {
        for i in 0..n {
            if used[i] {
                continue;
            }
            for j in 0..n {
                if used[j] || i == j {
                    continue;
                }
                let temp = sum_add(&s_t[i], &s_t[j], method);
                if is_sum(&temp) || temp.is_Mul() {
                    s_t[i] = temp;
                    used[j] = true;
                }
            }
        }
    }
    unused(s_t, &used)
        .into_iter()
        .fold(s::zero(), |result, term| add(vec![result, term]))
}

fn unused(terms: Vec<Expr>, used: &[bool]) -> Vec<Expr> {
    let kept = terms.into_iter().zip(used).filter(|(_, used)| !**used);
    kept.map(|(t, _)| t).collect()
}

/// `factor_sum(self)`: the Sum with constant factors extracted.
pub fn factor_sum(e: &Expr) -> Expr {
    factor_terms(e, false, false, false, true)
}

/// The `method` argument of `sum_add` and `product_mul`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CombineBy {
    /// `0`: equal limits.
    Limits,
    /// `1`: equal functions over adjacent ranges.
    Functions,
}

/// `__refactor(val)` in `sum_add`: a constant times a Sum, as one Sum.
fn refactor(val: &Expr) -> Expr {
    if !val.is_Mul() {
        return val.clone();
    }
    let args = val.args();
    let Some(sumv) = args.iter().find(|x| is_sum(x)) else {
        // SymPy: StopIteration, from next()
        crate::error::not_ported("sum_add of a product without a Sum")
    };
    let constant = mul(args.iter().filter(|x| *x != sumv).cloned().collect());
    with_limits(C::Sum, &ops::mul(&constant, sumv.arg(0)), limits(sumv))
}

/// The AttributeError of `e.limits` for an `e` of another class than `cls`.
fn expect_limits(e: &Expr, cls: C) {
    if !e.is_cls(cls) {
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'limits'", e.class_name()),
        );
    }
}

/// The limits of `a` and `b` as one, when their functions are equal and the
/// ranges are adjacent.
fn joined_limits(a: &Expr, b: &Expr) -> Option<Expr> {
    if simplify(&ops::sub(a.arg(0), b.arg(0))) != s::zero() {
        return None;
    }
    let ([l1], [l2]) = (limits(a), limits(b)) else {
        return None;
    };
    let (i, x1, y1) = (l1.arg(0), l1.arg(1), l1.arg(2));
    let (j, x2, y2) = (l2.arg(0), l2.arg(1), l2.arg(2));
    if i != j {
        return None;
    }
    let next = |y: &Expr| ops::add(y, &s::one());
    if *x2 == next(y1) {
        Some(tuple(vec![i.clone(), x1.clone(), y2.clone()]))
    } else if *x1 == next(y2) {
        Some(tuple(vec![i.clone(), x2.clone(), y1.clone()]))
    } else {
        None
    }
}

/// `sum_add(self, other, method)`: helper function for Sum simplification.
pub fn sum_add(a: &Expr, b: &Expr, method: CombineBy) -> Expr {
    // we know this is something in terms of a constant * a sum
    // so we temporarily put the constants inside for simplification
    // then simplify the result
    let (ra, rb) = (refactor(a), refactor(b));
    if ra.cls() == rb.cls() {
        expect_limits(&ra, C::Sum);
        match method {
            CombineBy::Limits if limits(&ra) == limits(&rb) => {
                let function = ops::add(ra.arg(0), rb.arg(0));
                return factor_sum(&with_limits(C::Sum, &function, limits(&ra)));
            }
            CombineBy::Functions => {
                if let Some(l) = joined_limits(&ra, &rb) {
                    return factor_sum(&with_limits(C::Sum, ra.arg(0), &[l]));
                }
            }
            CombineBy::Limits => {}
        }
    }
    add(vec![a.clone(), b.clone()])
}

/// `product_simplify(s, **kwargs)`: the main function for Product
/// simplification.
pub fn product_simplify(e: &Expr, opts: &SimplifyOptions) -> Expr {
    let is_product = |e: &Expr| e.is_cls(C::Product);
    let mut p_t = Vec::new(); // Product Terms
    let mut o_t = Vec::new(); // Other Terms
    for term in e.mul_args() {
        if is_product(&term) {
            let function = simplify_with(term.arg(0), opts);
            p_t.push(with_limits(C::Product, &function, limits(&term)));
        } else {
            o_t.push(term);
        }
    }

    let n = p_t.len();
    let mut used = vec![false; n];
    for method in [CombineBy::Limits, CombineBy::Functions] {
        for i in 0..n {
            if used[i] {
                continue;
            }
            // (`p_term1` stays what it was when the loop over j began)
            let p_term1 = p_t[i].clone();
            for j in 0..n {
                if used[j] || i == j {
                    continue;
                }
                let tmp_prod = product_mul(&p_term1, &p_t[j], method);
                if is_product(&tmp_prod) {
                    p_t[i] = tmp_prod;
                    used[j] = true;
                }
            }
        }
    }

    unused(p_t, &used)
        .into_iter()
        .fold(mul(o_t), |result, term| mul(vec![result, term]))
}

/// `Product._eval_simplify(**kwargs)`.
pub(super) fn product_eval_simplify(e: &Expr, opts: &SimplifyOptions) -> Expr {
    let rv = product_simplify(e, opts);
    if opts.doit {
        rv.doit(&Hints::default())
    } else {
        rv
    }
}

/// `product_mul(self, other, method)`: helper function for Product
/// simplification.
pub fn product_mul(a: &Expr, b: &Expr, method: CombineBy) -> Expr {
    if a.cls() == b.cls() {
        expect_limits(a, C::Product);
        match method {
            CombineBy::Limits if limits(a) == limits(b) => {
                let function = ops::mul(a.arg(0), b.arg(0));
                return with_limits(C::Product, &function, limits(a));
            }
            CombineBy::Functions => {
                if let Some(l) = joined_limits(a, b) {
                    return with_limits(C::Product, a.arg(0), &[l]);
                }
            }
            CombineBy::Limits => {}
        }
    }
    mul(vec![a.clone(), b.clone()])
}
