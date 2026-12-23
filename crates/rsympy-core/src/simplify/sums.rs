//! The functions of `sympy.simplify.simplify` for sums and products:
//! `sum_simplify`, `sum_combine`, `sum_add`, `factor_sum`,
//! `product_simplify`, `product_mul`.

use crate::concrete::hooks::{simplifies_to_zero, simplify_with};
use crate::concrete::summations::eval_simplify;
use crate::concrete::{self, limit3, limits, with_limits};
use crate::derivative::is_deep;
use crate::expr::Expr;
use crate::exprtools::factor_terms;
use crate::functions::Hints;
use crate::generated::{ClassId as C, Tag};
use crate::mul::mul;
use crate::numbers::{py_eq, s};
use crate::ops;
use crate::py::PyDict;

/// `sum_simplify(s, **kwargs)`.
pub fn sum_simplify(e: &Expr, hints: &Hints) -> Expr {
    let mut e = e.clone();
    if !e.is_Add() {
        let mut reps = PyDict::new();
        for a in crate::basic::atoms(&e, &[crate::basic::Pattern::Class(C::Add)]) {
            if a.has_cls(C::Sum) {
                let new = sum_simplify(&a, hints);
                reps.insert(a, new);
            }
        }
        e = e.xreplace(&reps);
    }
    let e = e.expand(true, &Hints::default());
    if !e.is_Add() {
        return e;
    }
    let (mut s_t, mut o_t) = (Vec::new(), Vec::new());
    for term in e.args() {
        let (sums, other): (Vec<Expr>, Vec<Expr>) =
            term.mul_args().into_iter().partition(|i| i.is_cls(C::Sum));
        if sums.is_empty() {
            o_t.push(term.clone());
            continue;
        }
        let mut args = vec![mul(other)];
        args.extend(sums.iter().map(|x| eval_simplify(x, hints)));
        s_t.push(mul(args));
    }
    let mut terms = vec![sum_combine(&s_t)];
    terms.extend(o_t);
    crate::add::add(terms)
}

/// `sum_combine(s_t)`: the sum of `s_t`, whose items are sums with factors,
/// with limits or functions combined.
pub fn sum_combine(s_t: &[Expr]) -> Expr {
    let mut s_t = s_t.to_vec();
    let mut used = vec![false; s_t.len()];
    for method in 0..2 {
        for i in 0..s_t.len() {
            if used[i] {
                continue;
            }
            for j in 0..s_t.len() {
                if used[j] || i == j {
                    continue;
                }
                let temp = sum_add(&s_t[i], &s_t[j], method);
                if temp.is_cls(C::Sum) || temp.is_Mul() {
                    s_t[i] = temp;
                    used[j] = true;
                }
            }
        }
    }
    let left = s_t.into_iter().zip(used).filter(|(_, used)| !used);
    left.fold(s::zero(), |t, (e, _)| ops::add(&t, &e))
}

/// `factor_sum(self, limits)`: constant factors taken out of a sum.
pub fn factor_sum(e: &Expr, limits: &[Expr]) -> Expr {
    let e = if limits.is_empty() {
        e.clone()
    } else {
        with_limits(C::Sum, e, limits)
    };
    factor_terms(&e, false, false, false, true)
}

/// The limits of two sums or products of the same terms that follow each
/// other, as one.
fn joined(a: &Expr, b: &Expr) -> Option<Expr> {
    let ([a], [b]) = (limits(a), limits(b)) else {
        return None;
    };
    if a.arg(0) != b.arg(0) {
        return None;
    }
    let follows = |x: &Expr, y: &Expr| py_eq(x, &(y + 1));
    if follows(b.arg(1), a.arg(2)) {
        Some(limit3(a.arg(0), a.arg(1), b.arg(2)))
    } else if follows(a.arg(1), b.arg(2)) {
        Some(limit3(a.arg(0), b.arg(1), a.arg(2)))
    } else {
        None
    }
}

/// `sum_add(self, other, method)`.
pub fn sum_add(a: &Expr, b: &Expr, method: u8) -> Expr {
    // put the constants inside for simplification
    let refactor = |val: &Expr| {
        if !val.is_Mul() {
            return val.clone();
        }
        let args = val.args();
        let Some(sum) = args.iter().find(|x| x.is_cls(C::Sum)) else {
            crate::error::not_ported("sum_add of what is no sum")
        };
        let constant = mul(args.iter().filter(|x| *x != sum).cloned().collect());
        with_limits(C::Sum, &(constant * sum.arg(0)), limits(sum))
    };
    let (ra, rb) = (refactor(a), refactor(b));
    if ra.cls() == rb.cls() && ra.is_a(Tag::ExprWithLimits) {
        if method == 0 {
            if limits(&ra) == limits(&rb) {
                let f = ra.arg(0) + rb.arg(0);
                return factor_sum(&with_limits(C::Sum, &f, limits(&ra)), &[]);
            }
        } else if simplifies_to_zero(&(ra.arg(0) - rb.arg(0)))
            && let Some(limit) = joined(&ra, &rb)
        {
            return factor_sum(&with_limits(C::Sum, ra.arg(0), &[limit]), &[]);
        }
    }
    a + b
}

/// `product_simplify(s, **kwargs)`.
pub fn product_simplify(e: &Expr, hints: &Hints) -> Expr {
    let (mut p_t, mut o_t) = (Vec::new(), Vec::new());
    for term in e.mul_args() {
        if !term.is_cls(C::Product) {
            o_t.push(term);
        } else if is_deep(hints) {
            let f = simplify_with(term.arg(0), hints);
            p_t.push(with_limits(C::Product, &f, limits(&term)));
        } else {
            p_t.push(term);
        }
    }
    let mut used = vec![false; p_t.len()];
    for method in 0..2 {
        for i in 0..p_t.len() {
            if used[i] {
                continue;
            }
            // (p_term1 stays the first one's own, also when it was combined)
            let first = p_t[i].clone();
            for j in 0..p_t.len() {
                if used[j] || i == j {
                    continue;
                }
                let new = product_mul(&first, &p_t[j], method);
                if new.is_cls(C::Product) {
                    p_t[i] = new;
                    used[j] = true;
                }
            }
        }
    }
    let left = p_t.into_iter().zip(used).filter(|(_, used)| !used);
    left.fold(mul(o_t), |t, (e, _)| mul(vec![t, e]))
}

/// `product_mul(self, other, method)`.
pub fn product_mul(a: &Expr, b: &Expr, method: u8) -> Expr {
    if a.cls() == b.cls() {
        if method == 0 {
            if limits(a) == limits(b) {
                return concrete::with_limits(C::Product, &(a.arg(0) * b.arg(0)), limits(a));
            }
        } else if simplifies_to_zero(&(a.arg(0) - b.arg(0)))
            && let Some(limit) = joined(a, b)
        {
            return concrete::with_limits(C::Product, a.arg(0), &[limit]);
        }
    }
    mul(vec![a.clone(), b.clone()])
}
