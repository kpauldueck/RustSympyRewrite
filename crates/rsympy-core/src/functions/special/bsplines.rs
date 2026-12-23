//! `sympy.functions.special.bsplines`: `bspline_basis` and
//! `bspline_basis_set`. (`interpolating_spline` waits for `linsolve`.)

use super::*;
use crate::functions::piecewise::{piecewise, piecewise_fold, piecewise_with};
use crate::symbol::dummy;

/// `_ivl(cond, x)`: the bounds `(a, b)` of `(a <= x) & (x <= b)`.
fn ivl(cond: &Expr, x: &Expr) -> (Expr, Expr) {
    if !(cond.is_cls(C::And) && cond.args().len() == 2) {
        raise(
            ErrorKind::TypeError,
            format!("unexpected cond type: {cond}"),
        );
    }
    let (mut a, mut b) = (cond.arg(0), cond.arg(1));
    if crate::relational::lts(a) == *x {
        std::mem::swap(&mut a, &mut b);
    }
    (crate::relational::lts(a), crate::relational::gts(b))
}

/// `_add_splines(c, b1, d, b2, x)`: `c*b1 + d*b2`.
fn add_splines(c: &Expr, b1: &Expr, d: &Expr, b2: &Expr, x: &Expr) -> Expr {
    let zero = |e: &Expr| e.is_cls(C::Zero);
    let fold = |e: Expr| piecewise_fold(&e, Some(true));
    let rv = if zero(b1) || zero(c) {
        fold(d * b2)
    } else if zero(b2) || zero(d) {
        fold(c * b1)
    } else {
        let mut new_args = Vec::new();
        // Just combining the Piecewise without any fancy optimization
        let (p1, p2) = (fold(c * b1), fold(d * b2));

        // Search all Piecewise arguments except (0, True)
        let init = |p: &Expr| p.args()[..p.args().len() - 1].to_vec();
        let mut p2args = init(&p2);

        // This merging algorithm assumes the conditions in p1 and p2 are
        // sorted
        for arg in init(&p1) {
            let (mut expr, cond) = (arg.arg(0).clone(), arg.arg(1).clone());
            let lower = ivl(&cond, x).0;

            // Check p2 for matching conditions that can be merged
            for (i, arg2) in p2args.iter().enumerate() {
                let cond2 = arg2.arg(1);
                let (lower_2, upper_2) = ivl(cond2, x);
                if *cond2 == cond {
                    // Conditions match, join expressions
                    expr = expr + arg2.arg(0);
                    // Remove matching element
                    p2args.remove(i);
                    // No need to check the rest
                    break;
                } else if crate::ops::lt(&lower_2, &lower).truthy()
                    && crate::ops::le(&upper_2, &lower).truthy()
                {
                    // Check if arg2 condition smaller than arg1,
                    // add to new_args by itself (no match expected in p1)
                    new_args.push(arg2.clone());
                    p2args.remove(i);
                    break;
                }
            }

            // Checked all, add expr and cond
            new_args.push(tuple(vec![expr, cond]));
        }

        // Add remaining items from p2args
        new_args.extend(p2args);

        // Add final (0, True)
        new_args.push(tuple(vec![s::zero(), s::true_()]));
        piecewise_with(new_args, Some(false))
    };
    rv.expand(true, &Hints::default())
}

/// `bspline_basis(d, knots, n, x)`.
pub fn bspline_basis(d: i64, knots: &[Expr], n: i64, xvar: &Expr) -> Expr {
    // make sure x has no assumptions so conditions don't evaluate
    let x = dummy(None, &[]);
    let n_intervals = knots.len() as i64 - 1;
    if n + d + 1 > n_intervals {
        raise(
            ErrorKind::ValueError,
            "n + d + 1 must not exceed len(knots) - 1",
        );
    }
    let knot = |k: i64| {
        // (Python's negative indices)
        let k = if k < 0 { k + knots.len() as i64 } else { k };
        usize::try_from(k)
            .ok()
            .and_then(|k| knots.get(k))
            .unwrap_or_else(|| raise(ErrorKind::IndexError, "tuple index out of range"))
    };
    let result = if d == 0 {
        let interval = crate::sets::interval_with(knot(n), knot(n + 1), false, false);
        piecewise(vec![
            (s::one(), crate::sets::contains(&interval, &x)),
            (s::zero(), s::true_()),
        ])
    } else if d > 0 {
        let part = |denom: Expr, num: Expr, k: i64| {
            if denom.is_cls(C::Zero) {
                (s::zero(), s::zero())
            } else {
                (num / denom, bspline_basis(d - 1, knots, k, &x))
            }
        };
        let (b, b2) = part(
            knot(n + d + 1) - knot(n + 1),
            knot(n + d + 1) - &x,
            n + 1,
        );
        let (a, b1) = part(knot(n + d) - knot(n), &x - knot(n), n);
        add_splines(&a, &b1, &b, &b2, &x)
    } else {
        raise(
            ErrorKind::ValueError,
            format!("degree must be non-negative: {n}"),
        )
    };
    // return result with user-given x
    let rule = [(x, xvar.clone())].into_iter().collect();
    result.xreplace(&rule)
}

/// `bspline_basis_set(d, knots, x)`.
pub fn bspline_basis_set(d: i64, knots: &[Expr], x: &Expr) -> Vec<Expr> {
    (0..knots.len() as i64 - d - 1)
        .map(|i| bspline_basis(d, knots, i, x))
        .collect()
}
