//! `sympy.functions.special.bsplines`.

use super::*;
use crate::error::not_ported;
use crate::functions::piecewise::{piecewise, piecewise_fold, piecewise_with};
use crate::numbers::number_int;
use crate::ops;
use crate::symbol::dummy;
use rsympy_num::InOrder;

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
                } else if ops::lt(&lower_2, &lower).truthy() && ops::le(&upper_2, &lower).truthy() {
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
        let (b, b2) = part(knot(n + d + 1) - knot(n + 1), knot(n + d + 1) - &x, n + 1);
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

/// The solution of `a*c = y` for a square matrix of Rationals, by
/// Gauss-Jordan elimination: `linsolve` finds the same numbers.
fn solve(mut a: Vec<Vec<Expr>>, mut y: Vec<Expr>) -> Vec<Expr> {
    if a.iter().flatten().chain(&y).any(|v| !v.is_Rational()) {
        not_ported("interpolating_spline of other than Rationals (needs linsolve)");
    }
    let n = y.len();
    for col in 0..n {
        let Some(row) = (col..n).find(|&r| !a[r][col].is_cls(C::Zero)) else {
            not_ported("interpolating_spline: a singular system (needs linsolve)");
        };
        a.swap(col, row);
        y.swap(col, row);
        let lead = a[col][col].clone();
        let pivot: Vec<Expr> = a[col].iter().map(|v| v / &lead).collect();
        a[col].clone_from(&pivot);
        y[col] = &y[col] / &lead;
        let value = y[col].clone();
        for r in (0..n).filter(|&r| r != col) {
            let f = a[r][col].clone();
            for c in col..n {
                a[r][c] = &a[r][c] - &f * &pivot[c];
            }
            y[r] = &y[r] - f * &value;
        }
    }
    y
}

/// `interpolating_spline(d, x, X, Y)`.
pub fn interpolating_spline(d: &Expr, x: &Expr, xs: &[Expr], ys: &[Expr]) -> Expr {
    let error = |m: &str| raise(ErrorKind::ValueError, m);
    // Input sanitization
    if !(d.is_Integer() && d.is_positive() == Some(true)) {
        error(&format!(
            "Spline degree must be a positive integer, not {d}."
        ));
    }
    if xs.len() != ys.len() {
        error("Number of X and Y coordinates must be the same.");
    }
    let d = number_int(d)
        .and_then(|d| usize::try_from(d.as_i64()?).ok())
        .unwrap_or(usize::MAX);
    if xs.len() <= d {
        error("Degree must be less than the number of control points.");
    }
    if !xs.windows(2).all(|w| ops::lt(&w[0], &w[1]).truthy()) {
        error("The x-coordinates must be strictly increasing.");
    }

    // Evaluating knots value
    // (Python's X[j:-j], which is empty where the ends cross)
    let n = xs.len();
    let slice = |from: usize, to: usize| if from < to { &xs[from..to] } else { &[] };
    let interior: Vec<Expr> = if d % 2 == 1 {
        let j = d.div_ceil(2);
        slice(j, n.saturating_sub(j)).to_vec()
    } else {
        let j = d / 2;
        let (a, b) = (slice(j, n - j - 1), slice(j + 1, n - j));
        a.iter().zip(b).map(|(a, b)| (a + b) / 2).collect()
    };
    let ends = |e: &Expr| vec![e.clone(); d + 1];
    let knots = [ends(&xs[0]), interior, ends(&xs[n - 1])].concat();

    let basis = bspline_basis_set(d as i64, &knots, x);
    let a = xs
        .iter()
        .map(|v| basis.iter().map(|b| b.subs(x, v)).collect())
        .collect();
    let coeff = solve(a, ys.to_vec());
    let mut intervals: Vec<Expr> = Vec::new();
    for pair in basis.iter().flat_map(|b| b.args()) {
        let c = pair.arg(1);
        if *c != s::true_() && !intervals.contains(c) {
            intervals.push(c.clone());
        }
    }
    // Sorting the intervals
    // ival contains the end-points of each interval
    intervals.in_order_by(|c, d| {
        let ((a, b), (a2, b2)) = (ivl(c, x), ivl(d, x));
        let less = |p: &Expr, q: &Expr| ops::lt(p, q).truthy();
        if less(&a, &a2) || a == a2 && less(&b, &b2) {
            std::cmp::Ordering::Less
        } else if a == a2 && b == b2 {
            std::cmp::Ordering::Equal
        } else {
            std::cmp::Ordering::Greater
        }
    });
    let spline = intervals.into_iter().map(|i| {
        let piece = coeff.iter().zip(&basis).fold(s::zero(), |acc, (c, b)| {
            let e = b.args().iter().rev().find(|p| *p.arg(1) == i);
            acc + c * e.map_or_else(s::zero, |p| p.arg(0).clone())
        });
        (piece, i)
    });
    piecewise(spline.collect())
}
