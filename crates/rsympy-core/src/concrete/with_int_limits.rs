//! `sympy.concrete.expr_with_intlimits.ExprWithIntLimits`.

use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::numbers::{py_eq, s};

use super::hooks::{as_poly, ascending};
use super::{limit3, limits, with_limits};

/// One of the two arguments of `reorder`, or one of `reverse_order`: the
/// position of a limit (a Python int), or its variable.
#[derive(Clone, Debug)]
pub enum LimitRef {
    Position(i64),
    Var(Expr),
}

/// `e.change_index(var, trafo, newvar)`.
pub fn change_index(e: &Expr, var: &Expr, trafo: &Expr, newvar: Option<&Expr>) -> Expr {
    let newvar = newvar.unwrap_or(var);
    let mut new_limits = Vec::new();
    let mut last: Option<(Expr, Expr)> = None;
    for limit in limits(e) {
        if limit.arg(0) != var {
            new_limits.push(limit.clone());
            continue;
        }
        let Some(p) = as_poly(trafo, var) else {
            raise(
                ErrorKind::AttributeError,
                "'NoneType' object has no attribute 'degree'",
            )
        };
        let [beta, alpha] = &ascending(&p)[..] else {
            raise(ErrorKind::ValueError, "Index transformation is not linear")
        };
        let (a, b) = (limit.arg(1), limit.arg(2));
        let (a, b) = (alpha * a + beta, alpha * b + beta);
        new_limits.push(if alpha.is_number() {
            if py_eq(alpha, &s::one()) {
                limit3(newvar, &a, &b)
            } else if py_eq(alpha, &s::negative_one()) {
                limit3(newvar, &b, &a)
            } else {
                raise(
                    ErrorKind::ValueError,
                    "Linear transformation results in non-linear summation stepsize",
                )
            }
        } else {
            // Note that the case of alpha being symbolic can give issues if alpha < 0.
            limit3(newvar, &b, &a)
        });
        last = Some((alpha.clone(), beta.clone()));
    }
    let Some((alpha, beta)) = last else {
        raise(
            ErrorKind::UnboundLocalError,
            "cannot access local variable 'beta'",
        )
    };
    let function = e.arg(0).subs(var, &((var - beta) / alpha));
    let function = function.subs(var, newvar);
    with_limits(e.cls(), &function, &new_limits)
}

/// `e.index(x)`: the position of the dummy variable `x` in the limits.
pub fn index(e: &Expr, x: &Expr) -> usize {
    let mut found = limits(e)
        .iter()
        .enumerate()
        .filter(|(_, l)| l.arg(0) == x)
        .map(|(i, _)| i);
    match (found.next(), found.next()) {
        (Some(i), None) => i,
        _ => raise(
            ErrorKind::ValueError,
            "Number of instances of variable not equal to one",
        ),
    }
}

/// The position `r` stands for.
pub(crate) fn position(e: &Expr, r: &LimitRef) -> i64 {
    match r {
        LimitRef::Position(i) => *i,
        LimitRef::Var(x) => index(e, x) as i64,
    }
}

/// `e.reorder(*arg)`.
pub fn reorder(e: &Expr, arg: &[(LimitRef, LimitRef)]) -> Expr {
    let mut new_expr = e.clone();
    for (r0, r1) in arg {
        new_expr = reorder_limit(&new_expr, position(e, r0), position(e, r1));
    }
    new_expr
}

/// `e.reorder_limit(x, y)`: interchange two limit tuples.
pub fn reorder_limit(e: &Expr, x: i64, y: i64) -> Expr {
    let lims = limits(e);
    // (Python's indexing; the loop below compares the numbers as given)
    let at = |i: i64| {
        let n = lims.len() as i64;
        match usize::try_from(if i < 0 { i + n } else { i }) {
            Ok(i) if i < lims.len() => &lims[i],
            _ => raise(ErrorKind::IndexError, "tuple index out of range"),
        }
    };
    let (limit_x, limit_y) = (at(x), at(y));
    let free = |l: &Expr| {
        l.args()[1..].iter().all(|b| {
            !b.free_symbols()
                .iter()
                .any(|v| lims.iter().any(|l| l.arg(0) == v))
        })
    };
    if !free(limit_x) || !free(limit_y) {
        // ReorderError, a NotImplementedError
        raise(
            ErrorKind::ReorderError,
            format!("{e} could not be reordered: could not interchange the two limits specified."),
        );
    }
    let new: Vec<Expr> = lims
        .iter()
        .enumerate()
        .map(|(i, l)| {
            if i as i64 == x {
                limit_y.clone()
            } else if i as i64 == y {
                limit_x.clone()
            } else {
                l.clone()
            }
        })
        .collect();
    with_limits(e.cls(), e.arg(0), &new)
}

/// The limits of `e.reverse_order(*indices)` and the sign it gives the
/// function.
pub(crate) fn reversed_limits(e: &Expr, indices: &[LimitRef]) -> (i64, Vec<Expr>) {
    let l_indices: Vec<i64> = indices.iter().map(|r| position(e, r)).collect();
    let mut sign = 1;
    let new = limits(e)
        .iter()
        .enumerate()
        .map(|(i, limit)| {
            if !l_indices.contains(&(i as i64)) {
                return limit.clone();
            }
            sign = -sign;
            limit3(limit.arg(0), &(limit.arg(2) + 1), &(limit.arg(1) - 1))
        })
        .collect();
    (sign, new)
}
