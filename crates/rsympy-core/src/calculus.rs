//! `sympy.calculus.euler` and the parts of `sympy.calculus.finite_diff`
//! around [`crate::derivative::as_finite_difference`].

pub mod singularities;
pub mod util;

use crate::derivative::{
    EVALUATED, Points, UNEVALUATED, as_finite_difference, diff_with, finite_diff_weights, variables,
};
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::matching::replace_where;
use crate::numbers::s;
use crate::ops;
use crate::parsing::utilities::combinations;

fn diff(e: &Expr, vars: &[Expr]) -> Expr {
    diff_with(e, vars, EVALUATED)
}

/// `euler_equations(L, funcs, vars)`.
pub fn euler_equations(l: &Expr, funcs: Vec<Expr>, vars: Vec<Expr>) -> Vec<Expr> {
    let funcs = if funcs.is_empty() {
        l.atoms_where(|e| e.is_a(Tag::Function))
    } else {
        if let Some(f) = funcs.iter().find(|f| !f.is_a(Tag::Function)) {
            raise(ErrorKind::TypeError, format!("Function expected, got: {f}"));
        }
        funcs
    };
    let vars = if !vars.is_empty() {
        vars
    } else if let Some(f) = funcs.first() {
        f.args().to_vec()
    } else {
        raise(ErrorKind::IndexError, "tuple index out of range")
    };
    if !vars.iter().all(|v| v.is_a(Tag::Symbol)) {
        raise(ErrorKind::TypeError, "Variables are not symbols");
    }
    for f in &funcs {
        if vars != f.args() {
            raise(
                ErrorKind::ValueError,
                format!("Variables do not match args: {f}"),
            );
        }
    }
    let order = l
        .atoms_where(Expr::is_Derivative)
        .iter()
        .filter(|d| funcs.contains(d.arg(0)))
        .map(|d| variables(d).len())
        .max()
        .unwrap_or(0);
    let mut eqns = Vec::new();
    for f in &funcs {
        let mut eq = diff(l, std::slice::from_ref(f));
        for i in 1..=order {
            let sign = Expr::integer(if i % 2 == 0 { 1 } else { -1 });
            for p in combinations(&vars, i, true) {
                // (one call for all, which is what simplifies the result)
                let mut by = vec![diff(f, &p)];
                by.extend(p);
                let term = diff(l, &by);
                eq = ops::add(&eq, &ops::mul(&sign, &term));
            }
        }
        let new_eq = crate::relational::equality(&eq, &s::zero());
        if new_eq.is_cls(C::Equality) {
            eqns.push(new_eq);
        }
    }
    eqns
}

/// `apply_finite_diff(order, x_list, y_list, x0)`.
pub fn apply_finite_diff(order: usize, xs: &[Expr], ys: &[Expr], x0: &Expr) -> Expr {
    if xs.len() != ys.len() {
        raise(
            ErrorKind::ValueError,
            "x_list and y_list not equal in length.",
        );
    }
    let delta = finite_diff_weights(order, xs, x0);
    let weights = &delta[order][xs.len() - 1];
    ys.iter()
        .zip(weights)
        .fold(s::zero(), |acc, (y, w)| ops::add(&acc, &ops::mul(w, y)))
}

/// `differentiate_finite(expr, *symbols, points=points, x0=x0, wrt=wrt,
/// evaluate=evaluate)`.
pub fn differentiate_finite(
    expr: &Expr,
    symbols: &[Expr],
    points: &Points,
    x0: Option<&Expr>,
    wrt: Option<&Expr>,
    evaluate: bool,
) -> Expr {
    let finite = |e: &Expr, x0: Option<&Expr>, wrt: Option<&Expr>| {
        if !e.is_Derivative() {
            raise(
                ErrorKind::AttributeError,
                format!(
                    "'{}' object has no attribute 'as_finite_difference'",
                    e.class_name()
                ),
            );
        }
        as_finite_difference(e, points, x0, wrt)
    };
    if evaluate && !expr.preorder().iter().any(|e| e.is_Derivative()) {
        let d = diff_with(expr, symbols, EVALUATED);
        return replace_where(&d, &|e| e.is_Derivative(), &|e| finite(e, x0, wrt));
    }
    let d = finite(&diff_with(expr, symbols, UNEVALUATED), x0, wrt);
    replace_where(&d, &|e| e.is_cls(C::Subs), &|e| {
        finite(e.arg(0), Some(e.arg(2).arg(0)), Some(e.arg(1).arg(0)))
    })
}
