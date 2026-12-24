//! `sympy.stats.error_prop`.

use crate::add::add;
use crate::expr::Expr;
use crate::functions::Hints;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::{py_eq, s};
use crate::ops;

use super::symbolic_probability::{covariance, expand, variance};
use super::{deps, rv};

/// `_arg0_or_var(var)`.
fn arg0_or_var(var: &Expr) -> &Expr {
    var.args().first().unwrap_or(var)
}

/// `2*Covariance(_arg0_or_var(x), _arg0_or_var(y)).expand()`.
fn twice_covariance(x: &Expr, y: &Expr) -> Expr {
    let c = covariance(arg0_or_var(x), arg0_or_var(y), None, None);
    ops::mul(&Expr::integer(2), &expand(&c).unwrap_or(c))
}

/// `variance_prop(expr, consts, include_covar)`.
pub fn variance_prop(expr: &Expr, consts: &[Expr], include_covar: bool) -> Expr {
    let args = expr.args();
    if args.is_empty() {
        let var = |e: &Expr| variance(e, None).doit(&Hints::default());
        return if consts.iter().any(|c| py_eq(c, expr)) {
            s::zero()
        } else if rv::is_random(expr) {
            var(expr)
        } else if expr.is_a(Tag::Symbol) {
            var(&rv::random_symbol(expr, &rv::empty_pspace()))
        } else {
            s::zero()
        };
    }
    let var_args: Vec<Expr> = args
        .iter()
        .map(|a| variance_prop(a, consts, include_covar))
        .collect();
    let pairs = || (0..args.len()).flat_map(|i| (i + 1..args.len()).map(move |j| (i, j)));
    let two = Expr::integer(2);
    match expr.cls() {
        C::Add => {
            let var_expr = add(var_args.clone());
            if !include_covar {
                return var_expr;
            }
            let terms = pairs().map(|(i, j)| twice_covariance(&var_args[i], &var_args[j]));
            ops::add(&var_expr, &add(terms.collect()))
        }
        C::Mul => {
            let terms = args.iter().zip(&var_args);
            let terms = terms.map(|(a, v)| ops::div(v, &ops::pow(a, &two)));
            let sum = add(terms.collect());
            let var_expr = deps::simplify(&ops::mul(&ops::pow(expr, &two), &sum));
            if !include_covar {
                return var_expr;
            }
            let terms = pairs().map(|(i, j)| {
                let c = twice_covariance(&var_args[i], &var_args[j]);
                ops::div(&c, &ops::mul(&args[i], &args[j]))
            });
            ops::add(&var_expr, &add(terms.collect()))
        }
        C::Pow => {
            let slope = ops::div(&ops::mul(expr, &args[1]), &args[0]);
            deps::simplify(&ops::mul(&var_args[0], &ops::pow(&slope, &two)))
        }
        C::Exp => deps::simplify(&ops::mul(&var_args[0], &ops::pow(expr, &two))),
        // unknown how to proceed, return variance of whole expr.
        _ => variance(expr, None),
    }
}
