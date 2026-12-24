//! `sympy.functions.special.singularity_functions`.

mod series;

use super::*;
use crate::assume::fuzzy_not;
use crate::error::not_ported;
use crate::functions::piecewise::piecewise;
use crate::functions::{Head, im};
use crate::ops;
use crate::relational::equality;

/// `Heaviside(x, H0)`.
fn heaviside(x: &Expr, h0: Option<&Expr>) -> Expr {
    let args = std::iter::once(x).chain(h0).cloned().collect();
    call(C::Heaviside, args)
}

constructors! {
    /// `SingularityFunction(x, a, n)`.
    singularity_function(x, a, n) => SingularityFunction;
}

/// The heads of this module's classes.
pub(super) fn head(cls: C) -> Option<&'static dyn Head> {
    Some(match cls {
        C::SingularityFunction => &SingularityFunctionHead,
        _ => return None,
    })
}

// ---------------------------------------------------------------------------
// SingularityFunction

/// The head of `SingularityFunction`.
pub struct SingularityFunctionHead;

impl Head for SingularityFunctionHead {
    fn class_id(&self) -> C {
        C::SingularityFunction
    }

    crate::series::hooks::series_hooks! {
        nseries_to = series::nseries;
        leading_term = series::leading_term;
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex == 1 {
            let (x, a, n) = (e.arg(0), e.arg(1), e.arg(2));
            if (-3..=0).any(|k| py_eq(n, &int(k))) {
                return call(e.cls(), vec![x.clone(), a.clone(), n - 1]);
            } else if yes(n.is_positive()) {
                return n * call(e.cls(), vec![x.clone(), a.clone(), n - 1]);
            }
        } else {
            argument_index_error(e, argindex)
        }
        raise(
            ErrorKind::TypeError,
            "unsupported operand type(s) for *: 'NoneType' and 'One'",
        )
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let (x, a, n) = (&args[0], &args[1], &args[2]);
        let shift = x - a;
        if yes(fuzzy_not(im(&shift).is_zero())) {
            raise(
                ErrorKind::ValueError,
                "Singularity Functions are defined only for Real Numbers.",
            );
        }
        if yes(fuzzy_not(im(n).is_zero())) {
            raise(
                ErrorKind::ValueError,
                "Singularity Functions are not defined for imaginary exponents.",
            );
        }
        if shift.is_cls(C::NaN) || n.is_cls(C::NaN) {
            return Some(s::nan());
        }
        if yes((n + 4).is_negative()) {
            raise(
                ErrorKind::ValueError,
                "Singularity Functions are not defined for exponents less than -4.",
            );
        }
        if yes(shift.is_extended_negative()) {
            return Some(s::zero());
        }
        if yes(n.is_nonnegative()) {
            if yes(shift.is_zero()) {
                return Some(pow(&s::zero(), n));
            }
            if yes(shift.is_extended_nonnegative()) {
                return Some(pow(&shift, n));
            }
        }
        if (-4..=-1).any(|k| py_eq(n, &int(k))) {
            if yes(shift.is_negative()) || yes(shift.is_extended_positive()) {
                return Some(s::zero());
            }
            if yes(shift.is_zero()) {
                return Some(s::infinity());
            }
        }
        None
    }
}

/// `SingularityFunction._eval_rewrite_as_Piecewise`.
fn singularity_function_rewrite_piecewise(e: &Expr, _args: &[Expr], _h: &Hints) -> Option<Expr> {
    let (x, a, n) = (e.arg(0), e.arg(1), e.arg(2));
    if (-4..=-1).any(|k| py_eq(n, &int(k))) {
        return Some(piecewise(vec![
            (s::infinity(), equality(&(x - a), &s::zero())),
            (s::zero(), s::true_()),
        ]));
    } else if yes(n.is_nonnegative()) {
        return Some(piecewise(vec![
            (pow(&(x - a), n), ops::ge(&(x - a), &s::zero())),
            (s::zero(), s::true_()),
        ]));
    }
    None
}

/// `SingularityFunction._eval_rewrite_as_Heaviside`.
fn singularity_function_rewrite_heaviside(e: &Expr, _args: &[Expr], _h: &Hints) -> Option<Expr> {
    let (x, a, n) = (e.arg(0), e.arg(1), e.arg(2));
    for order in 1..=4 {
        if py_eq(n, &int(-order)) {
            // x.free_symbols.pop()
            let symbols = x.free_symbols();
            let [v] = &symbols[..] else {
                if symbols.is_empty() {
                    raise(ErrorKind::KeyError, "pop from an empty set");
                }
                not_ported("SingularityFunction._eval_rewrite_as_Heaviside: the order of a set");
            };
            let h = heaviside(&(x - a), None);
            return Some(crate::derivative::diff(&h, &[v.clone(), int(order)]));
        }
    }
    if yes(n.is_nonnegative()) {
        return Some(pow(&(x - a), n) * heaviside(&(x - a), Some(&s::one())));
    }
    None
}

/// The rewrites of this module: (defining class, target, function).
pub(crate) static REWRITES: &[(&str, &str, RewriteFn)] = &[
    (
        "SingularityFunction",
        "Piecewise",
        singularity_function_rewrite_piecewise,
    ),
    (
        "SingularityFunction",
        "Heaviside",
        singularity_function_rewrite_heaviside,
    ),
    (
        "SingularityFunction",
        "DiracDelta",
        singularity_function_rewrite_heaviside,
    ),
    (
        "SingularityFunction",
        "HeavisideDiracDelta",
        singularity_function_rewrite_heaviside,
    ),
];

/// The expand hints of this module.
pub(crate) static EXPANDS: &[(&str, &str, ExpandFn)] = &[];
