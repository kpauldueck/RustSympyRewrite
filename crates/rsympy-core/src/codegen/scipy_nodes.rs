//! `sympy.codegen.scipy_nodes`: `cosm1` and `powm1`.

use crate::add::add_with;
use crate::expr::Expr;
use crate::functions::exponential::argument_index_error;
use crate::functions::{Head, Hints, call, call_with, log, sin};
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::power::{pow, pow_with};

/// `_cosm1(x, evaluate=evaluate)`.
fn cosm1(x: &Expr, evaluate: bool) -> Expr {
    let cos = call_with(C::Cos, vec![x.clone()], Some(evaluate));
    add_with(vec![cos, s::negative_one()], evaluate)
}

/// `_powm1(x, y, evaluate=evaluate)`.
fn powm1(x: &Expr, y: &Expr, evaluate: bool) -> Expr {
    add_with(vec![pow_with(x, y, evaluate), s::negative_one()], evaluate)
}

/// `cosm1._eval_rewrite_as_cos(x, **kwargs)`.
pub(crate) fn cosm1_rewrite_cos(_e: &Expr, args: &[Expr], _hints: &Hints) -> Option<Expr> {
    Some(cosm1(&args[0], true))
}

/// `powm1._eval_rewrite_as_Pow(x, y, **kwargs)`.
pub(crate) fn powm1_rewrite_pow(_e: &Expr, args: &[Expr], _hints: &Hints) -> Option<Expr> {
    Some(powm1(&args[0], &args[1], true))
}

/// The head of `cosm1`.
pub struct Cosm1Head;

/// The head of `powm1`.
pub struct Powm1Head;

/// The head of a class of this module.
pub(super) fn head(cls: C) -> Option<&'static dyn Head> {
    match cls {
        C::Cosm1 => Some(&Cosm1Head),
        C::Powm1 => Some(&Powm1Head),
        _ => None,
    }
}

impl Head for Cosm1Head {
    fn class_id(&self) -> C {
        C::Cosm1
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        match argindex {
            1 => ops::neg(&sin(e.arg(0))),
            _ => argument_index_error(e, argindex),
        }
    }

    fn eval_evalf(&self, e: &Expr, prec: i64) -> Option<Expr> {
        // (the binary precision, taken as a number of digits)
        Some(crate::evalf::evalf(&e.rewrite("cos"), prec))
    }

    fn eval_simplify(&self, e: &Expr, _: &crate::simplify::SimplifyOptions) -> Expr {
        let x = e.arg(0);
        let candidate = cosm1(&super::simplify(x), true);
        if candidate != cosm1(x, false) {
            candidate
        } else {
            call(C::Cosm1, vec![x.clone()])
        }
    }
}

impl Head for Powm1Head {
    fn class_id(&self) -> C {
        C::Powm1
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        let (x, y) = (e.arg(0), e.arg(1));
        match argindex {
            1 => ops::div(&ops::mul(&pow(x, y), y), x),
            2 => ops::mul(&log(x), &pow(x, y)),
            _ => argument_index_error(e, argindex),
        }
    }

    fn eval_evalf(&self, e: &Expr, prec: i64) -> Option<Expr> {
        // (the binary precision, taken as a number of digits)
        Some(crate::evalf::evalf(&e.rewrite("Pow"), prec))
    }

    fn eval_simplify(&self, e: &Expr, _: &crate::simplify::SimplifyOptions) -> Expr {
        let (x, y) = (e.arg(0), e.arg(1));
        let candidate = powm1(&super::simplify(x), &super::simplify(y), true);
        if candidate != powm1(x, y, false) {
            candidate
        } else {
            call(C::Powm1, e.args().to_vec())
        }
    }
}
