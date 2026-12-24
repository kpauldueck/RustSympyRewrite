//! `sympy.codegen.numpy_nodes`: `logaddexp`, `logaddexp2`, `maximum` and
//! `minimum`.

use crate::add::add_with;
use crate::compare::sorted_default;
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::functions::exponential::argument_index_error;
use crate::functions::{Head, Hints, application, call, call_with, exp, log, minmax};
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::power::{pow, pow_with};

fn two() -> Expr {
    Expr::integer(2)
}

/// `_logaddexp(x1, x2, evaluate=evaluate)`.
fn logaddexp(x1: &Expr, x2: &Expr, evaluate: bool) -> Expr {
    let exp = |x: &Expr| call_with(C::Exp, vec![x.clone()], Some(evaluate));
    log(&add_with(vec![exp(x1), exp(x2)], evaluate))
}

/// `_logaddexp2(x1, x2, evaluate=evaluate)`.
fn logaddexp2(x1: &Expr, x2: &Expr, evaluate: bool) -> Expr {
    let exp2 = |x: &Expr| pow_with(&two(), x, evaluate);
    // _lb(x): log(x)/log(2), evaluated
    let sum = add_with(vec![exp2(x1), exp2(x2)], evaluate);
    ops::div(&log(&sum), &log(&two()))
}

fn meaning(cls: C, args: &[Expr], evaluate: bool) -> Expr {
    let f = if cls == C::Logaddexp {
        logaddexp
    } else {
        logaddexp2
    };
    f(&args[0], &args[1], evaluate)
}

/// `_eval_rewrite_as_log(x1, x2, **kwargs)` of `logaddexp` and
/// `logaddexp2`.
pub(crate) fn rewrite_log(e: &Expr, args: &[Expr], _hints: &Hints) -> Option<Expr> {
    Some(meaning(e.cls(), args, true))
}

fn no_hints(hints: &Hints) {
    if !hints.0.is_empty() {
        raise(ErrorKind::TypeError, "got an unexpected keyword argument");
    }
}

/// `maximum._eval_rewrite_as_Max(*args)`.
pub(crate) fn rewrite_max(e: &Expr, _args: &[Expr], hints: &Hints) -> Option<Expr> {
    no_hints(hints);
    Some(minmax::max(e.args().to_vec()))
}

/// `minimum._eval_rewrite_as_Min(*args)`.
pub(crate) fn rewrite_min(e: &Expr, _args: &[Expr], hints: &Hints) -> Option<Expr> {
    no_hints(hints);
    Some(minmax::min(e.args().to_vec()))
}

/// The head of `logaddexp` or `logaddexp2`.
pub struct LogaddexpHead(C);

static HEADS: [LogaddexpHead; 2] = [LogaddexpHead(C::Logaddexp), LogaddexpHead(C::Logaddexp2)];

/// The head of a class of this module.
pub(super) fn head(cls: C) -> Option<&'static dyn Head> {
    let h = HEADS.iter().find(|h| h.0 == cls)?;
    Some(h)
}

impl Head for LogaddexpHead {
    fn class_id(&self) -> C {
        self.0
    }

    /// `cls.__new__(cls, *args)`, which sorts them.
    fn new(&self, mut args: Vec<Expr>, evaluate: Option<bool>) -> Expr {
        if evaluate.is_some() {
            raise(
                ErrorKind::TypeError,
                "__new__() got an unexpected keyword argument 'evaluate'",
            );
        }
        sorted_default(&mut args);
        application::function_new(self, args, None)
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        let (wrt, other) = match argindex {
            1 => (e.arg(0), e.arg(1)),
            2 => (e.arg(1), e.arg(0)),
            _ => argument_index_error(e, argindex),
        };
        let d = ops::sub(other, wrt);
        let power = if self.0 == C::Logaddexp {
            exp(&d)
        } else {
            pow(&two(), &d)
        };
        ops::div(&s::one(), &ops::add(&s::one(), &power))
    }

    fn eval_evalf(&self, e: &Expr, prec: i64) -> Option<Expr> {
        // (the binary precision, taken as a number of digits)
        Some(crate::evalf::evalf(&e.rewrite("log"), prec))
    }

    fn eval_simplify(&self, e: &Expr, _: &crate::simplify::SimplifyOptions) -> Expr {
        let args: Vec<Expr> = e
            .args()
            .iter()
            .map(|x| {
                let x = super::simplify(x);
                if self.0 == C::Logaddexp {
                    x
                } else {
                    super::factor(&x)
                }
            })
            .collect();
        let candidate = meaning(self.0, &args, true);
        if candidate != meaning(self.0, &args, false) {
            candidate
        } else {
            call(self.0, args)
        }
    }
}
