//! `sympy.assumptions.wrapper`: one syntax for the two assumptions systems.
//!
//! `AssumptionsWrapper(x, Q.real(x)).is_real` asks the new system, with the
//! deductions of the old one: the wrapper is a `Basic` whose
//! `_eval_is_<fact>` handlers are `ask(Q.<fact>(x), assumptions)`.

use super::{P, ask, q};
use crate::error::{ErrorKind, raise};
use crate::expr::{Data, Expr};
use crate::facts::Fact;
use crate::generated::{ClassId as C, FACT_NAMES};

/// `AssumptionsWrapper(expr, assumptions)`: `expr` itself without
/// assumptions.
pub fn wrap(expr: &Expr, assumptions: Option<&Expr>) -> Expr {
    match assumptions {
        None => expr.clone(),
        Some(a) => Expr::make(
            C::AssumptionsWrapper,
            Data::None,
            vec![expr.clone(), a.clone()],
        ),
    }
}

/// `AssumptionsWrapper._eval_is_<fact>`.
pub(crate) fn handler(w: &Expr, fact: Fact) -> Option<bool> {
    let name = FACT_NAMES[fact as usize];
    let Some(p) = P::by_name(name) else {
        // Q.polar
        raise(
            ErrorKind::AttributeError,
            format!("'AssumptionKeys' object has no attribute '{name}'"),
        )
    };
    ask(&q(p, w.arg(0)), w.arg(1))
}

fn is(obj: &Expr, fact: Fact, p: P, assumptions: Option<&Expr>) -> Option<bool> {
    match assumptions {
        None => obj.is(fact),
        Some(a) => ask(&q(p, obj), a),
    }
}

/// `is_infinite(obj, assumptions)`.
pub fn is_infinite(obj: &Expr, assumptions: Option<&Expr>) -> Option<bool> {
    is(obj, Fact::Infinite, P::Infinite, assumptions)
}

/// `is_extended_real(obj, assumptions)`.
pub fn is_extended_real(obj: &Expr, assumptions: Option<&Expr>) -> Option<bool> {
    is(obj, Fact::ExtendedReal, P::ExtendedReal, assumptions)
}

/// `is_extended_nonnegative(obj, assumptions)`.
pub fn is_extended_nonnegative(obj: &Expr, assumptions: Option<&Expr>) -> Option<bool> {
    is(
        obj,
        Fact::ExtendedNonnegative,
        P::ExtendedNonnegative,
        assumptions,
    )
}
