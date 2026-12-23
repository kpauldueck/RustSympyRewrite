//! `sympy.assumptions.ask`: the `ask` function.

use super::assume::{eval_ask, global_assumptions};
use super::relation::equality::binrelpred;
use super::{P, apply, arguments, function, has_boolean_kind, is_applied, is_predicate};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::relational::Fuzzy;

/// `ask(proposition, assumptions)` in the context of the global assumptions:
/// whether the proposition is true, `None` if that cannot be determined.
/// Without assumptions, `assumptions` is `S.true`.
///
/// Raises `TypeError` for what is no logical expression and `ValueError` for
/// inconsistent assumptions.
pub fn ask(proposition: &Expr, assumptions: &Expr) -> Option<bool> {
    ask_in(proposition, assumptions, &global_assumptions())
}

/// `ask(proposition, assumptions, context)`.
pub fn ask_in(proposition: &Expr, assumptions: &Expr, context: &[Expr]) -> Option<bool> {
    for (e, what) in [(proposition, "proposition"), (assumptions, "assumptions")] {
        if is_predicate(e) || !has_boolean_kind(e) {
            raise(
                ErrorKind::TypeError,
                format!("{what} must be a valid logical expression"),
            );
        }
    }

    let (key, args) = if is_applied(proposition) {
        (function(proposition).clone(), arguments(proposition))
    } else if let Some(p) = binrelpred(proposition.cls()) {
        (p.expr(), proposition.args())
    } else {
        (P::IsTrue.expr(), std::slice::from_ref(proposition))
    };

    if assumptions.cls() != crate::ClassId::BooleanTrue || !context.is_empty() {
        not_ported("ask with assumptions (needs CNF)");
    }

    // direct resolution method, no logic
    match eval_ask(&apply(&key, args.to_vec()), assumptions) {
        Fuzzy::Py(None) => {}
        Fuzzy::Py(Some(v)) => return Some(v),
        Fuzzy::Sym(e) => return Some(e.truthy()),
    }

    // using satask (still costly)
    not_ported("satask")
}
