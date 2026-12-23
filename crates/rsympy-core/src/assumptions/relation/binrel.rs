//! `sympy.assumptions.relation.binrel`: `AppliedBinaryRelation`.
//!
//! All binary relations SymPy defines are those of [`super::equality`], which
//! override `BinaryRelation.eval` and have no handlers. So its own `eval`,
//! for relations a user defines, is not here.

use super::equality;
use crate::assumptions::{P, arguments, ask, function, q2};
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::logic::boolalg::{conjuncts, new_boolfunc};
use crate::logic::simplify::simplify;
use crate::ops;
use crate::relational::Fuzzy;

fn relation(e: &Expr) -> P {
    P::of(function(e)).expect("an AppliedBinaryRelation")
}

/// `e.lhs`.
pub fn lhs(e: &Expr) -> &Expr {
    &arguments(e)[0]
}

/// `e.rhs`.
pub fn rhs(e: &Expr) -> &Expr {
    &arguments(e)[1]
}

/// `e.reversed`: the relationship with sides reversed.
pub fn reversed(e: &Expr) -> Expr {
    q2(equality::reversed(relation(e)), rhs(e), lhs(e))
}

/// `e.reversedsign`: the relationship with signs reversed.
pub fn reversedsign(e: &Expr) -> Expr {
    if arguments(e)
        .iter()
        .any(crate::assumptions::has_boolean_kind)
    {
        return e.clone();
    }
    q2(
        equality::reversed(relation(e)),
        &ops::neg(lhs(e)),
        &ops::neg(rhs(e)),
    )
}

/// `e.negated`.
pub fn negated(e: &Expr) -> Expr {
    q2(equality::negated(relation(e)), lhs(e), rhs(e))
}

/// `e._eval_ask(assumptions)`.
pub fn eval_ask(e: &Expr, assumptions: &Expr) -> Fuzzy {
    let conj_assumps: Vec<Expr> = conjuncts(assumptions)
        .into_iter()
        .map(|a| match equality::binrelpred(a.cls()) {
            Some(p) => q2(p, a.arg(0), a.arg(1)),
            None => a,
        })
        .collect();

    // After CNF in assumptions module is modified to take polyadic
    // predicate, this will be removed
    let reversed = reversed(e);
    if [e, &reversed].iter().any(|rel| conj_assumps.contains(rel)) {
        return Fuzzy::Py(Some(true));
    }
    let not = |e: &Expr| new_boolfunc(C::Not, vec![e.clone()], Some(false));
    let neg_rels = [negated(e), negated(&reversed), not(e), not(&reversed)];
    if neg_rels.iter().any(|rel| conj_assumps.contains(rel)) {
        return Fuzzy::Py(Some(false));
    }

    // evaluation using multipledispatching
    let p = relation(e);
    let ret = equality::eval(p, arguments(e), assumptions);
    if !ret.is_none() {
        return ret;
    }

    // simplify the args and try again
    let args: Vec<Expr> = arguments(e).iter().map(simplify).collect();
    equality::eval(p, &args, assumptions)
}

/// `bool(e)`.
pub fn truthy(e: &Expr) -> bool {
    ask(e, &crate::numbers::s::true_()).unwrap_or_else(|| {
        raise(
            ErrorKind::TypeError,
            "Cannot determine truth value of an AppliedBinaryRelation",
        )
    })
}
