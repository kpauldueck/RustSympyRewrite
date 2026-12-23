//! `sympy.assumptions.handlers.common`: `Q.commutative`, `Q.is_true`, and
//! what the other handlers share.

use super::Handled;
use crate::assume::{fuzzy_and, fuzzy_group, fuzzy_or};
use crate::assumptions::{P, ask, q};
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::logic::boolalg::{conjuncts, not, or};
use crate::numbers::{num_prec, s};

/// `ask(Q.<p>(x), assumptions)`.
pub fn askq(p: P, x: &Expr, a: &Expr) -> Option<bool> {
    ask(&q(p, x), a)
}

/// `if ask(Q.<p>(x), assumptions):`.
pub fn yes(p: P, x: &Expr, a: &Expr) -> bool {
    askq(p, x, a) == Some(true)
}

/// `ask(~Q.<p>(x), assumptions)`.
pub fn ask_not(p: P, x: &Expr, a: &Expr) -> Option<bool> {
    ask(&not(&q(p, x)), a)
}

/// `test_closed_group(expr, assumptions, key)`: membership in a group with
/// respect to the current operation.
pub fn test_closed_group(expr: &Expr, a: &Expr, key: P) -> Option<bool> {
    fuzzy_group(expr.args().iter().map(|x| askq(key, x, a)), true)
}

/// `ask_all(*queries, assumptions)`.
pub fn ask_all(queries: &[Expr], a: &Expr) -> Option<bool> {
    fuzzy_and(queries.iter().map(|query| ask(query, a)))
}

/// `ask_any(*queries, assumptions)`.
pub fn ask_any(queries: &[Expr], a: &Expr) -> Option<bool> {
    fuzzy_or(queries.iter().map(|query| ask(query, a)))
}

/// `x._prec`, which only Numbers have.
pub fn prec(x: &Expr) -> i64 {
    if !x.is_Number() {
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute '_prec'", x.class_name()),
        );
    }
    num_prec(x)
}

/// The base and exponent of a Pow.
pub fn base_exp(e: &Expr) -> (&Expr, &Expr) {
    (e.arg(0), e.arg(1))
}

/// `base.exp` when `base.func == exp or (base.is_Pow and base.base == E)`.
pub fn exponent_of_e(base: &Expr) -> Option<&Expr> {
    if base.is_cls(C::Exp) {
        Some(base.arg(0))
    } else if base.is_Pow() && *base.arg(0) == s::exp1() {
        Some(base.arg(1))
    } else {
        None
    }
}

// CommutativePredicate

/// Objects are expected to be commutative unless otherwise stated.
pub fn commutative_symbol(expr: &Expr, a: &Expr) -> Handled {
    let assumps = conjuncts(a);
    let holds = q(P::Commutative, expr);
    let fails = not(&holds);
    Ok(Some(if let Some(c) = expr.is_commutative() {
        c && !assumps.contains(&fails)
    } else if assumps.contains(&holds) {
        true
    } else {
        !assumps.contains(&fails)
    }))
}

pub fn commutative_basic(expr: &Expr, a: &Expr) -> Handled {
    Ok(Some(
        expr.args().iter().all(|arg| yes(P::Commutative, arg, a)),
    ))
}

// IsTruePredicate

pub fn is_true_not(expr: &Expr, a: &Expr) -> Handled {
    let arg = expr.arg(0);
    if arg.is_Symbol() {
        // symbol used as abstract boolean object
        return Ok(None);
    }
    Ok(ask(arg, a).map(|value| !value))
}

pub fn is_true_or(expr: &Expr, a: &Expr) -> Handled {
    Ok(fuzzy_or(expr.args().iter().map(|arg| ask(arg, a))))
}

pub fn is_true_and(expr: &Expr, a: &Expr) -> Handled {
    Ok(fuzzy_and(expr.args().iter().map(|arg| ask(arg, a))))
}

/// `p, q = expr.args`.
fn two(expr: &Expr) -> (&Expr, &Expr) {
    match expr.args() {
        [p, q] => (p, q),
        _ => raise(ErrorKind::ValueError, "expected 2 values to unpack"),
    }
}

pub fn is_true_implies(expr: &Expr, a: &Expr) -> Handled {
    let (p, q) = two(expr);
    Ok(ask(&or(vec![not(p), q.clone()]), a))
}

pub fn is_true_equivalent(expr: &Expr, a: &Expr) -> Handled {
    let (p, q) = two(expr);
    let Some(pt) = ask(p, a) else {
        return Ok(None);
    };
    let Some(qt) = ask(q, a) else {
        return Ok(None);
    };
    Ok(Some(pt == qt))
}
