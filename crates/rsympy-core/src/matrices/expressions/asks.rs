//! What the matrix expressions ask about themselves, in the
//! `global_assumptions`.

use super::*;
use crate::assumptions::{ask, q};

fn is(p: C, e: &Expr) -> Option<bool> {
    ask(&q(p, e), &s::true_())
}

/// `ask(Q.integer(e))`.
pub fn integer(e: &Expr) -> Option<bool> {
    is(C::IntegerPredicate, e)
}

/// `ask(Q.diagonal(e))`.
pub fn diagonal(e: &Expr) -> Option<bool> {
    is(C::DiagonalPredicate, e)
}

/// `ask(Q.invertible(e))`.
pub fn invertible(e: &Expr) -> Option<bool> {
    is(C::InvertiblePredicate, e)
}
