//! `period(symbol)` of the trigonometric functions.

use super::*;
use crate::basic::Pattern;
use crate::error::{ErrorKind, raise};
use crate::expand::expand_mul;

/// `e.period(symbol)`. With no `symbol`, SymPy takes the first free symbol
/// in set order, so an argument with several is not ported.
pub fn period(e: &Expr, symbol: Option<&Expr>) -> Expr {
    let general_period = match e.cls() {
        C::Sin | C::Cos => int(2) * s::pi(),
        C::Tan | C::Cot => s::pi(),
        // ReciprocalTrigonometricFunction._period: of _reciprocal_of(f)
        C::Sec => return period(&cos(&expand_mul(e.arg(0), true)), symbol),
        C::Csc => return period(&sin(&expand_mul(e.arg(0), true)), symbol),
        _ => raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'period'", e.class_name()),
        ),
    };
    // TrigonometricFunction._period(general_period, symbol)
    let f = expand_mul(e.arg(0), true);
    let free = f.free_symbols();
    let symbol = match (symbol, free.as_slice()) {
        (Some(x), _) => x.clone(),
        (None, [x]) => x.clone(),
        (None, []) => raise(ErrorKind::IndexError, "tuple index out of range"),
        (None, _) => not_ported("TrigonometricFunction._period: the first of several symbols"),
    };
    if !f.has(&symbol) {
        return s::zero();
    }
    if f == symbol {
        return general_period;
    }
    if free.contains(&symbol) {
        let on = |e: &Expr, as_add| e.as_independent(&[Pattern::Expr(symbol.clone())], as_add);
        if f.is_Mul() {
            let (g, h) = on(&f, None);
            if h == symbol {
                return general_period / ops::abs(&g);
            }
        }
        if f.is_Add() {
            let (_, h) = on(&f, None);
            let (g, h) = on(&h, Some(false));
            if h == symbol {
                return general_period / ops::abs(&g);
            }
        }
    }
    raise(
        ErrorKind::NotImplementedError,
        "Use the periodicity function instead.",
    )
}
