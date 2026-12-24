//! `sympy.calculus.singularities`: the points where a function is not
//! analytic, and whether it increases or decreases on a set.

use crate::basic::{Pattern, atoms};
use crate::error::{ErrorKind, catch_kind, raise};
use crate::expr::Expr;
use crate::functions::Hints;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::polyhooks::solveset;
use crate::rewrite::rewrite;
use crate::sets::{complexes, intersection, is_subset, reals, union};
use crate::symbol::symbol as new_symbol;

/// `singularities(expression, symbol, domain)`; without a `domain`, the
/// Reals for a real symbol and the Complexes for any other.
pub fn singularities(expression: &Expr, symbol: &Expr, domain: Option<&Expr>) -> Expr {
    let domain = domain.cloned().unwrap_or_else(|| {
        if symbol.is_real() == Some(true) {
            reals()
        } else {
            complexes()
        }
    });
    let classes = |c: &[C]| c.iter().map(|c| Pattern::Class(*c)).collect::<Vec<_>>();
    let find = || {
        let mut sings = s::empty_set();
        let mut add = |f: &Expr| {
            sings = union(vec![sings.clone(), solveset(f, Some(symbol), &domain)]);
        };
        let hints = Hints::default();
        let e = rewrite(
            expression,
            &classes(&[C::Sec, C::Csc, C::Cot, C::Tan]),
            "cos",
            true,
            &hints,
        );
        let e = rewrite(
            &e,
            &classes(&[C::Sech, C::Csch, C::Coth, C::Tanh]),
            "cosh",
            true,
            &hints,
        );
        for i in atoms(&e, &classes(&[C::Pow])) {
            if i.arg(1).is_infinite() == Some(true) {
                raise(ErrorKind::NotImplementedError, "");
            }
            if i.arg(1).is_negative() == Some(true) {
                // XXX: exponent of varying sign not handled
                add(i.arg(0));
            }
        }
        for i in atoms(expression, &classes(&[C::Log, C::Asech, C::Acsch])) {
            add(i.arg(0));
        }
        for i in atoms(expression, &classes(&[C::Atanh, C::Acoth])) {
            add(&ops::sub(i.arg(0), &s::one()));
            add(&ops::add(i.arg(0), &s::one()));
        }
        sings
    };
    catch_kind(ErrorKind::NotImplementedError, find).unwrap_or_else(|| {
        raise(
            ErrorKind::NotImplementedError,
            "Methods for determining the singularities of this function have not been developed.",
        )
    })
}

/// The variable that the monotonicity functions differentiate by.
fn variable(expression: &Expr, symbol: Option<&Expr>) -> Expr {
    if let Some(symbol) = symbol {
        return symbol.clone();
    }
    let mut free = expression.free_symbols();
    if free.len() > 1 {
        raise(
            ErrorKind::NotImplementedError,
            "The function has not yet been implemented for all multivariate expressions.",
        );
    }
    free.pop().unwrap_or_else(|| new_symbol("x"))
}

/// `monotonicity_helper(expression, predicate, interval, symbol)`: whether
/// `predicate(derivative)` holds on the whole interval. `None`: SymPy
/// cannot tell.
pub(crate) fn monotonicity_helper(
    expression: &Expr,
    predicate: &dyn Fn(&Expr) -> Expr,
    interval: &Expr,
    symbol: Option<&Expr>,
) -> Option<bool> {
    let variable = variable(expression, symbol);
    let derivative = expression.diff(&variable);
    let predicate_interval = solveset(&predicate(&derivative), Some(&variable), &reals());
    is_subset(interval, &predicate_interval)
}

/// `is_increasing(expression, interval, symbol)`.
pub fn is_increasing(e: &Expr, interval: &Expr, symbol: Option<&Expr>) -> Option<bool> {
    monotonicity_helper(e, &|d| ops::ge(d, &s::zero()), interval, symbol)
}

/// `is_strictly_increasing(expression, interval, symbol)`.
pub fn is_strictly_increasing(e: &Expr, interval: &Expr, symbol: Option<&Expr>) -> Option<bool> {
    monotonicity_helper(e, &|d| ops::gt(d, &s::zero()), interval, symbol)
}

/// `is_decreasing(expression, interval, symbol)`.
pub fn is_decreasing(e: &Expr, interval: &Expr, symbol: Option<&Expr>) -> Option<bool> {
    monotonicity_helper(e, &|d| ops::le(d, &s::zero()), interval, symbol)
}

/// `is_strictly_decreasing(expression, interval, symbol)`.
pub fn is_strictly_decreasing(e: &Expr, interval: &Expr, symbol: Option<&Expr>) -> Option<bool> {
    monotonicity_helper(e, &|d| ops::lt(d, &s::zero()), interval, symbol)
}

/// `is_monotonic(expression, interval, symbol)`.
pub fn is_monotonic(e: &Expr, interval: &Expr, symbol: Option<&Expr>) -> Option<bool> {
    let variable = variable(e, symbol);
    let turning_points = solveset(&e.diff(&variable), Some(&variable), interval);
    let common = intersection(vec![interval.clone(), turning_points]);
    Some(common.is_cls(C::EmptySet))
}
