//! Sets of numbers: where [`solveset`](crate::solveset) looks, and what it
//! finds.

use rsympy_core::Expr;
use rsympy_core::sets as raw;

use crate::error::Result;
use crate::value::{Value, call_expr, call_method, call_with};

/// `S.Reals`
pub fn reals() -> Expr {
    raw::reals()
}

/// `S.Complexes`
pub fn complexes() -> Expr {
    raw::complexes()
}

/// `S.Integers`
pub fn integers() -> Expr {
    raw::integers()
}

/// The closed interval from `a` to `b`. [`call`](crate::call) makes others:
/// `call("Interval.open", ...)`.
pub fn interval(a: impl Into<Expr>, b: impl Into<Expr>) -> Result<Expr> {
    call_expr("Interval", vec![a.into().into(), b.into().into()], vec![])
}

/// `FiniteSet(*items)`.
pub fn finite(items: &[Expr]) -> Result<Expr> {
    call_with("FiniteSet", items.iter().map(Value::from), [])?.into_expr()
}

/// Whether `x` is in the set: `true`, `false`, or the condition for it.
///
/// ```
/// use rsympy::sets::{contains, interval};
///
/// assert_eq!(contains(interval(0, 1)?, 2)?.to_string(), "False");
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn contains(set: impl Into<Expr>, x: impl Into<Expr>) -> Result<Expr> {
    call_method(set.into(), "contains", [x.into().into()])?.into_expr()
}

/// Where the function of `x` is defined and continuous, within `domain`.
///
/// ```
/// use rsympy::{parse, sets, symbol};
///
/// let e = parse("1/(x - 2)")?;
/// let found = sets::continuous_domain(&e, symbol("x"), sets::reals())?;
/// assert_eq!(found.to_string(), "Union(Interval.open(-oo, 2), Interval.open(2, oo))");
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn continuous_domain(
    e: impl Into<Expr>,
    x: impl Into<Expr>,
    domain: impl Into<Expr>,
) -> Result<Expr> {
    let args = vec![e.into().into(), x.into().into(), domain.into().into()];
    call_expr("calculus.util.continuous_domain", args, vec![])
}
