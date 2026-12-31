//! Sets of numbers: where [`solveset`](crate::solveset) looks, and what it
//! finds.

use rsympy_core::Expr;
use rsympy_core::sets as raw;

use crate::error::Result;
use crate::value::{call_expr, call_method, call_with, values};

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
pub fn finite(items: impl IntoIterator<Item = impl Into<Expr>>) -> Result<Expr> {
    call_with("FiniteSet", values(items), [])?.into_expr()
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

/// Where the function of `x` has a pole or no value, as far as SymPy sees.
///
/// ```
/// use rsympy::{parse, sets::singularities, symbol};
///
/// let found = singularities(parse("1/(x**2 - 1)")?, symbol("x"))?;
/// assert_eq!(found.to_string(), "{-1, 1}");
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn singularities(e: impl Into<Expr>, x: impl Into<Expr>) -> Result<Expr> {
    call_expr(
        "singularities",
        vec![e.into().into(), x.into().into()],
        vec![],
    )
}

macro_rules! of_two {
    ($($(#[$doc:meta])* $name:ident $class:literal;)*) => {$(
        $(#[$doc])*
        pub fn $name(a: impl Into<Expr>, b: impl Into<Expr>) -> Result<Expr> {
            call_expr($class, vec![a.into().into(), b.into().into()], vec![])
        }
    )*};
}
of_two! {
    /// What is in one of the sets or in both.
    union "Union";
    /// What is in both sets.
    intersection "Intersection";
    /// What is in the first set and not in the second.
    complement "Complement";
}
