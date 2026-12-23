//! The parts of `sympy.sets.fancysets.Range` its LaTeX form needs: `size`,
//! `is_empty`, `is_iterable`, iteration and `self[-1]`.

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::numbers::{py_eq, s};
use crate::ops;

fn parts(r: &Expr) -> (&Expr, &Expr, &Expr) {
    (r.arg(0), r.arg(1), r.arg(2))
}

/// `(self.stop - self.start)/self.step`.
fn steps(r: &Expr) -> Expr {
    let (start, stop, step) = parts(r);
    ops::div(&ops::sub(stop, start), step)
}

/// `self.size`, or `None` where SymPy raises `ValueError` ("Invalid method
/// for symbolic Range").
pub(crate) fn size(r: &Expr) -> Option<Expr> {
    let (start, stop, _) = parts(r);
    if py_eq(start, stop) {
        return Some(s::zero());
    }
    let n = steps(r);
    if n.is_infinite() == Some(true) {
        return Some(s::infinity());
    }
    if n.is_extended_nonnegative() == Some(true)
        && r.args().iter().all(|i| i.is_integer() == Some(true))
    {
        // abs(floor(n))
        if n.is_Rational() {
            return Some(Expr::integer(n.p().floor_div(&n.q()).expect("q > 0").abs()));
        }
        if n.is_integer() == Some(true) {
            return Some(ops::abs(&n)); // floor(n) is n
        }
        not_ported("Range.size: floor of a symbolic number of steps");
    }
    None
}

/// `self.is_empty`.
pub(crate) fn is_empty(r: &Expr) -> Option<bool> {
    size(r)?.is_zero()
}

/// `self.is_iterable`.
pub(crate) fn is_iterable(r: &Expr) -> bool {
    let n = steps(r);
    if !(n.has_cls(C::Infinity) || n.has_cls(C::NegativeInfinity) || n.is_Integer()) {
        return false;
    }
    if matches!(r.arg(0).cls(), C::Infinity | C::NegativeInfinity) {
        return false;
    }
    n.is_extended_nonnegative() == Some(true)
        && r.args().iter().all(|i| i.is_integer() == Some(true))
}

/// The first `count` items of `iter(self)` (fewer when it is shorter).
pub(crate) fn first(r: &Expr, count: usize) -> Vec<Expr> {
    let n = size(r)
        .unwrap_or_else(|| raise(ErrorKind::ValueError, "Invalid method for symbolic Range"));
    if !(n.has_cls(C::Infinity) || n.has_cls(C::NegativeInfinity) || n.is_Integer()) {
        raise(ErrorKind::TypeError, "Cannot iterate over symbolic Range");
    }
    let (start, stop, step) = parts(r);
    if matches!(start.cls(), C::Infinity | C::NegativeInfinity) {
        raise(
            ErrorKind::TypeError,
            "Cannot iterate over Range with infinite start",
        );
    }
    let mut out = Vec::new();
    if py_eq(start, stop) {
        return out;
    }
    let count = match n.as_int().and_then(rsympy_num::Int::as_i64) {
        Some(n) => count.min(usize::try_from(n).unwrap_or(0)),
        None => count,
    };
    let mut i = start.clone();
    for _ in 0..count {
        out.push(i.clone());
        i = ops::add(&i, step);
    }
    out
}

/// `self[-1]`.
pub(crate) fn last(r: &Expr) -> Expr {
    let (start, stop, step) = parts(r);
    if py_eq(start, stop) {
        raise(ErrorKind::IndexError, "Range index out of range");
    }
    let ok = r
        .args()
        .iter()
        .all(|i| i.is_integer() == Some(true) || i.is_infinite() == Some(true));
    if !(ok && steps(r).is_extended_positive() == Some(true)) {
        raise(ErrorKind::ValueError, "Invalid method for symbolic Range");
    }
    if stop.is_infinite() == Some(true) {
        raise(
            ErrorKind::ValueError,
            "cannot slice from the end with an infinite value",
        );
    }
    ops::sub(stop, step)
}
