//! `sympy.series.series_class`: the terms of a series object.
//!
//! `SeriesBase` is the base of [`super::fourier`]'s and [`super::formal`]'s
//! classes. This module has its methods and the operators of all of them.

use rsympy_num::Int;

use super::sequences::{Limits, cacheit, range_index, seq_formula};
use super::{formal, fourier};
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::exprtools::{py_gt, py_lt};
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::sets;

/// `isinstance(e, FourierSeries)`.
pub fn is_fourier(e: &Expr) -> bool {
    matches!(e.cls(), C::FourierSeries | C::FiniteFourierSeries)
}

/// `series.interval`: the indices of the terms.
pub fn interval(e: &Expr) -> Expr {
    let last = match e.cls() {
        C::FiniteFourierSeries => fourier::finite_length(e),
        _ => s::infinity(),
    };
    sets::interval_with(&s::zero(), &last, false, false)
}

/// `series.start`.
pub fn start(e: &Expr) -> Expr {
    sets::inf(&interval(e))
}

/// `series.stop`.
pub fn stop(e: &Expr) -> Expr {
    sets::sup(&interval(e))
}

/// `series.length`.
pub fn length(e: &Expr) -> Expr {
    match e.cls() {
        C::FiniteFourierSeries => ops::sub(&stop(e), &start(e)),
        _ => s::infinity(),
    }
}

/// `series.variables`, which is empty for every class.
pub(crate) fn free_symbols(e: &Expr) -> Vec<Expr> {
    e.args().iter().flat_map(Expr::free_symbols).collect()
}

/// `series._ith_point(i)`. (Every series starts at 0.)
pub fn ith_point(e: &Expr, i: &Expr) -> Expr {
    ops::add(&start(e), i)
}

/// `series.term(pt)`.
pub fn term(e: &Expr, pt: &Expr) -> Expr {
    cacheit(|| {
        if py_lt(pt, &start(e)) || py_gt(pt, &stop(e)) {
            raise(
                ErrorKind::IndexError,
                format!("Index {pt} out of bounds {}", interval(e)),
            );
        }
        eval_term(e, pt)
    })
}

/// `series._eval_term(pt)`.
pub fn eval_term(e: &Expr, pt: &Expr) -> Expr {
    if is_fourier(e) {
        fourier::eval_term(e, pt)
    } else {
        formal::eval_term(e, pt)
    }
}

/// `iter(series)`: the terms, computed one at a time.
pub fn terms(e: &Expr) -> impl Iterator<Item = Expr> + 'static {
    let (e, length) = (e.clone(), length(e));
    (0i64..)
        .map(Expr::integer)
        .take_while(move |i| py_lt(i, &length))
        .map(move |i| term(&e, &ith_point(&e, &i)))
}

/// `series[start:stop:step]`.
pub fn slice(e: &Expr, from: Option<&Expr>, to: Option<&Expr>, step: Option<&Expr>) -> Vec<Expr> {
    let to = to.cloned().unwrap_or_else(|| length(e));
    super::sequences::indices(from, &to, step)
        .map(|i: Int| term(e, &ith_point(e, &Expr::integer(i))))
        .collect()
}

// ---------------------------------------------------------------------------
// operators

/// `a.__add__(b)` of a series class.
pub(crate) fn add(a: &Expr, b: &Expr) -> Expr {
    if is_fourier(a) {
        fourier::add(a, b)
    } else {
        formal::add(a, b)
    }
}

/// `a - b`: every class has `self.__add__(-other)`.
pub(crate) fn sub(a: &Expr, b: &Expr) -> Expr {
    add(a, &ops::neg(b))
}

/// `-a`.
pub(crate) fn neg(a: &Expr) -> Expr {
    if is_fourier(a) {
        fourier::scale(a, &s::negative_one())
    } else {
        formal::neg(a)
    }
}

/// `a.__mul__(b)` of a `FormalPowerSeries`; `None` for `Expr.__mul__`.
pub(crate) fn mul(a: &Expr, b: &Expr) -> Option<Expr> {
    formal::is_formal(a).then(|| formal::mul(a, b))
}

/// The reflected operator `e.__r<op>__(o)` of a `FormalPowerSeries` with a
/// Python number `o`; `None` for those of `Expr`.
pub(crate) fn reflected(op: &str, o: &Expr, e: &Expr) -> Option<Expr> {
    if !formal::is_formal(e) {
        return None;
    }
    Some(match op {
        "add" => formal::add(e, o),
        "sub" => formal::add(&formal::neg(e), o),
        _ => formal::mul(e, o),
    })
}

/// `series._eval_as_leading_term(x, logx, cdir)`: the first term that is
/// not 0.
pub(crate) fn eval_as_leading_term(e: &Expr) -> Option<Expr> {
    terms(e).find(|t| !t.is_cls(C::Zero))
}

/// `SeqFormula(formula, (n, start, oo))`.
pub(super) fn formula_from(formula: &Expr, n: &Expr, start: i64) -> Expr {
    let limits = Limits::Full(n.clone(), Expr::integer(start), s::infinity());
    seq_formula(formula, limits)
}

/// `range(...)` of an `n` that has to be an int.
pub(super) fn count(n: &Expr) -> Int {
    range_index(n)
}
