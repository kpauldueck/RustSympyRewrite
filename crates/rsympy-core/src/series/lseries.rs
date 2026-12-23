//! `Expr.lseries`: the terms of a series one at a time, as an iterator.
//! An infinite series gives an infinite iterator.

use crate::error::{ErrorKind, catch, not_ported, reraise};
use crate::expr::Expr;
use crate::generated::Method;
use crate::numbers::s;
use crate::ops;
use crate::order::order;
use crate::polyhooks::cancel;

use super::expr::{Start, only_variable, remove_o, start};
use super::protocol::eval_nseries_to;

/// The terms of a series, computed as they are asked for (so an exception
/// can come out of `next`).
pub type Terms = Box<dyn Iterator<Item = Expr>>;

/// `e.lseries(x)`.
pub fn series_terms(e: &Expr, x: &Expr) -> Terms {
    lseries(e, Some(x), &s::zero(), "+", None, &s::zero())
}

/// `e.lseries(x, x0, dir, logx, cdir)`, which is `e.series(..., n=None)`.
/// (The wrong variable or direction is an error at once, as in SymPy.)
pub fn lseries(
    e: &Expr,
    x: Option<&Expr>,
    x0: &Expr,
    dir: &str,
    logx: Option<&Expr>,
    cdir: &Expr,
) -> Terms {
    let x = match x {
        Some(x) => x.clone(),
        None => match only_variable(e, "x must be given for multivariate functions.") {
            Some(x) => x,
            // SymPy returns the expression itself here, not an iterator
            None => not_ported("Expr.lseries of an expression without symbols"),
        },
    };
    let (zero, one) = (s::zero(), s::one());
    let (cdir, first) = start(e, &x, x0, dir, cdir);
    match first {
        Start::Constant => Box::new(std::iter::once(e.clone())),
        Start::Infinite { cdir } => {
            let inverse = ops::div(&cdir, &x);
            let terms = catch(|| {
                let e = e.subs(&x, &inverse);
                lseries(&e, Some(&x), &zero, "+", None, &one)
            });
            match terms {
                Ok(terms) => Box::new(terms.map(move |t| t.subs(&x, &inverse))),
                Err(err) if err.kind == ErrorKind::PoleError => {
                    not_ported("Expr.lseries at oo: aseries with n=None")
                }
                Err(err) => reraise(err),
            }
        }
        Start::Shift { there, back } => {
            let terms = lseries(&e.subs(&x, &there), Some(&x), &zero, "+", logx, &one);
            Box::new(terms.map(move |t| t.subs(&x, &back)))
        }
        Start::Positive(xpos) => {
            let terms = lseries(&e.subs(&x, &xpos), Some(&xpos), x0, dir, logx, &cdir);
            Box::new(terms.map(move |t| t.subs(&xpos, &x)))
        }
        Start::Here => {
            let terms = eval_lseries(&remove_o(e), &x, logx, &cdir);
            let single = move |t: Expr| -> Terms {
                if t.is_Add() {
                    Box::new(SplitSum::new(t, &x))
                } else {
                    Box::new(std::iter::once(t))
                }
            };
            Box::new(terms.flat_map(single))
        }
    }
}

/// `yield_lseries` for a sum: its terms 1 at a time if possible, by
/// increasing the order until all the terms have been returned.
struct SplitSum {
    sum: Expr,
    x: Expr,
    yielded: Expr,
    /// The term given last, not yet in `yielded`.
    last: Option<Expr>,
    o: Expr,
    done: usize,
}

impl SplitSum {
    fn new(sum: Expr, x: &Expr) -> SplitSum {
        SplitSum {
            o: ops::mul(&order(&sum, std::slice::from_ref(x)), x),
            sum,
            x: x.clone(),
            yielded: s::zero(),
            last: None,
            done: 0,
        }
    }
}

impl Iterator for SplitSum {
    type Item = Expr;

    fn next(&mut self) -> Option<Expr> {
        if let Some(last) = self.last.take() {
            if self.done == self.sum.args().len() {
                self.last = Some(last);
                return None;
            }
            self.yielded = ops::add(&self.yielded, &last);
        }
        loop {
            let rest = ops::sub(&self.sum, &self.yielded);
            let term = remove_o(&ops::add(&rest, &self.o));
            self.o = ops::mul(&self.o, &self.x);
            if !term.truthy() || term.is_Order() {
                continue;
            }
            self.done += if term.is_Add() { term.args().len() } else { 1 };
            self.last = Some(term.clone());
            return Some(term);
        }
    }
}

/// `e._eval_lseries(x, logx, cdir)`, dispatched on the class of `e`.
fn eval_lseries(e: &Expr, x: &Expr, logx: Option<&Expr>, cdir: &Expr) -> Terms {
    match e.method_owner(Method::EvalNseries) {
        "Derivative" => {
            let terms = lseries(e.arg(0), Some(x), &s::zero(), "+", logx, cdir);
            super::nodes::derivative_eval_lseries(terms, e)
        }
        "Integral" => {
            if logx.is_some() {
                // expr.function.lseries(symb, logx): the point, not logx
                not_ported("Integral._eval_lseries with logx");
            }
            let e = crate::binding::as_dummy(e);
            let symb = super::nodes::integral_variable(&e, x);
            let limits = crate::concrete::limits(&e).to_vec();
            let terms = series_terms(e.arg(0), &symb);
            Box::new(terms.map(move |term| super::outside::integrate(&term, &limits)))
        }
        _ => Box::new(GrowingSeries {
            e: e.clone(),
            x: x.clone(),
            logx: logx.cloned(),
            cdir: cdir.clone(),
            n: 0,
            sum: None,
            finished: false,
        }),
    }
}

/// `Expr._eval_lseries`: `_eval_nseries` with a growing `n`, and the
/// difference to what was there before. As you can see, it is not very
/// efficient, because we are calculating the series over and over again.
struct GrowingSeries {
    e: Expr,
    x: Expr,
    logx: Option<Expr>,
    cdir: Expr,
    n: i64,
    /// The series so far.
    sum: Option<Expr>,
    finished: bool,
}

impl GrowingSeries {
    fn series(&self) -> Expr {
        let n = Expr::integer(self.n);
        eval_nseries_to(&self.e, &self.x, &n, self.logx.as_ref(), &self.cdir)
    }
}

impl Iterator for GrowingSeries {
    type Item = Expr;

    fn next(&mut self) -> Option<Expr> {
        if self.finished {
            return None;
        }
        let Some(sum) = self.sum.clone() else {
            let mut series = self.series();
            while series.is_Order() {
                self.n += 1;
                series = self.series();
            }
            let sum = remove_o(&series);
            self.finished = sum == s::zero();
            self.sum = Some(sum.clone());
            return Some(sum);
        };
        loop {
            self.n += 1;
            let series = remove_o(&self.series());
            if series != sum {
                self.sum = Some(series.clone());
                return Some(ops::sub(&series, &sum));
            }
            if cancel(&ops::sub(&series, &self.e)) == s::zero() {
                self.finished = true;
                return None;
            }
            if self.n > 10_000 {
                not_ported("Expr.lseries: SymPy looks for a next term forever");
            }
        }
    }
}
