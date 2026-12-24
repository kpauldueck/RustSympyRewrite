//! Hyperbolic functions as trigonometric ones (Osborne's rule).

use super::{bottom_up, cot, is_trig, tan};
use crate::add;
use crate::basic::Pattern;
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::functions::{call, cos, sin};
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::py::PyDict;
use crate::simplify::signsimp;
use crate::simptools::collect;
use crate::symbol::dummy;

fn unhandled(e: &Expr) -> ! {
    raise(
        ErrorKind::NotImplementedError,
        format!("unhandled {}", e.class_name()),
    )
}

/// `_osborne(e, d)`: hyperbolic functions as trigonometric functions of
/// `d` times their argument. The symbol `d` keeps them from evaluating.
pub fn osborne(e: &Expr, d: &Expr) -> Expr {
    let i = s::imaginary_unit();
    bottom_up(e, |rv| {
        if !rv.is_a(Tag::HyperbolicFunction) {
            return rv.clone();
        }
        let a = rv.arg(0);
        let a = if a.is_Add() {
            add::from_args(a.args().iter().map(|t| t * d).collect(), None)
        } else {
            a * d
        };
        match rv.cls() {
            C::Sinh => &i * sin(&a),
            C::Cosh => cos(&a),
            C::Tanh => &i * tan(&a),
            C::Coth => cot(&a) / &i,
            C::Sech => call(C::Sec, vec![a]),
            C::Csch => call(C::Csc, vec![a]) / &i,
            _ => unhandled(rv),
        }
    })
}

/// `_osbornei(e, d)`: undoes [`osborne`].
pub fn osbornei(e: &Expr, d: &Expr) -> Expr {
    let i = s::imaginary_unit();
    let unit: PyDict<Expr, Expr> = [(d.clone(), s::one())].into_iter().collect();
    bottom_up(e, |rv| {
        if !is_trig(rv) {
            return rv.clone();
        }
        let (constant, x) = rv
            .arg(0)
            .as_independent(&[Pattern::Expr(d.clone())], Some(true));
        let a = x.xreplace(&unit) + constant * &i;
        let f = |cls: C| call(cls, vec![a.clone()]);
        match rv.cls() {
            C::Sin => f(C::Sinh) / &i,
            C::Cos => f(C::Cosh),
            C::Tan => f(C::Tanh) / &i,
            C::Cot => f(C::Coth) * &i,
            C::Sec => f(C::Sech),
            C::Csc => f(C::Csch) * &i,
            _ => unhandled(rv),
        }
    })
}

/// The function that [`hyper_as_trig`] returns along with its result.
#[derive(Clone, Debug)]
pub struct HyperbolicInverse {
    d: Expr,
    /// The trigonometric functions the Dummies stand for.
    masked: PyDict<Expr, Expr>,
}

impl HyperbolicInverse {
    pub(crate) fn new(d: &Expr, masked: impl Iterator<Item = (Expr, Expr)>) -> HyperbolicInverse {
        HyperbolicInverse {
            d: d.clone(),
            masked: masked.collect(),
        }
    }

    /// The Dummy, and what the other Dummies stand for.
    pub(crate) fn parts(&self) -> (&Expr, &PyDict<Expr, Expr>) {
        (&self.d, &self.masked)
    }

    /// Turns the trigonometric functions of `x` back into hyperbolic ones.
    pub fn apply(&self, x: &Expr) -> Expr {
        let x = osbornei(x, &self.d).xreplace(&self.masked);
        collect(&signsimp(&x, None), &[s::imaginary_unit()], None, false)
    }
}

/// `hyper_as_trig(rv)`: `rv` with its hyperbolic functions made
/// trigonometric and its trigonometric ones hidden behind Dummies, and the
/// way back.
pub fn hyper_as_trig(rv: &Expr) -> (Expr, HyperbolicInverse) {
    let reps: PyDict<Expr, Expr> = rv
        .atoms_where(is_trig)
        .into_iter()
        .map(|t| (t, dummy(None, &[])))
        .collect();
    let hidden = rv.xreplace(&reps);
    let d = dummy(None, &[]);
    let trig = osborne(&hidden, &d);
    let masked = reps.into_iter().map(|(t, v)| (v, t)).collect();
    (trig, HyperbolicInverse { d, masked })
}
