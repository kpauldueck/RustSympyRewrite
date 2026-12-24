//! `sympy.functions.special.zeta_functions.zeta`: `eval`, the facts,
//! `fdiff`, `expand(func=True)` and the rewrite to `bernoulli`. (The
//! other rewrites, the evalf and the other zeta functions are in
//! [`super::special::zetas`].)

mod series;

use crate::assume::fuzzy_not;
use crate::expr::Expr;
use crate::facts::Fact;
use crate::functions::combnumbers::{bernoulli, harmonic_m};
use crate::functions::exponential::argument_index_error;
use crate::functions::factorials::{factorial, int, no, yes};
use crate::functions::{Head, Hints, call, default_eval_is};
use crate::generated::ClassId as C;
use crate::numbers::{py_eq, s};
use crate::ops;

/// `zeta(s, a)`.
pub fn zeta(s_: &Expr, a: &Expr) -> Expr {
    call(C::Zeta, vec![s_.clone(), a.clone()])
}

/// `zeta(s)`.
pub fn zeta1(s_: &Expr) -> Expr {
    call(C::Zeta, vec![s_.clone()])
}

/// `-(2*pi*I)**s * bernoulli(s) / (2*factorial(s))`.
fn even_value(s_: &Expr) -> Expr {
    let b = int(2) * s::pi() * s::imaginary_unit();
    -ops::pow(&b, s_) * bernoulli(s_, None) / (int(2) * factorial(s_))
}

/// The head of `zeta`.
pub struct ZetaHead;

impl Head for ZetaHead {
    fn class_id(&self) -> C {
        C::Zeta
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let (s_, a) = (&args[0], args.get(1));
        let a_is = |c: C| a.is_some_and(|a| a.is_cls(c));
        if a_is(C::One) {
            return Some(zeta1(s_));
        } else if s_.is_cls(C::NaN) || a_is(C::NaN) {
            return Some(s::nan());
        } else if s_.is_cls(C::One) {
            return Some(s::complex_infinity());
        } else if s_.is_cls(C::Infinity) {
            return Some(s::one());
        } else if a_is(C::Infinity) {
            return Some(s::zero());
        }

        let sint = s_.is_Integer();
        let a = a.cloned().unwrap_or_else(s::one);
        if sint && !s_.p().is_positive() {
            return Some(bernoulli(&(s::one() - s_), Some(&a)) / (s_ - 1));
        } else if a.is_cls(C::One) {
            if sint && s_.p().is_even() {
                return Some(even_value(s_));
            }
        } else if sint && a.is_Integer() && a.p().is_positive() {
            return Some(zeta1(s_) - harmonic_m(&(&a - 1), s_));
        } else if a.is_Integer()
            && !a.p().is_positive()
            && (no(s_.is_integer()) || no(s_.is_nonpositive()))
        {
            return Some(s::nan());
        }
        None
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex != 2 {
            argument_index_error(e, argindex);
        }
        let s_ = e.arg(0);
        let a = e.args().get(1).cloned().unwrap_or_else(s::one);
        -s_ * zeta(&(s_ + 1), &a)
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        match e.handler_owner(fact) {
            Some("zeta._eval_is_finite") => fuzzy_not((e.arg(0) - 1).is_zero()),
            _ => default_eval_is(e, fact),
        }
    }

    crate::series::hooks::series_hooks! {
        leading_term = |e, x, logx, _| series::leading_term(e, x, logx);
    }
}

/// `zeta._eval_expand_func()`.
pub(crate) fn zeta_expand_func(e: &Expr, _h: &Hints) -> Expr {
    let s_ = e.arg(0);
    let a = e.args().get(1).cloned().unwrap_or_else(s::one);
    if yes(a.is_integer()) {
        if yes(a.is_positive()) {
            return zeta1(s_) - harmonic_m(&(&a - 1), s_);
        }
        if yes(a.is_nonpositive()) && (no(s_.is_integer()) || no(s_.is_nonpositive())) {
            return s::nan();
        }
    }
    e.clone()
}

/// `zeta._eval_rewrite_as_bernoulli(s, a)`.
pub(crate) fn zeta_rewrite_bernoulli(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let s_ = &args[0];
    let a = args.get(1).cloned().unwrap_or_else(s::one);
    if py_eq(&a, &s::one()) && yes(s_.is_integer()) && yes(s_.is_nonnegative()) && yes(s_.is_even())
    {
        return Some(even_value(s_));
    }
    Some(bernoulli(&(s::one() - s_), Some(&a)) / (s_ - 1))
}
