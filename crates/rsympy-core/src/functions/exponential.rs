//! `sympy.functions.elementary.exponential`: `ExpBase`, `exp_polar`,
//! `exp`, `log`, `LambertW` and `match_real_imag`.
//!
//! `isinstance(e, exp)` is also true for an (unevaluated) `Pow(E, x)`
//! (`ExpMeta`): [`is_exp`]. For those `e.exp` is the exponent
//! ([`exp_arg`]) but `e.args[0]` is `E`.
//!
//! Series (`_eval_nseries`, `_eval_as_leading_term`), `_eval_simplify`,
//! `_eval_refine` and the `AccumBounds`, `SetExpr` and Matrix arguments
//! are not ported.

mod series;

use rsympy_num::Int;

use crate::assume::{fuzzy_and, fuzzy_not, fuzzy_or};
use crate::basic::Pattern;
use crate::complexparts::RealImag;
use crate::error::{ErrorKind, catch_kind, not_ported, raise};
use crate::expand::{expand_log, expand_mul};
use crate::expr::Expr;
use crate::exprtools::py_gt;
use crate::facts::Fact;
use crate::functions::complexes::{as_coefficient, unpolarify};
use crate::functions::{
    FunctionClass, Head, HintValue, Hints, abs, adjoint, arg as argument, call, call_with,
    conjugate, cos, default_eval_evalf, default_eval_is, exp, im, log, re, sin, transpose,
};
use crate::generated::ClassId as C;
use crate::mul::mul;
use crate::numbers::s;
use crate::ops;
use crate::power::{pow, pow_with};

/// `isinstance(e, exp)`: an `exp`, or a `Pow` with base `E`.
pub fn is_exp(e: &Expr) -> bool {
    e.is_cls(C::Exp) || (e.is_Pow() && e.arg(0).is_cls(C::Exp1))
}

/// `e.exp` for an `ExpBase` or a `Pow`.
pub fn exp_arg(e: &Expr) -> &Expr {
    if e.is_Pow() { e.arg(1) } else { e.arg(0) }
}

/// `raise ArgumentIndexError(self, argindex)`.
pub(crate) fn argument_index_error(e: &Expr, argindex: usize) -> ! {
    raise(
        ErrorKind::ArgumentIndexError,
        format!("Invalid operation with argument number {argindex} for Function {e:?}"),
    )
}

// ---------------------------------------------------------------------------
// ExpBase

/// The methods of `ExpBase`, for `exp` and `exp_polar`.
mod exp_base {
    use super::*;

    /// `ExpBase.as_numer_denom()`: this with a positive exponent, as a
    /// fraction.
    pub fn as_numer_denom(e: &Expr) -> (Expr, Expr) {
        // this should be the same as Pow.as_numer_denom wrt
        // exponent handling
        if e.is_commutative() != Some(true) {
            return (e.clone(), s::one());
        }
        let exp = e.arg(0);
        let mut neg_exp = exp.is_negative() == Some(true);
        if !neg_exp && ops::neg(exp).is_negative() != Some(true) {
            neg_exp = exp.could_extract_minus_sign();
        }
        if neg_exp {
            return (s::one(), call(e.cls(), vec![ops::neg(exp)]));
        }
        (e.clone(), s::one())
    }

    /// `ExpBase.as_base_exp()`: `(self.func(1), Mul(*self.args))`.
    pub fn as_base_exp(e: &Expr) -> (Expr, Expr) {
        (call(e.cls(), vec![s::one()]), mul(e.args().to_vec()))
    }

    /// `ExpBase._eval_is_finite`, `_eval_is_rational`, `_eval_is_zero`.
    pub fn eval_is(e: &Expr, fact: Fact) -> Option<bool> {
        let arg = e.arg(0);
        match fact {
            Fact::Finite => {
                if arg.is_infinite() == Some(true) {
                    if arg.is_extended_negative() == Some(true) {
                        return Some(true);
                    }
                    if arg.is_extended_positive() == Some(true) {
                        return Some(false);
                    }
                }
                if arg.is_finite() == Some(true) {
                    return Some(true);
                }
                None
            }
            Fact::Rational => {
                let v = call(e.cls(), e.args().to_vec());
                if v.is_cls(e.cls()) {
                    let z = v.arg(0).is_zero();
                    if z == Some(true) {
                        return Some(true);
                    } else if v.arg(0).is_rational() == Some(true) && fuzzy_not(z) == Some(true) {
                        return Some(false);
                    }
                    None
                } else {
                    v.is_rational()
                }
            }
            Fact::Zero => Some(arg.is_cls(C::NegativeInfinity)),
            _ => default_eval_is(e, fact),
        }
    }

    /// `ExpBase._eval_power(other)`: `exp(arg)**e -> exp(arg*e)` if
    /// assumptions allow it.
    pub fn eval_power(e: &Expr, other: &Expr) -> Option<Expr> {
        let (b, x) = e.as_base_exp();
        crate::power::eval_power(&pow_with(&b, &x, false), other)
    }
}

/// `ExpBase._eval_expand_power_exp(**hints)`: `exp(a + b) -> exp(a)*exp(b)`.
pub(crate) fn eval_expand_power_exp(e: &Expr, _hints: &Hints) -> Expr {
    let arg = e.arg(0);
    let func = |x: &Expr| call(e.cls(), vec![x.clone()]);
    if arg.is_Add() && arg.is_commutative() == Some(true) {
        return mul(arg.args().iter().map(func).collect());
    } else if arg.is_cls(C::Sum) && arg.is_commutative() == Some(true) {
        not_ported("ExpBase._eval_expand_power_exp of a Sum");
    }
    func(arg)
}

/// The class `log` (`ExpBase.inverse()`) and `exp` (`log.inverse()`).
fn defined(cls: C) -> FunctionClass {
    FunctionClass::Defined(cls)
}

// ---------------------------------------------------------------------------
// exp_polar

/// The head of `exp_polar`.
pub struct ExpPolarHead;

impl Head for ExpPolarHead {
    fn class_id(&self) -> C {
        C::ExpPolar
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        match e.handler_owner(fact) {
            Some("exp_polar._eval_is_extended_real") => {
                (e.arg(0).is_extended_real() == Some(true)).then_some(true)
            }
            _ => exp_base::eval_is(e, fact),
        }
    }

    fn inverse(&self, _e: &Expr, _argindex: usize) -> FunctionClass {
        defined(C::Log)
    }

    /// `exp_polar._eval_evalf(prec)`. Careful! any evalf of polar numbers
    /// is flaky.
    fn eval_evalf(&self, e: &Expr, prec: i64) -> Option<Expr> {
        let i = im(e.arg(0));
        let bad = catch_kind(ErrorKind::TypeError, || {
            crate::exprtools::py_le(&i, &ops::neg(&s::pi())) || py_gt(&i, &s::pi())
        });
        if bad != Some(false) {
            return Some(e.clone()); // cannot evalf for this argument
        }
        let res = crate::functions::eval_evalf_of(&exp(e.arg(0)), prec);
        if py_gt(&i, &s::zero()) {
            let Some(r) = &res else {
                not_ported("exp_polar._eval_evalf: im(None)")
            };
            if crate::exprtools::py_lt(&im(r), &s::zero()) {
                // i ~ pi, but exp(I*i) evaluated to argument slightly bigger than pi
                return Some(re(r));
            }
        }
        res
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        Some(call(e.cls(), vec![conjugate(e.arg(0))]))
    }

    fn eval_transpose(&self, e: &Expr) -> Option<Expr> {
        Some(call(e.cls(), vec![transpose(e.arg(0))]))
    }

    fn eval_adjoint(&self, e: &Expr) -> Option<Expr> {
        Some(call(e.cls(), vec![adjoint(e.arg(0))]))
    }

    fn eval_power(&self, e: &Expr, other: &Expr) -> Option<Expr> {
        Some(call(e.cls(), vec![ops::mul(e.arg(0), other)]))
    }

    /// `exp_polar._eval_Abs()`: Abs is never a polar number.
    fn eval_abs(&self, e: &Expr) -> Option<Expr> {
        Some(exp(&re(e.arg(0))))
    }

    fn as_base_exp(&self, e: &Expr) -> (Expr, Expr) {
        // XXX exp_polar(0) is special!
        if equal_zero(e.arg(0)) {
            return (e.clone(), s::one());
        }
        exp_base::as_base_exp(e)
    }

    fn as_numer_denom(&self, e: &Expr) -> (Expr, Expr) {
        exp_base::as_numer_denom(e)
    }
}

/// `e == 0`.
pub(crate) fn equal_zero(e: &Expr) -> bool {
    e.is_Number() && crate::numbers::py_eq(e, &s::zero())
}

// ---------------------------------------------------------------------------
// exp

/// The head of `exp`.
pub struct ExpHead;

impl Head for ExpHead {
    fn class_id(&self) -> C {
        C::Exp
    }

    fn is_instance(&self, e: &Expr) -> bool {
        is_exp(e)
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        exp_eval(&args[0])
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        match e.handler_owner(fact) {
            Some(o) if o.starts_with("exp.") => exp_eval_is(e, fact),
            _ => exp_base::eval_is(e, fact),
        }
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex == 1 {
            e.clone()
        } else {
            argument_index_error(e, argindex)
        }
    }

    fn inverse(&self, _e: &Expr, _argindex: usize) -> FunctionClass {
        defined(C::Log)
    }

    fn eval_subs(&self, e: &Expr, old: &Expr, new: &Expr) -> Option<Expr> {
        exp_eval_subs(e, old, new)
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        Some(exp(&conjugate(e.arg(0))))
    }

    fn eval_transpose(&self, e: &Expr) -> Option<Expr> {
        Some(exp(&transpose(e.arg(0))))
    }

    fn eval_adjoint(&self, e: &Expr) -> Option<Expr> {
        Some(exp(&adjoint(e.arg(0))))
    }

    fn eval_power(&self, e: &Expr, other: &Expr) -> Option<Expr> {
        exp_base::eval_power(e, other)
    }

    fn as_base_exp(&self, e: &Expr) -> (Expr, Expr) {
        exp_base::as_base_exp(e)
    }

    fn as_numer_denom(&self, e: &Expr) -> (Expr, Expr) {
        exp_base::as_numer_denom(e)
    }

    /// `exp.as_real_imag(deep, **hints)`.
    fn as_real_imag(&self, e: &Expr, deep: bool, hints: &Hints) -> RealImag {
        let (mut re, mut im) = e.arg(0).as_real_imag();
        if deep {
            re = re.expand(deep, hints);
            im = im.expand(deep, hints);
        }
        let (cos, sin) = (cos(&im), sin(&im));
        Some((ops::mul(&exp(&re), &cos), ops::mul(&exp(&re), &sin)))
    }

    crate::series::hooks::series_hooks! {
        taylor_term = |_, n, x, previous| series::exp_taylor_term_after(n, x, previous);
        nseries = |e, x, n, logx, _| series::exp_nseries(e, x, n, logx);
        leading_term = series::exp_leading_term;
    }
}

/// `coeff in (oo, -oo)`.
fn is_real_infinity(e: &Expr) -> bool {
    matches!(e.cls(), C::Infinity | C::NegativeInfinity)
}

/// `Exp1._eval_power_exp_is_pow(arg)`: `E**arg` where `exp` makes powers.
pub(crate) fn eval_power_exp_is_pow(arg: &Expr) -> Option<Expr> {
    let (e, i) = (s::exp1(), s::imaginary_unit());
    if arg.is_cls(C::Infinity) {
        return Some(s::infinity());
    } else if arg.is_cls(C::NegativeInfinity) {
        return Some(s::zero());
    }
    if arg.is_cls(C::Log) {
        return Some(arg.arg(0).clone());
    }
    // don't autoexpand Pow or Mul (see the issue 3351):
    if !arg.is_Add() {
        let ioo = ops::mul(&i, &s::infinity());
        if *arg == ioo || *arg == ops::neg(&ioo) {
            return Some(s::nan());
        }
        let coeff = arg.coeff(&ops::mul(&s::pi(), &i), 1, false);
        if coeff.truthy() {
            let two = Expr::integer(2);
            let shifted = ops::add(&coeff, &s::half());
            if ops::mul(&two, &coeff).is_integer() == Some(true) {
                if coeff.is_even() == Some(true) {
                    return Some(s::one());
                } else if coeff.is_odd() == Some(true) {
                    return Some(s::negative_one());
                } else if shifted.is_even() == Some(true) {
                    return Some(ops::neg(&i));
                } else if shifted.is_odd() == Some(true) {
                    return Some(i);
                }
            } else if coeff.is_Rational() {
                let mut ncoeff = ops::rem(&coeff, &two); // restrict to [0, 2pi)
                if py_gt(&ncoeff, &s::one()) {
                    // restrict to (-pi, pi]
                    ncoeff = ops::sub(&ncoeff, &two);
                }
                if ncoeff != coeff {
                    let arg = ops::mul(&ops::mul(&ncoeff, &s::pi()), &i);
                    return Some(ops::pow(&e, &arg));
                }
            }
        }

        // look for a single log factor
        let (coeff, terms) = arg.as_coeff_Mul(false);

        // but it can't be multiplied by oo
        if is_real_infinity(&coeff) {
            return None;
        }
        let mut coeffs = vec![coeff];
        let mut log_term: Option<Expr> = None;
        for term in terms.mul_args() {
            if term.is_cls(C::Log) {
                if log_term.is_some() {
                    return None;
                }
                log_term = Some(term.arg(0).clone());
            } else if term.is_comparable() {
                coeffs.push(term);
            } else {
                return None;
            }
        }
        return log_term
            .filter(Expr::truthy)
            .map(|l| ops::pow(&l, &mul(coeffs)));
    }
    let (mut out, mut add) = (Vec::new(), Vec::new());
    let mut argchanged = false;
    for a in arg.args() {
        if a.is_cls(C::One) {
            add.push(a.clone());
            continue;
        }
        let newa = ops::pow(&e, a);
        if newa.is_Pow() && newa.arg(0).is_cls(C::Exp1) {
            argchanged |= newa.arg(1) != a;
            add.push(newa.arg(1).clone());
        } else {
            out.push(newa);
        }
    }
    (!out.is_empty() || argchanged).then(|| {
        let rest = crate::power::pow_with(&e, &crate::add::add(add), false);
        ops::mul(&mul(out), &rest)
    })
}

/// `exp.eval(arg)`.
fn exp_eval(arg: &Expr) -> Option<Expr> {
    let two = Expr::integer(2);
    let i = s::imaginary_unit();
    if crate::ctx::exp_is_pow() {
        return Some(pow(&s::exp1(), arg));
    } else if arg.is_Number() {
        if arg.is_cls(C::NaN) {
            return Some(s::nan());
        } else if arg.is_zero() == Some(true) {
            return Some(s::one());
        } else if arg.is_cls(C::One) {
            return Some(s::exp1());
        } else if arg.is_cls(C::Infinity) {
            return Some(s::infinity());
        } else if arg.is_cls(C::NegativeInfinity) {
            return Some(s::zero());
        }
    } else if arg.is_cls(C::ComplexInfinity) {
        return Some(s::nan());
    } else if arg.is_cls(C::Log) {
        return Some(arg.arg(0).clone());
    } else if arg.is_cls(C::AccumulationBounds) {
        return Some(crate::accumbounds::new(&exp(arg.arg(0)), &exp(arg.arg(1))));
    } else if arg.is_Mul() {
        let coeff = as_coefficient(arg, &ops::mul(&s::pi(), &i)).filter(Expr::truthy);
        if let Some(coeff) = coeff {
            if ops::mul(&two, &coeff).is_integer() == Some(true) {
                if coeff.is_even() == Some(true) {
                    return Some(s::one());
                } else if coeff.is_odd() == Some(true) {
                    return Some(s::negative_one());
                } else if ops::add(&coeff, &s::half()).is_even() == Some(true) {
                    return Some(ops::neg(&i));
                } else if ops::add(&coeff, &s::half()).is_odd() == Some(true) {
                    return Some(i);
                }
            } else if coeff.is_Rational() {
                let mut ncoeff = ops::rem(&coeff, &two); // restrict to [0, 2pi)
                if py_gt(&ncoeff, &s::one()) {
                    // restrict to (-pi, pi]
                    ncoeff = ops::sub(&ncoeff, &two);
                }
                if ncoeff != coeff {
                    return Some(exp(&ops::mul(&ops::mul(&ncoeff, &s::pi()), &i)));
                }
            }
        }

        // Warning: code in risch.py will be very sensitive to changes
        // in this (see DifferentialExtension).

        // look for a single log factor

        let (coeff, mut terms) = arg.as_coeff_Mul(false);

        // but it can't be multiplied by oo
        if is_real_infinity(&coeff) {
            if terms.is_number() {
                if coeff.is_cls(C::NegativeInfinity) {
                    terms = ops::neg(&terms);
                }
                if re(&terms).is_zero() == Some(true) && !terms.is_cls(C::Zero) {
                    return Some(s::nan());
                }
                if re(&terms).is_positive() == Some(true) && !im(&terms).is_cls(C::Zero) {
                    return Some(s::complex_infinity());
                }
                if re(&terms).is_negative() == Some(true) {
                    return Some(s::zero());
                }
            }
            return None;
        }

        let mut coeffs = vec![coeff];
        let mut log_term: Option<Expr> = None;
        for term in terms.mul_args() {
            let term_ = crate::simplify::logcombine(&term, false);
            if term_.is_cls(C::Log) {
                if log_term.is_none() {
                    log_term = Some(term_.arg(0).clone());
                } else {
                    return None;
                }
            } else if term.is_comparable() {
                coeffs.push(term);
            } else {
                return None;
            }
        }

        return log_term
            .filter(Expr::truthy)
            .map(|l| ops::pow(&l, &mul(coeffs)));
    } else if arg.is_Add() {
        let mut out = Vec::new();
        let mut add = Vec::new();
        let mut argchanged = false;
        for a in arg.args() {
            if a.is_cls(C::One) {
                add.push(a.clone());
                continue;
            }
            let newa = exp(a);
            if is_exp(&newa) {
                if newa.arg(0) != a {
                    add.push(newa.arg(0).clone());
                    argchanged = true;
                } else {
                    add.push(a.clone());
                }
            } else {
                out.push(newa);
            }
        }
        if !out.is_empty() || argchanged {
            return Some(ops::mul(
                &mul(out),
                &call_with(C::Exp, vec![crate::add::add(add)], Some(false)),
            ));
        }
    }

    if arg.is_zero() == Some(true) {
        return Some(s::one());
    }
    None
}

/// `exp._eval_is_extended_real`, `_eval_is_complex`, `_eval_is_algebraic`,
/// `_eval_is_extended_positive`.
fn exp_eval_is(e: &Expr, fact: Fact) -> Option<bool> {
    let arg = e.arg(0);
    match fact {
        Fact::ExtendedReal => {
            if arg.is_extended_real() == Some(true) {
                return Some(true);
            } else if arg.is_imaginary() == Some(true) {
                let c = ops::mul(&Expr::integer(-2), &s::imaginary_unit());
                return ops::div(&ops::mul(&c, arg), &s::pi()).is_even();
            }
            None
        }
        Fact::Complex => {
            // (a generator: the second is only asked when the first is not True)
            match arg.is_complex() {
                Some(true) => Some(true),
                c => fuzzy_or([c, arg.is_extended_negative()]),
            }
        }
        Fact::Algebraic => {
            let over_pi = ops::div(arg, &s::pi());
            if ops::div(&over_pi, &s::imaginary_unit()).is_rational() == Some(true) {
                return Some(true);
            }
            if fuzzy_not(arg.is_zero()) == Some(true) {
                if arg.is_algebraic() == Some(true) {
                    return Some(false);
                } else if over_pi.is_rational() == Some(true) {
                    return Some(false);
                }
            }
            None
        }
        Fact::ExtendedPositive => {
            if arg.is_extended_real() == Some(true) {
                return Some(!arg.is_cls(C::NegativeInfinity));
            } else if arg.is_imaginary() == Some(true) {
                let c = ops::neg(&s::imaginary_unit());
                return ops::div(&ops::mul(&c, arg), &s::pi()).is_even();
            }
            None
        }
        _ => default_eval_is(e, fact),
    }
}

/// `exp._eval_subs(old, new)`.
fn exp_eval_subs(e: &Expr, old: &Expr, new: &Expr) -> Option<Expr> {
    // keep processing of power-like args centralized in Pow
    let mut old = old.clone();
    if old.is_Pow() {
        // handle (exp(3*log(x))).subs(x**2, z) -> z**(3/2)
        old = exp(&ops::mul(old.arg(1), &log(old.arg(0))));
    } else if old.is_cls(C::Exp1) && new.is_Function() {
        // old = exp (the class): super()._eval_subs(exp, new) calls `new`
        // when it is callable
        if new.is_cls(C::Lambda) {
            not_ported("exp._eval_subs: calling a Lambda");
        }
        return None;
    }
    if is_exp(&old) || old.is_cls(C::Exp1) {
        let f = |a: &Expr| {
            if a.is_Pow() || is_exp(a) {
                let (b, x) = a.as_base_exp();
                pow_with(&b, &x, false)
            } else {
                a.clone()
            }
        };
        return pow_eval_subs(&f(e), &f(&old), new);
    }
    None
}

/// `Pow._eval_subs(p, old, new)` for `p = Pow(b, e, evaluate=False)`, which
/// is always a `Pow`.
fn pow_eval_subs(p: &Expr, old: &Expr, new: &Expr) -> Option<Expr> {
    debug_assert!(p.is_Pow());
    crate::power::eval_subs(p, old, new)
}

/// `exp.taylor_term(n, x, *previous_terms)` with the last previous term.
pub fn exp_taylor_term(n: i64, x: &Expr, previous: Option<&Expr>) -> Expr {
    if n < 0 {
        return s::zero();
    }
    if n == 0 {
        return s::one();
    }
    if let Some(p) = previous {
        return ops::div(&ops::mul(p, x), &Expr::integer(n));
    }
    let factorial = (1..=n).fold(Int::ONE, |f, k| &f * &Int::from(k));
    ops::div(&ops::pow(x, &Expr::integer(n)), &Expr::integer(factorial))
}

/// `exp._eval_rewrite_as_sin(arg)`: `sin(I*arg + pi/2) - I*sin(I*arg)`.
pub(crate) fn exp_rewrite_sin(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let i = s::imaginary_unit();
    let ia = ops::mul(&i, &args[0]);
    let half_pi = ops::div(&s::pi(), &Expr::integer(2));
    Some(ops::sub(
        &sin(&ops::add(&ia, &half_pi)),
        &ops::mul(&i, &sin(&ia)),
    ))
}

/// `exp._eval_rewrite_as_cos(arg)`: `cos(I*arg) + I*cos(I*arg + pi/2)`.
pub(crate) fn exp_rewrite_cos(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let i = s::imaginary_unit();
    let ia = ops::mul(&i, &args[0]);
    let half_pi = ops::div(&s::pi(), &Expr::integer(2));
    Some(ops::add(
        &cos(&ia),
        &ops::mul(&i, &cos(&ops::add(&ia, &half_pi))),
    ))
}

/// `exp._eval_rewrite_as_tanh(arg)`: `(1 + tanh(arg/2))/(1 - tanh(arg/2))`.
pub(crate) fn exp_rewrite_tanh(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let t = call(C::Tanh, vec![ops::div(&args[0], &Expr::integer(2))]);
    Some(ops::div(&ops::add(&s::one(), &t), &ops::sub(&s::one(), &t)))
}

/// `exp._eval_rewrite_as_sqrt(arg)`: `exp(I*pi*r)` by radicals.
pub(crate) fn exp_rewrite_sqrt(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let arg = &args[0];
    if arg.is_Mul() {
        let i = s::imaginary_unit();
        let coeff = arg.coeff(&ops::mul(&s::pi(), &i), 1, false);
        if coeff.truthy() && coeff.is_number() {
            let t = ops::mul(&s::pi(), &coeff);
            let (cosine, sine) = (cos(&t), sin(&t));
            if !cosine.is_cls(C::Cos) && !sine.is_cls(C::Sin) {
                return Some(ops::add(&cosine, &ops::mul(&i, &sine)));
            }
        }
    }
    None
}

/// `exp._eval_rewrite_as_Pow(arg)`: `exp(a*log(b)) -> b**a`.
pub(crate) fn exp_rewrite_pow(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let arg = &args[0];
    if arg.is_Mul()
        && let Some(l) = arg
            .args()
            .iter()
            .find(|a| a.is_cls(C::Log) && a.args().len() == 1)
    {
        return Some(pow(l.arg(0), &arg.coeff(l, 1, false)));
    }
    None
}

/// `match_real_imag(expr)`: `(a, b)` for `expr = a + I*b` with real `a` and
/// `b`, or `None` (SymPy's `(None, None)`) when direct matching is not
/// possible.
pub fn match_real_imag(expr: &Expr) -> Option<(Expr, Expr)> {
    let i = s::imaginary_unit();
    let (r_, i_) = expr.as_independent(&[Pattern::Expr(i.clone())], Some(true));
    if equal_zero(&i_) && r_.is_real() == Some(true) {
        return Some((r_, i_));
    }
    let i_ = as_coefficient(&i_, &i).filter(Expr::truthy)?;
    if i_.is_real() == Some(true) && r_.is_real() == Some(true) {
        return Some((r_, i_));
    }
    None
}

// ---------------------------------------------------------------------------
// log

/// The head of `log`.
pub struct LogHead;

impl Head for LogHead {
    fn class_id(&self) -> C {
        C::Log
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        match args {
            [arg] => log_eval(arg),
            [arg, base] => log_eval_base(arg, base),
            _ => unreachable!("log takes 1 or 2 arguments"),
        }
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        match e.handler_owner(fact) {
            Some(o) if o.starts_with("log.") => log_eval_is(e, fact),
            _ => default_eval_is(e, fact),
        }
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex == 1 {
            ops::div(&s::one(), e.arg(0))
        } else {
            argument_index_error(e, argindex)
        }
    }

    fn inverse(&self, _e: &Expr, _argindex: usize) -> FunctionClass {
        defined(C::Exp)
    }

    /// `log.as_real_imag(deep, **hints)`.
    fn as_real_imag(&self, e: &Expr, deep: bool, hints: &Hints) -> RealImag {
        let mut sarg = e.arg(0).clone();
        if deep {
            sarg = sarg.expand(deep, hints);
        }
        let sarg_abs = abs(&sarg);
        if sarg_abs == sarg {
            return Some((e.clone(), s::zero()));
        }
        let sarg_arg = argument(&sarg);
        if hints.is_set("log") {
            // Expand the log
            let mut hints = hints.clone();
            hints.set("complex", HintValue::Bool(false));
            return Some((log(&sarg_abs).expand(deep, &hints), sarg_arg));
        }
        Some((log(&sarg_abs), sarg_arg))
    }

    crate::series::hooks::series_hooks! {
        taylor_term = |_, n, x, previous| series::log_taylor_term_after(n, x, previous);
        nseries = series::log_nseries;
        leading_term = series::log_leading_term;
    }
}

/// `multiplicity_in_factorial(p, n)` for `n >= 0`: how many times `p`
/// divides `n!`.
fn multiplicity_in_factorial(p: &Int, n: &Int) -> Int {
    if !p.is_positive() {
        raise(
            ErrorKind::ValueError,
            format!("expecting positive integer got {p}"),
        );
    }
    // the largest prime of each multiplicity `v` in p decides
    let factors = crate::ctx::with_nt(|nt| rsympy_ntheory::factorint(nt, p, &Default::default()));
    let in_factorial = |(k, v): (&Int, u64)| {
        // Legendre: (n - sum of n's digits in base k)/(k - 1)
        let (mut rest, mut digits) = (n.clone(), Int::ZERO);
        while !rest.is_zero() {
            let (q, d) = rest.div_mod(k).expect("a prime");
            digits = &digits + &d;
            rest = q;
        }
        let e = (n - &digits).div_exact(&(k - 1));
        e.floor_div(&Int::from(v as i64)).expect("v > 0")
    };
    factors.iter().map(in_factorial).min().unwrap_or_else(|| {
        // p == 1
        raise(ErrorKind::ValueError, "min() iterable argument is empty")
    })
}

/// `multiplicity(p, n)` for SymPy numbers: how many times `p` divides `n`.
/// Anything that is not a Rational is a `ValueError` (`log.eval` and
/// `expand_log` catch it).
pub fn multiplicity(p: &Expr, n: &Expr) -> Int {
    if p.is_Integer()
        && n.is_cls(C::Factorial)
        && n.arg(0).is_Integer()
        && !n.arg(0).p().is_negative()
    {
        return multiplicity_in_factorial(&p.p(), &n.arg(0).p());
    }
    if !p.is_Rational() || !n.is_Rational() {
        raise(
            ErrorKind::ValueError,
            format!("expecting ints or fractions, got {p:?} and {n:?}"),
        );
    }
    crate::mul::rational_multiplicity(p, n)
}

/// `log.eval(arg, base)`.
fn log_eval_base(arg: &Expr, base: &Expr) -> Option<Expr> {
    let is_one = |e: &Expr| e.is_Number() && crate::numbers::py_eq(e, &s::one());
    if is_one(base) {
        return Some(if is_one(arg) {
            s::nan()
        } else {
            s::complex_infinity()
        });
    }
    // handle extraction of powers of the base now
    // or else expand_log in Mul would have to handle this
    let extracted = catch_kind(ErrorKind::ValueError, || {
        let n = multiplicity(base, arg);
        if !n.is_zero() {
            let n = Expr::integer(n);
            let rest = ops::div(arg, &ops::pow(base, &n));
            ops::add(&n, &ops::div(&log(&rest), &log(base)))
        } else {
            ops::div(&log(arg), &log(base))
        }
    });
    if extracted.is_some() {
        return extracted;
    }
    Some(if !base.is_cls(C::Exp1) {
        ops::div(&log(arg), &log(base))
    } else {
        log(arg)
    })
}

/// `log.eval(arg)`.
fn log_eval(arg: &Expr) -> Option<Expr> {
    let i = s::imaginary_unit();
    let pi = s::pi();
    if arg.is_Number() {
        if arg.is_zero() == Some(true) {
            return Some(s::complex_infinity());
        } else if arg.is_cls(C::One) {
            return Some(s::zero());
        } else if arg.is_cls(C::Infinity) || arg.is_cls(C::NegativeInfinity) {
            return Some(s::infinity());
        } else if arg.is_cls(C::NaN) {
            return Some(s::nan());
        } else if arg.is_Rational() && arg.p().is_one() {
            return Some(ops::neg(&log(&Expr::integer(arg.q()))));
        }
    }

    if is_exp(arg) && exp_arg(arg).is_extended_real() == Some(true) {
        return Some(exp_arg(arg).clone());
    } else if is_exp(arg) && exp_arg(arg).is_number() {
        if let Some((r_, mut i_)) = match_real_imag(exp_arg(arg))
            && i_.truthy()
            && i_.is_comparable()
        {
            let two_pi = ops::mul(&Expr::integer(2), &pi);
            i_ = ops::rem(&i_, &two_pi);
            if py_gt(&i_, &pi) {
                i_ = ops::sub(&i_, &two_pi);
            }
            return Some(ops::add(&r_, &expand_mul(&ops::mul(&i_, &i), false)));
        }
    } else if arg.is_cls(C::ExpPolar) {
        return Some(unpolarify(arg.arg(0), false));
    } else if arg.is_cls(C::AccumulationBounds) {
        let (min, max) = (arg.arg(0), arg.arg(1));
        return Some(if min.is_positive() == Some(true) {
            crate::accumbounds::new(&log(min), &log(max))
        } else if min.is_zero() == Some(true) {
            crate::accumbounds::new(&s::negative_infinity(), &log(max))
        } else {
            s::nan()
        });
    }

    if arg.is_number() {
        if arg.is_negative() == Some(true) {
            return Some(ops::add(&ops::mul(&pi, &i), &log(&ops::neg(arg))));
        } else if arg.is_cls(C::ComplexInfinity) {
            return Some(s::complex_infinity());
        } else if arg.is_cls(C::Exp1) {
            return Some(s::one());
        }
    }

    if arg.is_zero() == Some(true) {
        return Some(s::complex_infinity());
    }

    let half_pi_i = |x: &Expr| ops::mul(&ops::mul(x, &i), &s::half());

    // don't autoexpand Pow or Mul (see the issue 3351):
    if !arg.is_Add()
        && let Some(coeff) = as_coefficient(arg, &i)
    {
        if is_real_infinity(&coeff) {
            return Some(s::infinity());
        } else if coeff.is_Rational() {
            return Some(if coeff.is_nonnegative() == Some(true) {
                ops::add(&half_pi_i(&pi), &log(&coeff))
            } else {
                ops::add(&half_pi_i(&ops::neg(&pi)), &log(&ops::neg(&coeff)))
            });
        }
    }

    if arg.is_number() && arg.is_algebraic() == Some(true) {
        // Match arg = coeff*(r_ + i_*I) with coeff>0, r_ and i_ real.
        let deps = [Pattern::Expr(i.clone())];
        let (mut coeff, mut arg_) = arg.as_independent(&deps, Some(false));
        if coeff.is_negative() == Some(true) {
            coeff = ops::neg(&coeff);
            arg_ = ops::neg(&arg_);
        }
        let arg_ = expand_mul(&arg_, false);
        let (r_, i_) = arg_.as_independent(&deps, Some(true));
        let i_ = as_coefficient(&i_, &i);
        if coeff.is_real() == Some(true)
            && let Some(i_) = i_.filter(Expr::truthy)
            && i_.is_real() == Some(true)
            && r_.is_real() == Some(true)
        {
            if r_.is_zero() == Some(true) {
                if i_.is_positive() == Some(true) {
                    return Some(ops::add(&half_pi_i(&pi), &log(&ops::mul(&coeff, &i_))));
                } else if i_.is_negative() == Some(true) {
                    return Some(ops::add(
                        &half_pi_i(&ops::neg(&pi)),
                        &log(&ops::mul(&coeff, &ops::neg(&i_))),
                    ));
                }
            } else {
                // Check for arguments involving rational multiples of pi
                let q = ops::div(&i_, &r_);
                let (angle, negated) = atan_table_angle(&q)?;
                let modulus = trivially_cancelled(&ops::mul(&coeff, &abs(&arg_)), "ratsimp");
                let angle = match (r_.is_positive() == Some(true), negated) {
                    (true, false) => angle,
                    (false, false) => ops::sub(&angle, &pi),
                    (true, true) => ops::neg(&angle),
                    (false, true) => ops::sub(&pi, &angle),
                };
                return Some(ops::add(&log(&modulus), &ops::mul(&i, &angle)));
            }
        }
    }
    None
}

/// `t = q.cancel()` looked up in `_log_atan_table()`, then `(-t).cancel()`:
/// the angle, and whether `-t` was the key.
///
/// `cancel` (polys) keeps the value, so a `q` whose value is not that of a
/// key is in neither; for the others the cancelled form is needed.
fn atan_table_angle(q: &Expr) -> Option<(Expr, bool)> {
    let table = log_atan_table();
    let value = |x: &Expr| {
        let v = crate::evalf::evalf(x, 15);
        v.is_Number()
            .then(|| crate::numbers::number_float(&v).abs())
    };
    let near = value(q).is_none_or(|v| {
        table
            .iter()
            .any(|(k, _)| value(k).is_none_or(|k| (k - v).abs() <= 1e-9))
    });
    if !near {
        return None;
    }
    let t = trivially_cancelled(q, "cancel");
    let t1 = trivially_cancelled(&ops::neg(&t), "cancel");
    let find = |t: &Expr| table.iter().find(|(k, _)| k == t).map(|(_, v)| v.clone());
    if let Some(v) = find(&t) {
        return Some((v, false));
    }
    find(&t1).map(|v| (v, true))
}

/// `e.cancel()` or `ratsimp(e)` where the result is known to be `e`: a
/// Number, or a rational multiple of a product of radicals (each its own
/// polynomial generator).
fn trivially_cancelled(e: &Expr, what: &str) -> Expr {
    let radical = |f: &Expr| {
        f.is_Pow()
            && f.arg(1).is_Rational()
            && f.arg(1).p().is_positive()
            && (f.arg(0).is_Integer() || f.arg(0).is_Add())
            && f.arg(0).is_positive() == Some(true)
    };
    let monomial = |t: &Expr| t.mul_args().iter().all(|f| f.is_Rational() || radical(f));
    if e.is_Number() || monomial(e) || (what == "cancel" && is_integral_sum(e)) {
        return e.clone();
    }
    not_ported(format!("log.eval: {what} (polys) of {e:?}"))
}

/// A sum of integers and integer multiples of square roots, which `cancel`
/// returns unchanged.
fn is_integral_sum(e: &Expr) -> bool {
    e.is_Add()
        && e.args().iter().all(|t| {
            t.mul_args().iter().all(|f| {
                f.is_Integer() || f.is_Pow() && f.arg(0).is_Integer() && f.arg(1).is_cls(C::Half)
            })
        })
}

type Table = std::rc::Rc<Vec<(Expr, Expr)>>;

/// `_log_atan_table()`: first quadrant only.
fn log_atan_table() -> Table {
    thread_local! {
        static TABLE: std::cell::RefCell<Option<Table>> =
            const { std::cell::RefCell::new(None) };
    }
    if let Some(t) = TABLE.with(|t| t.borrow().clone()) {
        return t;
    }
    let int = |n: i64| Expr::integer(n);
    let sqrt = |e: &Expr| pow(e, &s::half());
    let (s2, s3, s5, s10) = (sqrt(&int(2)), sqrt(&int(3)), sqrt(&int(5)), sqrt(&int(10)));
    let add = |a: &Expr, b: &Expr| ops::add(a, b);
    let sub = |a: &Expr, b: &Expr| ops::sub(a, b);
    let mulk = |a: &Expr, b: &Expr| ops::mul(a, b);
    let div = |a: &Expr, b: &Expr| ops::div(a, b);
    let pi = |p: i64, q: i64| ops::mul(&s::pi(), &Expr::rational(p, q));
    let one = s::one();
    let two_s5 = mulk(&int(2), &s5);
    let table = crate::ctx::with_evaluate(true, || {
        vec![
            (s3.clone(), pi(1, 3)),
            (one.clone(), pi(1, 4)),
            (sqrt(&sub(&int(5), &two_s5)), pi(1, 5)),
            (
                div(&mulk(&s2, &sqrt(&sub(&int(5), &s5))), &add(&one, &s5)),
                pi(1, 5),
            ),
            (sqrt(&add(&int(5), &two_s5)), pi(2, 5)),
            (
                div(&mulk(&s2, &sqrt(&add(&s5, &int(5)))), &add(&int(-1), &s5)),
                pi(2, 5),
            ),
            (div(&s3, &int(3)), pi(1, 6)),
            (sub(&s2, &one), pi(1, 8)),
            (
                div(&sqrt(&sub(&int(2), &s2)), &sqrt(&add(&s2, &int(2)))),
                pi(1, 8),
            ),
            (add(&s2, &one), pi(3, 8)),
            (
                div(&sqrt(&add(&s2, &int(2))), &sqrt(&sub(&int(2), &s2))),
                pi(3, 8),
            ),
            (sqrt(&sub(&one, &div(&two_s5, &int(5)))), pi(1, 10)),
            (
                div(
                    &add(&ops::neg(&s2), &s10),
                    &mulk(&int(2), &sqrt(&add(&s5, &int(5)))),
                ),
                pi(1, 10),
            ),
            (sqrt(&add(&one, &div(&two_s5, &int(5)))), pi(3, 10)),
            (
                div(&add(&s2, &s10), &mulk(&int(2), &sqrt(&sub(&int(5), &s5)))),
                pi(3, 10),
            ),
            (sub(&int(2), &s3), pi(1, 12)),
            (div(&add(&int(-1), &s3), &add(&one, &s3)), pi(1, 12)),
            (add(&int(2), &s3), pi(5, 12)),
            (div(&add(&one, &s3), &add(&int(-1), &s3)), pi(5, 12)),
        ]
    });
    let table = std::rc::Rc::new(table);
    TABLE.with(|t| *t.borrow_mut() = Some(table.clone()));
    table
}

/// `log.taylor_term(n, x)` (of `log(1+x)`), without previous terms.
pub fn log_taylor_term(n: i64, x: &Expr) -> Expr {
    if n < 0 {
        return s::zero();
    }
    if n == 0 {
        return x.clone();
    }
    let next = Expr::integer(n + 1);
    let sign = Expr::integer(1 - 2 * (n % 2));
    ops::div(&ops::mul(&sign, &ops::pow(x, &next)), &next)
}

/// `log._eval_expand_log(deep=True, **hints)`.
pub(crate) fn eval_expand_log(e: &Expr, hints: &Hints) -> Expr {
    let force = hints.is_set("force");
    let factor = hints.is_set("factor");
    if e.args().len() == 2 {
        return expand_log(&call(C::Log, e.args().to_vec()), true, force, false);
    }
    // a = self.func(x), expanded further if it is still a log
    let expand_factor = |x: &Expr| {
        let a = log(x);
        if a.is_cls(C::Log) {
            eval_expand_log(&a, hints)
        } else {
            a
        }
    };
    let mut arg = e.arg(0).clone();
    if arg.is_Integer() {
        // remove perfect powers
        let mut logarg = None;
        let mut coeff = s::one();
        if let Some((b, k)) = crate::ctx::with_nt(|nt| rsympy_ntheory::perfect_power(nt, &arg.p()))
        {
            arg = Expr::integer(b);
            coeff = Expr::integer(Int::from(k));
            logarg = Some(log(&arg));
        }
        // expand as product of its prime factors if factor=True
        if factor {
            let p = crate::ctx::with_nt(|nt| {
                rsympy_ntheory::factorint(nt, &arg.p(), &rsympy_ntheory::FactorOpts::default())
            });
            if p.iter().all(|(k, _)| *k != arg.p()) {
                let mut sum = s::zero();
                for (val, n) in p.iter() {
                    let t = ops::mul(
                        &Expr::integer(Int::from(n)),
                        &log(&Expr::integer(val.clone())),
                    );
                    sum = ops::add(&sum, &t);
                }
                logarg = Some(sum);
            }
        }
        if let Some(l) = logarg {
            return ops::mul(&coeff, &l);
        }
    } else if arg.is_Rational() {
        return ops::sub(&log(&Expr::integer(arg.p())), &log(&Expr::integer(arg.q())));
    } else if arg.is_Mul() {
        let mut expr = Vec::new();
        let mut nonpos = Vec::new();
        for x in arg.args() {
            if force || x.is_positive() == Some(true) || x.is_polar() == Some(true) {
                expr.push(expand_factor(x));
            } else if x.is_negative() == Some(true) {
                expr.push(log(&ops::neg(x)));
                nonpos.push(s::negative_one());
            } else {
                nonpos.push(x.clone());
            }
        }
        return ops::add(&crate::add::add(expr), &log(&mul(nonpos)));
    } else if arg.is_Pow() || is_exp(&arg) {
        // (arg.base is E for an exp)
        let b = if arg.is_Pow() {
            arg.arg(0).clone()
        } else {
            s::exp1()
        };
        let x = exp_arg(&arg);
        let one = s::one();
        if force
            || (x.is_extended_real() == Some(true)
                && (b.is_positive() == Some(true)
                    || (ops::add(x, &one).is_positive() == Some(true)
                        && ops::sub(x, &one).is_nonpositive() == Some(true))))
            || b.is_polar() == Some(true)
        {
            let a = log(&b);
            let x = unpolarify(x, false);
            return ops::mul(
                &x,
                &if a.is_cls(C::Log) {
                    eval_expand_log(&a, hints)
                } else {
                    a
                },
            );
        }
    } else if arg.is_cls(C::Product) {
        not_ported("log._eval_expand_log of a Product");
    }

    log(&arg)
}

/// The `_eval_is_*` handlers of `log`.
fn log_eval_is(e: &Expr, fact: Fact) -> Option<bool> {
    let arg = e.arg(0);
    let minus_one = || ops::sub(arg, &s::one());
    match fact {
        Fact::Rational => {
            let v = call(C::Log, e.args().to_vec());
            if v.is_cls(C::Log) {
                if minus_one().is_zero() == Some(true) {
                    return Some(true);
                }
                if v.arg(0).is_rational() == Some(true)
                    && fuzzy_not(minus_one().is_zero()) == Some(true)
                {
                    return Some(false);
                }
                None
            } else {
                v.is_rational()
            }
        }
        Fact::Algebraic => {
            let v = call(C::Log, e.args().to_vec());
            if v.is_cls(C::Log) {
                if minus_one().is_zero() == Some(true) {
                    return Some(true);
                } else if fuzzy_not(minus_one().is_zero()) == Some(true)
                    && arg.is_algebraic() == Some(true)
                {
                    return Some(false);
                }
                None
            } else {
                v.is_algebraic()
            }
        }
        Fact::ExtendedReal => arg.is_extended_positive(),
        Fact::Complex => fuzzy_and([arg.is_complex(), fuzzy_not(arg.is_zero())]),
        Fact::Finite => {
            if arg.is_zero() == Some(true) {
                return Some(false);
            }
            arg.is_finite()
        }
        Fact::ExtendedPositive => minus_one().is_extended_positive(),
        Fact::Zero => minus_one().is_zero(),
        Fact::ExtendedNonnegative => minus_one().is_extended_nonnegative(),
        _ => default_eval_is(e, fact),
    }
}

// ---------------------------------------------------------------------------
// LambertW

/// The head of `LambertW`.
pub struct LambertWHead;

impl Head for LambertWHead {
    fn class_id(&self) -> C {
        C::LambertW
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        lambertw_eval(&args[0], args.get(1))
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        match e.handler_owner(fact) {
            Some(o) if o.starts_with("LambertW.") => lambertw_eval_is(e, fact),
            _ => default_eval_is(e, fact),
        }
    }

    /// `LambertW.fdiff(argindex)`: `W/(x*(1 + W))`.
    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex == 1 {
            let w = call(C::LambertW, e.args().to_vec());
            return ops::div(&w, &ops::mul(e.arg(0), &ops::add(&s::one(), &w)));
        }
        argument_index_error(e, argindex)
    }

    fn eval_evalf(&self, e: &Expr, prec: i64) -> Option<Expr> {
        default_eval_evalf(self, e, prec)
    }

    crate::series::hooks::series_hooks! {
        nseries = |e, x, n, logx, _| series::lambertw_nseries(e, x, n, logx);
        leading_term = |e, x, _, _| series::lambertw_leading_term(e, x);
    }
}

/// `LambertW.eval(x, k)`.
fn lambertw_eval(x: &Expr, k: Option<&Expr>) -> Option<Expr> {
    let k = match k {
        Some(k) if equal_zero(k) => return Some(call(C::LambertW, vec![x.clone()])),
        Some(k) => k.clone(),
        None => s::zero(),
    };
    let int = |n: i64| Expr::integer(n);
    let inv_e = || ops::div(&s::negative_one(), &s::exp1());
    let minus_half_pi = || ops::div(&ops::neg(&s::pi()), &int(2));

    if k.is_zero() == Some(true) {
        if x.is_zero() == Some(true) {
            return Some(s::zero());
        }
        if x.is_cls(C::Exp1) {
            return Some(s::one());
        }
        if *x == inv_e() {
            return Some(s::negative_one());
        }
        let log2 = log(&int(2));
        if *x == ops::div(&ops::neg(&log2), &int(2)) {
            return Some(ops::neg(&log2));
        }
        if *x == ops::mul(&int(2), &log2) {
            return Some(log2);
        }
        if *x == minus_half_pi() {
            return Some(ops::div(&ops::mul(&s::imaginary_unit(), &s::pi()), &int(2)));
        }
        if *x == exp(&ops::add(&s::one(), &s::exp1())) {
            return Some(s::exp1());
        }
        if x.is_cls(C::Infinity) {
            return Some(s::infinity());
        }
    }

    if fuzzy_not(k.is_zero()) == Some(true) && x.is_zero() == Some(true) {
        return Some(s::negative_infinity());
    }
    if k.is_cls(C::NegativeOne) {
        if *x == minus_half_pi() {
            let mi = ops::neg(&s::imaginary_unit());
            return Some(ops::div(&ops::mul(&mi, &s::pi()), &int(2)));
        } else if *x == inv_e() {
            return Some(s::negative_one());
        } else if *x == ops::mul(&int(-2), &exp(&int(-2))) {
            return Some(int(-2));
        }
    }
    None
}

/// `LambertW._eval_is_extended_real`, `_eval_is_finite`,
/// `_eval_is_algebraic`, `_eval_is_zero`.
fn lambertw_eval_is(e: &Expr, fact: Fact) -> Option<bool> {
    let x = e.arg(0);
    match fact {
        Fact::ExtendedReal => {
            let k = e.args().get(1).cloned().unwrap_or_else(s::zero);
            let shifted = || ops::add(x, &ops::div(&s::one(), &s::exp1()));
            let k1 = || ops::add(&k, &s::one());
            if k.is_zero() == Some(true) {
                if shifted().is_positive() == Some(true) {
                    return Some(true);
                } else if shifted().is_nonpositive() == Some(true) {
                    return Some(false);
                }
            } else if k1().is_zero() == Some(true) {
                if x.is_negative() == Some(true) && shifted().is_positive() == Some(true) {
                    return Some(true);
                } else if x.is_nonpositive() == Some(true)
                    || shifted().is_nonnegative() == Some(true)
                {
                    return Some(false);
                }
            } else if fuzzy_not(k.is_zero()) == Some(true)
                && fuzzy_not(k1().is_zero()) == Some(true)
                && x.is_extended_real() == Some(true)
            {
                return Some(false);
            }
            None
        }
        Fact::Finite => x.is_finite(),
        Fact::Algebraic => {
            let v = call(C::LambertW, e.args().to_vec());
            if v.is_cls(C::LambertW) {
                if fuzzy_not(x.is_zero()) == Some(true) && x.is_algebraic() == Some(true) {
                    return Some(false);
                }
                None
            } else {
                v.is_algebraic()
            }
        }
        Fact::Zero => {
            if e.args().len() == 1 {
                x.is_zero()
            } else {
                fuzzy_and([x.is_zero(), e.arg(1).is_zero()])
            }
        }
        _ => default_eval_is(e, fact),
    }
}
