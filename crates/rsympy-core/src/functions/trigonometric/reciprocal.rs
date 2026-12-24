//! `sec` and `csc` (`ReciprocalTrigonometricFunction`), and `sinc`.

use rsympy_num::Int;

use super::*;
use crate::assume::fuzzy_and;
use crate::error::{ErrorKind, raise};
use crate::functions::{eval_expand_of, eval_rewrite_as_of};

/// The head of `sec` or `csc`.
pub struct ReciprocalHead(pub C);

/// `cls._reciprocal_of(arg)`: `cos` for `sec`, `sin` for `csc`.
fn reciprocal_of(cls: C, arg: &Expr) -> Expr {
    if cls == C::Sec { cos(arg) } else { sin(arg) }
}

/// `getattr(o, name)` of an object without that attribute.
fn no_attribute(o: &Expr, name: &str) -> ! {
    raise(
        ErrorKind::AttributeError,
        format!("'{}' object has no attribute '{name}'", o.class_name()),
    )
}

impl Head for ReciprocalHead {
    fn class_id(&self) -> C {
        self.0
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        reciprocal_eval(self.0, &args[0])
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        let x = e.arg(0);
        if argindex != 1 {
            argument_index_error(e, argindex)
        } else if self.0 == C::Sec {
            tan(x) * sec(x)
        } else {
            -cot(x) * csc(x)
        }
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        let x = e.arg(0);
        match e.handler_owner(fact) {
            Some("ReciprocalTrigonometricFunction._eval_is_extended_real") => {
                // self._reciprocal_of(self.args[0])._eval_is_extended_real()
                let o = reciprocal_of(self.0, x);
                if o.handler_owner(fact).is_none() {
                    no_attribute(&o, "_eval_is_extended_real");
                }
                crate::assume::handler(&o, fact)
            }
            Some("ReciprocalTrigonometricFunction._eval_is_finite") => {
                (s::one() / reciprocal_of(self.0, x)).is_finite()
            }
            Some("sec._eval_is_complex") => (yes(x.is_complex())
                && (x / s::pi() - s::half()).is_integer() == Some(false))
            .then_some(true),
            Some("csc._eval_is_complex") => {
                (yes(x.is_real()) && (x / s::pi()).is_integer() == Some(false)).then_some(true)
            }
            _ => trig_eval_is(e, fact),
        }
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        Some(one_arg(self.0, &conjugate(e.arg(0))))
    }

    fn as_real_imag(&self, e: &Expr, deep: bool, hints: &Hints) -> RealImag {
        (s::one() / reciprocal_of(self.0, e.arg(0))).as_real_imag_with(deep, hints)
    }

    crate::series::hooks::series_hooks! {
        taylor_term = series::taylor_term;
        nseries = series::nseries;
        leading_term = series::leading_term;
    }
}

/// `ReciprocalTrigonometricFunction.eval(arg)`.
fn reciprocal_eval(cls: C, arg: &Expr) -> Option<Expr> {
    let is_even = cls == C::Sec;
    let func = |x: &Expr| one_arg(cls, x);
    if arg.could_extract_minus_sign() {
        return Some(if is_even { func(&-arg) } else { -func(&-arg) });
    }

    if let Some(pi_coeff) = pi_coeff(arg)
        && !yes((int(2) * &pi_coeff).is_integer())
        && pi_coeff.is_Rational()
    {
        let two = Int::small(2);
        let q = pi_coeff.q();
        let p = pi_coeff.p().py_mod(&(&q * &two)).expect("q > 0");
        if p > q {
            return Some(-func(&((&pi_coeff - 1) * s::pi())));
        }
        if &p * &two > q {
            let v = func(&((s::one() - &pi_coeff) * s::pi()));
            return Some(if is_even { -v } else { v });
        }
    }

    // hasattr(arg, 'inverse') and arg.inverse() == cls
    if arg.is_cls(if is_even { C::Asec } else { C::Acsc }) {
        return Some(arg.arg(0).clone());
    }

    let t = if is_even {
        cos_eval(arg)
    } else {
        sin_eval(arg)
    }?;
    let minus_t = -&t;
    let either = |c: C| t.is_cls(c) || minus_t.is_cls(c);
    let inv = s::one() / &t;
    Some(if either(C::Cos) {
        inv.rewrite("sec")
    } else if either(C::Sin) {
        inv.rewrite("csc")
    } else {
        inv
    })
}

/// `ReciprocalTrigonometricFunction._rewrite_reciprocal(method_name, arg)`.
pub(super) fn rewrite_reciprocal(e: &Expr, target: &str, arg: &Expr) -> Option<Expr> {
    // Special handling for rewrite functions. If reciprocal rewrite returns
    // unmodified expression, then return None
    let o = reciprocal_of(e.cls(), e.arg(0));
    if o.is_Pow() && matches!(target, "exp" | "sqrt") {
        raise(
            ErrorKind::TypeError,
            format!("Pow._eval_rewrite_as_{target}() missing 1 required positional argument"),
        );
    }
    let t = eval_rewrite_as_of(&o, target, std::slice::from_ref(arg), &Hints::default())
        .unwrap_or_else(|| no_attribute(&o, &format!("_eval_rewrite_as_{target}")))?;
    (t != reciprocal_of(e.cls(), arg)).then(|| s::one() / t)
}

/// `ReciprocalTrigonometricFunction._eval_expand_trig(**hints)`.
pub(super) fn expand_trig(e: &Expr, hints: &Hints) -> Expr {
    let o = reciprocal_of(e.cls(), e.arg(0));
    let t =
        eval_expand_of(&o, "trig", hints).unwrap_or_else(|| no_attribute(&o, "_eval_expand_trig"));
    s::one() / t
}

// ---------------------------------------------------------------------------
// sinc

/// The head of `sinc`.
pub struct SincHead;

impl Head for SincHead {
    fn class_id(&self) -> C {
        C::Sinc
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        sinc_eval(&args[0])
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        let x = e.arg(0);
        if argindex == 1 {
            cos(x) / x - sin(x) / sq(x)
        } else {
            argument_index_error(e, argindex)
        }
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        if !e
            .handler_owner(fact)
            .is_some_and(|o| o.starts_with("sinc._eval_is_"))
        {
            return default_eval_is(e, fact);
        }
        let x = e.arg(0);
        match fact {
            Fact::Zero => {
                if yes(x.is_infinite()) {
                    return Some(true);
                }
                let (rest, pi_mult) = peeloff_pi(x);
                if yes(rest.is_zero()) {
                    return fuzzy_and([pi_mult.is_integer(), pi_mult.is_nonzero()]);
                }
                (rest.is_Number() && yes(pi_mult.is_integer())).then_some(false)
            }
            // _eval_is_finite = _eval_is_real
            Fact::Real | Fact::Finite => {
                (yes(x.is_extended_real()) || yes(x.is_imaginary())).then_some(true)
            }
            _ => default_eval_is(e, fact),
        }
    }

    crate::series::hooks::series_hooks! {
        nseries = series::nseries;
    }
}

/// `sinc.eval(arg)`.
fn sinc_eval(arg: &Expr) -> Option<Expr> {
    if yes(arg.is_zero()) {
        return Some(s::one());
    }
    if arg.is_cls(C::Infinity) || arg.is_cls(C::NegativeInfinity) {
        return Some(s::zero());
    } else if arg.is_cls(C::NaN) {
        return Some(s::nan());
    }

    if arg.is_cls(C::ComplexInfinity) {
        return Some(s::nan());
    }

    if arg.could_extract_minus_sign() {
        return Some(one_arg(C::Sinc, &-arg));
    }

    let pi_coeff = pi_coeff(arg)?;
    if yes(pi_coeff.is_integer()) {
        if yes(fuzzy_not(arg.is_zero())) {
            return Some(s::zero());
        }
    } else if yes((int(2) * &pi_coeff).is_integer()) {
        return Some(s::negative_one().pow(&(pi_coeff - s::half())) / arg);
    }
    None
}
