//! `ReciprocalHyperbolicFunction`, `csch` and `sech`.

use super::{
    CoshHead, SinhHead, cosh, coth, one_arg, real_or_signed, series, sinh, tanh, yes,
};
use crate::complexparts::RealImag;
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::functions::exponential::argument_index_error;
use crate::functions::{
    Head, Hints, conjugate, default_eval_is, eval_expand_of, eval_rewrite_as_of,
};
use crate::generated::ClassId as C;
use crate::generated_function::FUNCTION_INFO;
use crate::numbers::s;
use crate::ops;

/// `1/e`.
fn inv(e: &Expr) -> Expr {
    ops::div(&s::one(), e)
}

/// `self._reciprocal_of(arg)`.
fn reciprocal_of(cls: C, arg: &Expr) -> Expr {
    match cls {
        C::Csch => sinh(arg),
        _ => cosh(arg),
    }
}

/// `ReciprocalHyperbolicFunction.eval(arg)` of `csch` (`_is_odd`) and
/// `sech` (`_is_even`).
fn eval(cls: C, arg: &Expr) -> Option<Expr> {
    if arg.could_extract_minus_sign() {
        let e = one_arg(cls, &ops::neg(arg));
        return Some(if cls == C::Sech { e } else { ops::neg(&e) });
    }
    let (t, inverse) = match cls {
        C::Csch => (SinhHead.eval(std::slice::from_ref(arg)), C::Acsch),
        _ => (CoshHead.eval(std::slice::from_ref(arg)), C::Asech),
    };
    // hasattr(arg, 'inverse') and arg.inverse() == cls
    if arg.is_cls(inverse) {
        return Some(arg.arg(0).clone());
    }
    t.map(|t| inv(&t))
}

/// The assumption handlers `ReciprocalHyperbolicFunction` defines, and the
/// inherited ones.
fn eval_is(e: &Expr, fact: Fact) -> Option<bool> {
    let o = || reciprocal_of(e.cls(), e.arg(0));
    match e.handler_owner(fact) {
        Some("ReciprocalHyperbolicFunction._eval_is_extended_real") => o().is_extended_real(),
        Some("ReciprocalHyperbolicFunction._eval_is_finite") => inv(&o()).is_finite(),
        _ => default_eval_is(e, fact),
    }
}

/// `ReciprocalHyperbolicFunction.as_real_imag(deep, **hints)`.
fn as_real_imag(e: &Expr, deep: bool, hints: &Hints) -> RealImag {
    inv(&reciprocal_of(e.cls(), e.arg(0))).as_real_imag_with(deep, hints)
}

/// `self._reciprocal_of(self.args[0])` turned out to be a class without
/// the method `_call_reciprocal` wants.
fn no_method(o: &Expr, method: &str) -> ! {
    raise(
        ErrorKind::AttributeError,
        format!("'{}' object has no attribute '{method}'", o.class_name()),
    )
}

/// `ReciprocalHyperbolicFunction._eval_expand_trig(**hints)`.
pub(super) fn expand_trig(e: &Expr, hints: &Hints) -> Expr {
    let o = reciprocal_of(e.cls(), e.arg(0));
    match eval_expand_of(&o, "trig", hints) {
        Some(t) => inv(&t),
        None => no_method(&o, "_eval_expand_trig"),
    }
}

/// `self._rewrite_reciprocal("_eval_rewrite_as_" + target, arg)`: `None`
/// when the reciprocal's rewrite returns it unmodified.
pub(super) fn rewrite(e: &Expr, target: &str, arg: &Expr) -> Option<Expr> {
    let o = reciprocal_of(e.cls(), e.arg(0));
    if o.is_Pow()
        && FUNCTION_INFO[C::Pow as usize]
            .rewrites
            .iter()
            .any(|(t, _)| *t == target)
    {
        // cosh(asinh(x)) = sqrt(x**2 + 1)
        raise(
            ErrorKind::TypeError,
            format!("Pow._eval_rewrite_as_{target}() missing 1 required positional argument"),
        );
    }
    let args = std::slice::from_ref(arg);
    let t = eval_rewrite_as_of(&o, target, args, &Hints::default())
        .unwrap_or_else(|| no_method(&o, &format!("_eval_rewrite_as_{target}")))?;
    (t != reciprocal_of(e.cls(), arg)).then(|| inv(&t))
}

/// The head of `csch`.
pub struct CschHead;

impl Head for CschHead {
    fn class_id(&self) -> C {
        C::Csch
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        eval(C::Csch, &args[0])
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex == 1 {
            let x = e.arg(0);
            ops::mul(&ops::neg(&coth(x)), &one_arg(C::Csch, x))
        } else {
            argument_index_error(e, argindex)
        }
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        match e.handler_owner(fact) {
            Some(o) if o.starts_with("csch.") => real_or_signed(e.arg(0), fact),
            _ => eval_is(e, fact),
        }
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        Some(one_arg(C::Csch, &conjugate(e.arg(0))))
    }

    fn as_real_imag(&self, e: &Expr, deep: bool, hints: &Hints) -> RealImag {
        as_real_imag(e, deep, hints)
    }

    crate::series::hooks::series_hooks! {
        taylor_term = series::taylor_term;
        leading_term = series::leading_term;
    }
}

/// The head of `sech`.
pub struct SechHead;

impl Head for SechHead {
    fn class_id(&self) -> C {
        C::Sech
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        eval(C::Sech, &args[0])
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex == 1 {
            let x = e.arg(0);
            ops::mul(&ops::neg(&tanh(x)), &one_arg(C::Sech, x))
        } else {
            argument_index_error(e, argindex)
        }
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        match e.handler_owner(fact) {
            Some("sech._eval_is_positive") => yes(e.arg(0).is_extended_real()).then_some(true),
            _ => eval_is(e, fact),
        }
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        Some(one_arg(C::Sech, &conjugate(e.arg(0))))
    }

    fn as_real_imag(&self, e: &Expr, deep: bool, hints: &Hints) -> RealImag {
        as_real_imag(e, deep, hints)
    }

    crate::series::hooks::series_hooks! {
        taylor_term = series::taylor_term;
        leading_term = series::leading_term;
    }
}
