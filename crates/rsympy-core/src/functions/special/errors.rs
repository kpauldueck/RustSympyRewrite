//! `sympy.functions.special.error_functions`.

mod series;

use super::hyper::{hyper, meijerg};
use super::*;
use crate::assume::fuzzy_or;
use crate::facts::Fact;
use crate::functions::factorials::{factorial, minus_one_to};
use crate::functions::{FunctionClass, Head, conjugate, cos, default_eval_is, exp, log, sin};
use crate::ops;

fn sinc(x: &Expr) -> Expr {
    call(C::Sinc, vec![x.clone()])
}

/// `E1(z)`: `expint(1, z)`.
pub fn e1(z: &Expr) -> Expr {
    expint(&s::one(), z)
}

constructors! {
    /// `erf(x)`.
    erf(x) => Erf;
    /// `erfc(x)`.
    erfc(x) => Erfc;
    /// `erfi(x)`.
    erfi(x) => Erfi;
    /// `erf2(x, y)`.
    erf2(x, y) => Erf2;
    /// `erfinv(x)`.
    erfinv(x) => Erfinv;
    /// `erfcinv(x)`.
    erfcinv(x) => Erfcinv;
    /// `erf2inv(x, y)`.
    erf2inv(x, y) => Erf2inv;
    /// `Ei(x)`.
    ei(x) => Ei;
    /// `expint(nu, z)`.
    expint(nu, z) => Expint;
    /// `li(x)`.
    li(x) => Li;
    /// `Li(x)`.
    li_offset(x) => LiOffset;
    /// `Si(x)`.
    si(x) => Si;
    /// `Ci(x)`.
    ci(x) => Ci;
    /// `Shi(x)`.
    shi(x) => Shi;
    /// `Chi(x)`.
    chi(x) => Chi;
    /// `fresnels(x)`.
    fresnels(x) => Fresnels;
    /// `fresnelc(x)`.
    fresnelc(x) => Fresnelc;
    /// `_erfs(x)`.
    erfs(x) => Erfs;
    /// `_eis(x)`.
    eis(x) => Eis;
}

/// The heads of this module's classes.
pub(super) fn head(cls: C) -> Option<&'static dyn Head> {
    Some(match cls {
        C::Erf => &ErfHead,
        C::Erfc => &ErfcHead,
        C::Erfi => &ErfiHead,
        C::Erf2 => &Erf2Head,
        C::Erfinv => &ErfinvHead,
        C::Erfcinv => &ErfcinvHead,
        C::Erf2inv => &Erf2invHead,
        C::Ei => &EiHead,
        C::Expint => &ExpintHead,
        C::Li => &LiHead,
        C::LiOffset => &LiOffsetHead,
        C::Si => &SiHead,
        C::Ci => &CiHead,
        C::Shi => &ShiHead,
        C::Chi => &ChiHead,
        C::Fresnels => &FresnelsHead,
        C::Fresnelc => &FresnelcHead,
        C::Erfs => &ErfsHead,
        C::Eis => &EisHead,
        _ => return None,
    })
}

// ---------------------------------------------------------------------------
// TrigonometricIntegral

/// `cls._trigfunc(x)`.
fn trigfunc(cls: C, x: &Expr) -> Expr {
    let f = match cls {
        C::Si | C::Fresnels => C::Sin,
        C::Ci | C::Fresnelc => C::Cos,
        C::Shi => C::Sinh,
        _ => C::Cosh,
    };
    call(f, vec![x.clone()])
}

/// The class methods a `TrigonometricIntegral` defines.
struct Limits {
    atzero: fn() -> Expr,
    atinf: fn() -> Expr,
    atneginf: fn() -> Expr,
    minusfactor: fn(&Expr) -> Expr,
    ifactor: fn(&Expr, &Expr) -> Expr,
}

/// `TrigonometricIntegral.eval(z)`.
fn trigonometric_integral_eval(cls: C, l: &Limits, z: &Expr) -> Option<Expr> {
    if z.is_cls(C::Zero) {
        return Some((l.atzero)());
    } else if z.is_cls(C::Infinity) {
        return Some((l.atinf)());
    } else if z.is_cls(C::NegativeInfinity) {
        return Some((l.atneginf)());
    }

    if yes(z.is_zero()) {
        return Some((l.atzero)());
    }

    let at_zero = trigfunc(cls, &s::zero());
    let odd = !at_zero.truthy();
    let factor = |c: Expr| z.extract_multiplicatively(&c);
    if let Some(nz) = factor(polar_lift(&i())).or_else(|| odd.then(|| factor(i())).flatten()) {
        return Some((l.ifactor)(&nz, &s::one()));
    }
    if let Some(nz) = factor(polar_lift(&-i())) {
        return Some((l.ifactor)(&nz, &s::negative_one()));
    }

    let minus = factor(polar_lift(&s::negative_one()));
    if let Some(nz) = minus.or_else(|| odd.then(|| factor(s::negative_one())).flatten()) {
        return Some((l.minusfactor)(&nz));
    }

    let (nz, n) = z.extract_branch_factor();
    if n.is_cls(C::Zero) && py_eq(&nz, z) {
        return None;
    }
    Some(int(2) * pi() * i() * n * at_zero + call(cls, vec![nz]))
}

/// `TrigonometricIntegral.fdiff(argindex)`.
fn trigonometric_integral_fdiff(e: &Expr, argindex: usize) -> Expr {
    let arg = unpol(e.arg(0));
    if argindex != 1 {
        argument_index_error(e, argindex);
    }
    trigfunc(e.cls(), &arg) / arg
}

/// `self._eval_rewrite_as_expint(z)` of a `TrigonometricIntegral`.
fn as_expint(e: &Expr, args: &[Expr], h: &Hints) -> Option<Expr> {
    match e.cls() {
        C::Si => si_rewrite_expint(e, args, h),
        C::Ci => ci_rewrite_expint(e, args, h),
        C::Shi => shi_rewrite_expint(e, args, h),
        _ => chi_rewrite_expint(e, args, h),
    }
}

/// `TrigonometricIntegral._eval_rewrite_as_Ei`.
fn trigonometric_integral_rewrite_ei(e: &Expr, args: &[Expr], h: &Hints) -> Option<Expr> {
    Some(as_expint(e, args, h)?.rewrite("Ei"))
}

/// `TrigonometricIntegral._eval_rewrite_as_uppergamma`.
fn trigonometric_integral_rewrite_uppergamma(e: &Expr, args: &[Expr], h: &Hints) -> Option<Expr> {
    Some(as_expint(e, args, h)?.rewrite("uppergamma"))
}

// ---------------------------------------------------------------------------
// FresnelIntegral

/// `FresnelIntegral.eval(z)`.
fn fresnel_eval(cls: C, z: &Expr) -> Option<Expr> {
    // Values at positive infinities signs
    // if any were extracted automatically
    if z.is_cls(C::Infinity) {
        return Some(s::half());
    }
    // Value at zero
    if yes(z.is_zero()) {
        return Some(s::zero());
    }

    // Try to pull out factors of -1 and I
    let mut prefact = s::one();
    let mut newarg = z.clone();
    let mut changed = false;

    if let Some(nz) = newarg.extract_multiplicatively(&s::negative_one()) {
        prefact = -prefact;
        newarg = nz;
        changed = true;
    }
    if let Some(nz) = newarg.extract_multiplicatively(&i()) {
        // cls._sign
        let sign = int(if cls == C::Fresnels { -1 } else { 1 });
        prefact = sign * i() * prefact;
        newarg = nz;
        changed = true;
    }
    changed.then(|| prefact * call(cls, vec![newarg]))
}

/// `FresnelIntegral.fdiff(argindex)`.
fn fresnel_fdiff(e: &Expr, argindex: usize) -> Expr {
    if argindex != 1 {
        argument_index_error(e, argindex);
    }
    trigfunc(e.cls(), &(s::half() * pi() * e.arg(0).powi(2)))
}

/// `FresnelIntegral`'s facts.
fn fresnel_eval_is(e: &Expr, fact: Fact) -> Option<bool> {
    match e.handler_owner(fact) {
        Some("FresnelIntegral._eval_is_extended_real") => e.arg(0).is_extended_real(),
        Some("FresnelIntegral._eval_is_zero") => e.arg(0).is_zero(),
        _ => default_eval_is(e, fact),
    }
}

/// `erf._eval_rewrite_as_tractable(z, limitvar)`.
fn erf_rewrite_tractable(_e: &Expr, args: &[Expr], h: &Hints) -> Option<Expr> {
    let z = &args[0];
    if let Some(HintValue::Expr(limitvar)) = h.get("limitvar") {
        let lim = crate::limit::compute_limit(z, limitvar, &s::infinity(), "+");
        if lim.is_cls(C::NegativeInfinity) {
            return Some(s::negative_one() + erfs(&-z) * exp(&-z.powi(2)));
        }
    }
    Some(s::one() - erfs(z) * exp(&-z.powi(2)))
}

/// `erfc._eval_rewrite_as_tractable` (and `erfi`'s):
/// `self.rewrite(erf).rewrite('tractable', deep=True, limitvar=limitvar)`.
fn via_erf_rewrite_tractable(e: &Expr, _args: &[Expr], h: &Hints) -> Option<Expr> {
    let mut hints = Hints::default();
    if let Some(v) = h.get("limitvar") {
        hints.set("limitvar", v.clone());
    }
    let e = e.rewrite("erf");
    Some(crate::rewrite::rewrite(&e, &[], "tractable", true, &hints))
}

/// `li._eval_rewrite_as_tractable`.
fn li_rewrite_tractable(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    Some(z * eis(&log(z)))
}

/// `Ei._eval_rewrite_as_tractable`.
fn ei_rewrite_tractable(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    Some(exp(z) * eis(z))
}

/// `Li._eval_rewrite_as_tractable`.
fn li_offset_rewrite_tractable(e: &Expr, _args: &[Expr], _h: &Hints) -> Option<Expr> {
    let e = e.rewrite("li");
    Some(crate::rewrite::rewrite(
        &e,
        &[],
        "tractable",
        true,
        &Hints::default(),
    ))
}

// ---------------------------------------------------------------------------
// erf

/// The head of `erf`.
pub struct ErfHead;

impl Head for ErfHead {
    fn class_id(&self) -> C {
        C::Erf
    }

    crate::series::hooks::series_hooks! {
        leading_term = series::erf_leading_term;
        aseries = series::erf_aseries;
        taylor_term = super::taylor::taylor_term;
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex == 1 {
            int(2) * exp(&-e.arg(0).powi(2)) / sqrt(&pi())
        } else {
            argument_index_error(e, argindex);
        }
    }

    fn inverse(&self, _e: &Expr, _argindex: usize) -> FunctionClass {
        FunctionClass::Defined(C::Erfinv)
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let arg = &args[0];
        if arg.is_Number() {
            if arg.is_cls(C::NaN) {
                return Some(s::nan());
            } else if arg.is_cls(C::Infinity) {
                return Some(s::one());
            } else if arg.is_cls(C::NegativeInfinity) {
                return Some(s::negative_one());
            } else if yes(arg.is_zero()) {
                return Some(s::zero());
            }
        }
        if arg.is_cls(C::Erfinv) {
            return Some(arg.arg(0).clone());
        }
        if arg.is_cls(C::Erfcinv) {
            return Some(s::one() - arg.arg(0));
        }
        if yes(arg.is_zero()) {
            return Some(s::zero());
        }
        if arg.is_cls(C::Erf2inv) && yes(arg.arg(0).is_zero()) {
            return Some(arg.arg(1).clone());
        }
        let t = arg.extract_multiplicatively(&i());
        if is_opt(&t, C::Infinity) || is_opt(&t, C::NegativeInfinity) {
            return Some(arg.clone());
        }
        if arg.could_extract_minus_sign() {
            return Some(-call(C::Erf, vec![-arg]));
        }
        None
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        Some(call(e.cls(), vec![conjugate(e.arg(0))]))
    }

    fn as_real_imag(&self, e: &Expr, deep: bool, hints: &Hints) -> Option<(Expr, Expr)> {
        real_to_real_as_real_imag(e, deep, hints)
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        match e.handler_owner(fact) {
            Some("erf._eval_is_real") => (|| {
                if e.arg(0).is_extended_real() == Some(true) {
                    return Some(true);
                }
                None
            })(),
            Some("erf._eval_is_imaginary") => (|| {
                if e.arg(0).is_imaginary() == Some(true) {
                    return Some(true);
                }
                None
            })(),
            Some("erf._eval_is_finite") => {
                let z = e.arg(0);
                fuzzy_or([z.is_finite(), z.is_extended_real()])
            }
            Some("erf._eval_is_zero") => (|| {
                if e.arg(0).is_extended_real() == Some(true) {
                    return e.arg(0).is_zero();
                }
                None
            })(),
            Some("erf._eval_is_positive") => (|| {
                if e.arg(0).is_extended_real() == Some(true) {
                    return e.arg(0).is_extended_positive();
                }
                None
            })(),
            Some("erf._eval_is_negative") => (|| {
                if e.arg(0).is_extended_real() == Some(true) {
                    return e.arg(0).is_extended_negative();
                }
                None
            })(),
            _ => default_eval_is(e, fact),
        }
    }
}

/// `erf._eval_rewrite_as_uppergamma`.
fn erf_rewrite_uppergamma(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    Some(sqrt(&z.powi(2)) / z * (s::one() - uppergamma(&s::half(), &z.powi(2)) / sqrt(&pi())))
}

/// `erf._eval_rewrite_as_fresnels`.
fn erf_rewrite_fresnels(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    let arg = (s::one() - i()) * z / sqrt(&pi());
    Some((s::one() + i()) * (fresnelc(&arg) - i() * fresnels(&arg)))
}

/// `erf._eval_rewrite_as_fresnelc`.
fn erf_rewrite_fresnelc(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    let arg = (s::one() - i()) * z / sqrt(&pi());
    Some((s::one() + i()) * (fresnelc(&arg) - i() * fresnels(&arg)))
}

/// `erf._eval_rewrite_as_meijerg`.
fn erf_rewrite_meijerg(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    Some(
        z / sqrt(&pi())
            * meijerg(
                &[s::half()],
                &[],
                &[int(0)],
                &[Expr::rational(-1, 2)],
                &z.powi(2),
            ),
    )
}

/// `erf._eval_rewrite_as_hyper`.
fn erf_rewrite_hyper(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    Some(int(2) * z / sqrt(&pi()) * hyper(&[s::half()], &[int(3) * s::half()], &-z.powi(2)))
}

/// `erf._eval_rewrite_as_expint`.
fn erf_rewrite_expint(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    Some(sqrt(&z.powi(2)) / z - z * expint(&s::half(), &z.powi(2)) / sqrt(&pi()))
}

/// `erf._eval_rewrite_as_erfc`.
fn erf_rewrite_erfc(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    Some(s::one() - erfc(z))
}

/// `erf._eval_rewrite_as_erfi`.
fn erf_rewrite_erfi(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    Some(-i() * erfi(&(i() * z)))
}

// ---------------------------------------------------------------------------
// erfc

/// The head of `erfc`.
pub struct ErfcHead;

impl Head for ErfcHead {
    fn class_id(&self) -> C {
        C::Erfc
    }

    crate::series::hooks::series_hooks! {
        leading_term = series::erf_leading_term;
        aseries = series::erfc_aseries;
        taylor_term = super::taylor::taylor_term;
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex == 1 {
            int(-2) * exp(&-e.arg(0).powi(2)) / sqrt(&pi())
        } else {
            argument_index_error(e, argindex);
        }
    }

    fn inverse(&self, _e: &Expr, _argindex: usize) -> FunctionClass {
        FunctionClass::Defined(C::Erfcinv)
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let arg = &args[0];
        if arg.is_Number() {
            if arg.is_cls(C::NaN) {
                return Some(s::nan());
            } else if arg.is_cls(C::Infinity) {
                return Some(s::zero());
            } else if yes(arg.is_zero()) {
                return Some(s::one());
            }
        }
        if arg.is_cls(C::Erfinv) {
            return Some(s::one() - arg.arg(0));
        }
        if arg.is_cls(C::Erfcinv) {
            return Some(arg.arg(0).clone());
        }
        if yes(arg.is_zero()) {
            return Some(s::one());
        }
        let t = arg.extract_multiplicatively(&i());
        if is_opt(&t, C::Infinity) || is_opt(&t, C::NegativeInfinity) {
            return Some(-arg);
        }
        if arg.could_extract_minus_sign() {
            return Some(int(2) - call(C::Erfc, vec![-arg]));
        }
        None
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        Some(call(e.cls(), vec![conjugate(e.arg(0))]))
    }

    fn as_real_imag(&self, e: &Expr, deep: bool, hints: &Hints) -> Option<(Expr, Expr)> {
        real_to_real_as_real_imag(e, deep, hints)
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        match e.handler_owner(fact) {
            Some("erfc._eval_is_real") => (|| {
                if e.arg(0).is_extended_real() == Some(true) {
                    return Some(true);
                }
                if e.arg(0).is_imaginary() == Some(true) {
                    return Some(false);
                }
                None
            })(),
            _ => default_eval_is(e, fact),
        }
    }
}

/// `erfc._eval_rewrite_as_erf`.
fn erfc_rewrite_erf(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    Some(s::one() - erf(z))
}

/// `erfc._eval_rewrite_as_erfi`.
fn erfc_rewrite_erfi(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    Some(s::one() + i() * erfi(&(i() * z)))
}

/// `erfc._eval_rewrite_as_fresnels`.
fn erfc_rewrite_fresnels(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    let arg = (s::one() - i()) * z / sqrt(&pi());
    Some(s::one() - (s::one() + i()) * (fresnelc(&arg) - i() * fresnels(&arg)))
}

/// `erfc._eval_rewrite_as_fresnelc`.
fn erfc_rewrite_fresnelc(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    let arg = (s::one() - i()) * z / sqrt(&pi());
    Some(s::one() - (s::one() + i()) * (fresnelc(&arg) - i() * fresnels(&arg)))
}

/// `erfc._eval_rewrite_as_meijerg`.
fn erfc_rewrite_meijerg(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    Some(
        s::one()
            - z / sqrt(&pi())
                * meijerg(
                    &[s::half()],
                    &[],
                    &[int(0)],
                    &[Expr::rational(-1, 2)],
                    &z.powi(2),
                ),
    )
}

/// `erfc._eval_rewrite_as_hyper`.
fn erfc_rewrite_hyper(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    Some(
        s::one()
            - int(2) * z / sqrt(&pi()) * hyper(&[s::half()], &[int(3) * s::half()], &-z.powi(2)),
    )
}

/// `erfc._eval_rewrite_as_uppergamma`.
fn erfc_rewrite_uppergamma(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    Some(
        s::one()
            - sqrt(&z.powi(2)) / z * (s::one() - uppergamma(&s::half(), &z.powi(2)) / sqrt(&pi())),
    )
}

/// `erfc._eval_rewrite_as_expint`.
fn erfc_rewrite_expint(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    Some(s::one() - sqrt(&z.powi(2)) / z + z * expint(&s::half(), &z.powi(2)) / sqrt(&pi()))
}

/// `erfc._eval_expand_func`.
fn erfc_expand_func(e: &Expr, _h: &Hints) -> Expr {
    e.rewrite("erf")
}

// ---------------------------------------------------------------------------
// erfi

/// The head of `erfi`.
pub struct ErfiHead;

impl Head for ErfiHead {
    fn class_id(&self) -> C {
        C::Erfi
    }

    crate::series::hooks::series_hooks! {
        leading_term = series::erf_leading_term;
        aseries = series::erfi_aseries;
        taylor_term = super::taylor::taylor_term;
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex == 1 {
            int(2) * exp(&e.arg(0).powi(2)) / sqrt(&pi())
        } else {
            argument_index_error(e, argindex);
        }
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let z = &args[0];
        if z.is_Number() {
            if z.is_cls(C::NaN) {
                return Some(s::nan());
            } else if yes(z.is_zero()) {
                return Some(s::zero());
            } else if z.is_cls(C::Infinity) {
                return Some(s::infinity());
            }
        }
        if yes(z.is_zero()) {
            return Some(s::zero());
        }
        if z.could_extract_minus_sign() {
            return Some(-call(C::Erfi, vec![-z]));
        }
        let nz = z.extract_multiplicatively(&i());
        if let Some(nz) = &nz {
            if nz.is_cls(C::Infinity) {
                return Some(i());
            }
            if nz.is_cls(C::Erfinv) {
                return Some(i() * nz.arg(0));
            }
            if nz.is_cls(C::Erfcinv) {
                return Some(i() * (s::one() - nz.arg(0)));
            }
            if nz.is_cls(C::Erf2inv) && yes(nz.arg(0).is_zero()) {
                return Some(i() * nz.arg(1));
            }
        }
        None
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        Some(call(e.cls(), vec![conjugate(e.arg(0))]))
    }

    fn as_real_imag(&self, e: &Expr, deep: bool, hints: &Hints) -> Option<(Expr, Expr)> {
        real_to_real_as_real_imag(e, deep, hints)
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        match e.handler_owner(fact) {
            Some("erfi._eval_is_extended_real") => e.arg(0).is_extended_real(),
            Some("erfi._eval_is_zero") => e.arg(0).is_zero(),
            _ => default_eval_is(e, fact),
        }
    }
}

/// `erfi._eval_rewrite_as_erf`.
fn erfi_rewrite_erf(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    Some(-i() * erf(&(i() * z)))
}

/// `erfi._eval_rewrite_as_erfc`.
fn erfi_rewrite_erfc(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    Some(i() * erfc(&(i() * z)) - i())
}

/// `erfi._eval_rewrite_as_fresnels`.
fn erfi_rewrite_fresnels(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    let arg = (s::one() + i()) * z / sqrt(&pi());
    Some((s::one() - i()) * (fresnelc(&arg) - i() * fresnels(&arg)))
}

/// `erfi._eval_rewrite_as_fresnelc`.
fn erfi_rewrite_fresnelc(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    let arg = (s::one() + i()) * z / sqrt(&pi());
    Some((s::one() - i()) * (fresnelc(&arg) - i() * fresnels(&arg)))
}

/// `erfi._eval_rewrite_as_meijerg`.
fn erfi_rewrite_meijerg(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    Some(
        z / sqrt(&pi())
            * meijerg(
                &[s::half()],
                &[],
                &[int(0)],
                &[Expr::rational(-1, 2)],
                &-z.powi(2),
            ),
    )
}

/// `erfi._eval_rewrite_as_hyper`.
fn erfi_rewrite_hyper(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    Some(int(2) * z / sqrt(&pi()) * hyper(&[s::half()], &[int(3) * s::half()], &z.powi(2)))
}

/// `erfi._eval_rewrite_as_uppergamma`.
fn erfi_rewrite_uppergamma(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    Some(sqrt(&-z.powi(2)) / z * (uppergamma(&s::half(), &-z.powi(2)) / sqrt(&pi()) - s::one()))
}

/// `erfi._eval_rewrite_as_expint`.
fn erfi_rewrite_expint(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    Some(sqrt(&-z.powi(2)) / z - z * expint(&s::half(), &-z.powi(2)) / sqrt(&pi()))
}

/// `erfi._eval_expand_func`.
fn erfi_expand_func(e: &Expr, _h: &Hints) -> Expr {
    e.rewrite("erf")
}

// ---------------------------------------------------------------------------
// erf2

/// The head of `erf2`.
pub struct Erf2Head;

impl Head for Erf2Head {
    fn class_id(&self) -> C {
        C::Erf2
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        let (x, y) = (e.arg(0), e.arg(1));
        if argindex == 1 {
            int(-2) * exp(&-x.powi(2)) / sqrt(&pi())
        } else if argindex == 2 {
            int(2) * exp(&-y.powi(2)) / sqrt(&pi())
        } else {
            argument_index_error(e, argindex);
        }
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let x = &args[0];
        let y = &args[1];
        let chk =
            |v: &Expr| v.is_cls(C::Infinity) || v.is_cls(C::NegativeInfinity) || v.is_cls(C::Zero);
        if x.is_cls(C::NaN) || y.is_cls(C::NaN) {
            return Some(s::nan());
        } else if py_eq(x, y) {
            return Some(s::zero());
        } else if chk(x) || chk(y) {
            return Some(erf(y) - erf(x));
        }
        if y.is_cls(C::Erf2inv) && py_eq(y.arg(0), x) {
            return Some(y.arg(1).clone());
        }
        if yes(x.is_zero())
            || yes(y.is_zero())
            || yes(x.is_extended_real()) && yes(x.is_infinite())
            || yes(y.is_extended_real()) && yes(y.is_infinite())
        {
            return Some(erf(y) - erf(x));
        }
        let sign_x = x.could_extract_minus_sign();
        let sign_y = y.could_extract_minus_sign();
        if sign_x && sign_y {
            return Some(-call(C::Erf2, vec![-x, -y]));
        } else if sign_x || sign_y {
            return Some(erf(y) - erf(x));
        }
        None
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        Some(call(
            e.cls(),
            vec![conjugate(e.arg(0)), conjugate(e.arg(1))],
        ))
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        match e.handler_owner(fact) {
            Some("erf2._eval_is_extended_real") => {
                if yes(e.arg(0).is_extended_real()) {
                    e.arg(1).is_extended_real()
                } else {
                    e.arg(0).is_extended_real()
                }
            }
            Some("erf2._eval_is_zero") => crate::relational::is_eq(e.arg(0), e.arg(1)),
            _ => default_eval_is(e, fact),
        }
    }
}

/// `erf2._eval_rewrite_as_erf`.
fn erf2_rewrite_erf(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let x = &args[0];
    let y = &args[1];
    Some(erf(y) - erf(x))
}

/// `erf2._eval_rewrite_as_erfc`.
fn erf2_rewrite_erfc(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let x = &args[0];
    let y = &args[1];
    Some(erfc(x) - erfc(y))
}

/// `erf2._eval_rewrite_as_erfi`.
fn erf2_rewrite_erfi(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let x = &args[0];
    let y = &args[1];
    Some(i() * (erfi(&(i() * x)) - erfi(&(i() * y))))
}

/// `erf2._eval_rewrite_as_fresnels`.
fn erf2_rewrite_fresnels(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let x = &args[0];
    let y = &args[1];
    Some(erf(y).rewrite("fresnels") - erf(x).rewrite("fresnels"))
}

/// `erf2._eval_rewrite_as_fresnelc`.
fn erf2_rewrite_fresnelc(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let x = &args[0];
    let y = &args[1];
    Some(erf(y).rewrite("fresnelc") - erf(x).rewrite("fresnelc"))
}

/// `erf2._eval_rewrite_as_meijerg`.
fn erf2_rewrite_meijerg(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let x = &args[0];
    let y = &args[1];
    Some(erf(y).rewrite("meijerg") - erf(x).rewrite("meijerg"))
}

/// `erf2._eval_rewrite_as_hyper`.
fn erf2_rewrite_hyper(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let x = &args[0];
    let y = &args[1];
    Some(erf(y).rewrite("hyper") - erf(x).rewrite("hyper"))
}

/// `erf2._eval_rewrite_as_uppergamma`.
fn erf2_rewrite_uppergamma(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let x = &args[0];
    let y = &args[1];
    Some(
        sqrt(&y.powi(2)) / y * (s::one() - uppergamma(&s::half(), &y.powi(2)) / sqrt(&pi()))
            - sqrt(&x.powi(2)) / x * (s::one() - uppergamma(&s::half(), &x.powi(2)) / sqrt(&pi())),
    )
}

/// `erf2._eval_rewrite_as_expint`.
fn erf2_rewrite_expint(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let x = &args[0];
    let y = &args[1];
    Some(erf(y).rewrite("expint") - erf(x).rewrite("expint"))
}

/// `erf2._eval_expand_func`.
fn erf2_expand_func(e: &Expr, _h: &Hints) -> Expr {
    e.rewrite("erf")
}

// ---------------------------------------------------------------------------
// erfinv

/// The head of `erfinv`.
pub struct ErfinvHead;

impl Head for ErfinvHead {
    fn class_id(&self) -> C {
        C::Erfinv
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex == 1 {
            sqrt(&pi()) * exp(&call(e.cls(), vec![e.arg(0).clone()]).powi(2)) * s::half()
        } else {
            argument_index_error(e, argindex);
        }
    }

    fn inverse(&self, _e: &Expr, _argindex: usize) -> FunctionClass {
        FunctionClass::Defined(C::Erf)
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let z = &args[0];
        if z.is_cls(C::NaN) {
            return Some(s::nan());
        } else if z.is_cls(C::NegativeOne) {
            return Some(s::negative_infinity());
        } else if yes(z.is_zero()) {
            return Some(s::zero());
        } else if z.is_cls(C::One) {
            return Some(s::infinity());
        }
        if z.is_cls(C::Erf) && yes(z.arg(0).is_extended_real()) {
            return Some(z.arg(0).clone());
        }
        if yes(z.is_zero()) {
            return Some(s::zero());
        }
        let nz = z.extract_multiplicatively(&int(-1));
        if let Some(nz) = nz
            && nz.is_cls(C::Erf)
            && yes(nz.arg(0).is_extended_real())
        {
            return Some(-nz.arg(0));
        }
        None
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        match e.handler_owner(fact) {
            Some("erfinv._eval_is_zero") => e.arg(0).is_zero(),
            _ => default_eval_is(e, fact),
        }
    }
}

/// `erfinv._eval_rewrite_as_erfcinv`.
fn erfinv_rewrite_erfcinv(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    Some(erfcinv(&(s::one() - z)))
}

// ---------------------------------------------------------------------------
// erfcinv

/// The head of `erfcinv`.
pub struct ErfcinvHead;

impl Head for ErfcinvHead {
    fn class_id(&self) -> C {
        C::Erfcinv
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex == 1 {
            -sqrt(&pi()) * exp(&call(e.cls(), vec![e.arg(0).clone()]).powi(2)) * s::half()
        } else {
            argument_index_error(e, argindex);
        }
    }

    fn inverse(&self, _e: &Expr, _argindex: usize) -> FunctionClass {
        FunctionClass::Defined(C::Erfc)
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let z = &args[0];
        if z.is_cls(C::NaN) {
            return Some(s::nan());
        } else if yes(z.is_zero()) {
            return Some(s::infinity());
        } else if z.is_cls(C::One) {
            return Some(s::zero());
        } else if py_eq(z, &int(2)) {
            return Some(s::negative_infinity());
        }
        if yes(z.is_zero()) {
            return Some(s::infinity());
        }
        None
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        match e.handler_owner(fact) {
            Some("erfcinv._eval_is_zero") => (e.arg(0) - 1).is_zero(),
            Some("erfcinv._eval_is_infinite") => {
                let z = e.arg(0);
                fuzzy_or([z.is_zero(), crate::relational::is_eq(z, &int(2))])
            }
            _ => default_eval_is(e, fact),
        }
    }
}

/// `erfcinv._eval_rewrite_as_erfinv`.
fn erfcinv_rewrite_erfinv(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    Some(erfinv(&(s::one() - z)))
}

// ---------------------------------------------------------------------------
// erf2inv

/// The head of `erf2inv`.
pub struct Erf2invHead;

impl Head for Erf2invHead {
    fn class_id(&self) -> C {
        C::Erf2inv
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        let (x, y) = (e.arg(0), e.arg(1));
        if argindex == 1 {
            exp(&(call(e.cls(), vec![x.clone(), y.clone()]).powi(2) - x.powi(2)))
        } else if argindex == 2 {
            sqrt(&pi()) * s::half() * exp(&call(e.cls(), vec![x.clone(), y.clone()]).powi(2))
        } else {
            argument_index_error(e, argindex);
        }
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let x = &args[0];
        let y = &args[1];
        if x.is_cls(C::NaN) || y.is_cls(C::NaN) {
            return Some(s::nan());
        } else if yes(x.is_zero()) && yes(y.is_zero()) {
            return Some(s::zero());
        } else if yes(x.is_zero()) && y.is_cls(C::One) {
            return Some(s::infinity());
        } else if x.is_cls(C::One) && yes(y.is_zero()) {
            return Some(s::one());
        } else if yes(x.is_zero()) {
            return Some(erfinv(y));
        } else if x.is_cls(C::Infinity) {
            return Some(erfcinv(&-y));
        } else if yes(y.is_zero()) {
            return Some(x.clone());
        } else if y.is_cls(C::Infinity) {
            return Some(erfinv(x));
        }
        if yes(x.is_zero()) {
            if yes(y.is_zero()) {
                return Some(s::zero());
            }
            return Some(erfinv(y));
        }
        if yes(y.is_zero()) {
            return Some(x.clone());
        }
        None
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        match e.handler_owner(fact) {
            Some("erf2inv._eval_is_zero") => (|| {
                let (x, y) = (e.arg(0), e.arg(1));
                if yes(x.is_zero()) && yes(y.is_zero()) {
                    return Some(true);
                }
                None
            })(),
            _ => default_eval_is(e, fact),
        }
    }
}

// ---------------------------------------------------------------------------
// Ei

/// The head of `Ei`.
pub struct EiHead;

impl Head for EiHead {
    fn class_id(&self) -> C {
        C::Ei
    }

    crate::series::hooks::series_hooks! {
        nseries_to = series::ei_nseries;
        leading_term = series::ei_leading_term;
        aseries = series::ei_aseries;
    }

    /// `Ei._eval_evalf(prec)`.
    fn eval_evalf(&self, e: &Expr, prec: i64) -> Option<Expr> {
        let v = crate::functions::application::function_eval_evalf(self, e, prec);
        if yes((e.arg(0) / polar_lift(&s::negative_one())).is_positive()) {
            let ipi = crate::evalf::eval_evalf(&(i() * pi()), prec)?;
            return Some(v? + ipi);
        }
        v
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let z = &args[0];
        if yes(z.is_zero()) {
            return Some(s::negative_infinity());
        } else if z.is_cls(C::Infinity) {
            return Some(s::infinity());
        } else if z.is_cls(C::NegativeInfinity) {
            return Some(s::zero());
        }
        if yes(z.is_zero()) {
            return Some(s::negative_infinity());
        }
        let (nz, n) = z.extract_branch_factor();
        if n.truthy() {
            return Some(ei(&nz) + int(2) * i() * pi() * &n);
        }
        None
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        let arg = unpol(e.arg(0));
        if argindex == 1 {
            exp(&arg) / &arg
        } else {
            argument_index_error(e, argindex);
        }
    }
}

/// `Ei._eval_rewrite_as_uppergamma`.
fn ei_rewrite_uppergamma(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    Some(-uppergamma(&int(0), &(polar_lift(&int(-1)) * z)) - i() * pi())
}

/// `Ei._eval_rewrite_as_expint`.
fn ei_rewrite_expint(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    Some(-expint(&int(1), &(polar_lift(&int(-1)) * z)) - i() * pi())
}

/// `Ei._eval_rewrite_as_li`.
fn ei_rewrite_li(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    if z.is_cls(C::Log) {
        return Some(li(z.arg(0)));
    }
    Some(li(&exp(z)))
}

/// `Ei._eval_rewrite_as_Si`.
fn ei_rewrite_si(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    if yes(z.is_negative()) {
        return Some(shi(z) + chi(z) - i() * pi());
    }
    Some(shi(z) + chi(z))
}

/// `Ei._eval_rewrite_as_Integral`.
fn ei_rewrite_integral(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    let t = fresh("t", &[z]);
    Some(integral_over(
        &(pow(&s::exp1(), &t) / &t),
        &t,
        &s::negative_infinity(),
        z,
    ))
}

// ---------------------------------------------------------------------------
// expint

/// The head of `expint`.
pub struct ExpintHead;

impl Head for ExpintHead {
    fn class_id(&self) -> C {
        C::Expint
    }

    crate::series::hooks::series_hooks! {
        nseries_to = series::expint_nseries;
        aseries = series::expint_aseries;
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let nu = &args[0];
        let z = &args[1];
        let nu2 = unpol(nu);
        if !py_eq(nu, &nu2) {
            return Some(expint(&nu2, z));
        }
        if nu.is_Integer() && ops::le(nu, &int(0)).truthy()
            || !nu.is_Integer() && (int(2) * nu).is_Integer()
        {
            return Some(unpol(&crate::expand::expand_mul(
                &(pow(z, &(nu - 1)) * uppergamma(&(s::one() - nu), z)),
                true,
            )));
        }
        let (z, n) = z.extract_branch_factor();
        if n.is_cls(C::Zero) {
            return None;
        }
        if yes(nu.is_integer()) {
            if !ops::gt(nu, &int(0)).truthy() {
                return None;
            }
            return Some(
                expint(nu, &z)
                    - int(2) * pi() * i() * &n * minus_one_to(&(nu - 1)) / factorial(&(nu - 1))
                        * pow(&unpol(&z), &(nu - 1)),
            );
        }
        Some(
            (exp(&(int(2) * i() * pi() * nu * &n)) - 1)
                * pow(&z, &(nu - 1))
                * gamma(&(s::one() - nu))
                + expint(nu, &z),
        )
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        let (nu, z) = (e.arg(0), e.arg(1));
        if argindex == 1 {
            -pow(z, &(nu - 1))
                * meijerg(
                    &[],
                    &[int(1), int(1)],
                    &[int(0), int(0), s::one() - nu],
                    &[],
                    z,
                )
        } else if argindex == 2 {
            -expint(&(nu - 1), z)
        } else {
            argument_index_error(e, argindex);
        }
    }
}

/// `expint._eval_rewrite_as_uppergamma`.
fn expint_rewrite_uppergamma(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let nu = &args[0];
    let z = &args[1];
    Some(pow(z, &(nu - 1)) * uppergamma(&(s::one() - nu), z))
}

/// `expint._eval_rewrite_as_Ei`.
fn expint_rewrite_ei(e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let nu = &args[0];
    let z = &args[1];
    if py_eq(nu, &int(1)) {
        return Some(-ei(&(z * exp_polar(&(-i() * pi())))) - i() * pi());
    } else if nu.is_Integer() && ops::gt(nu, &int(1)).truthy() {
        let x = -unpol(z);
        return Some(
            pow(&x, &(nu - 1)) / factorial(&(nu - 1)) * e1(z).rewrite("Ei")
                + exp(&x) / factorial(&(nu - 1))
                    * crate::add::add(
                        (0..small_int(&(nu - 1)))
                            .map(|k| factorial(&(nu - k - 2)) * pow(&x, &int(k)))
                            .collect(),
                    ),
        );
    }
    Some(e.clone())
}

/// `expint._eval_expand_func`.
fn expint_expand_func(e: &Expr, _h: &Hints) -> Expr {
    e.rewrite("Ei").rewrite("expint")
}

/// `expint._eval_rewrite_as_Si`.
fn expint_rewrite_si(e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let nu = &args[0];
    let z = &args[1];
    if !py_eq(nu, &int(1)) {
        return Some(e.clone());
    }
    Some(shi(z) - chi(z))
}

/// `expint._eval_rewrite_as_Integral`.
fn expint_rewrite_integral(e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let (n, x) = (e.arg(0), e.arg(1));
    let t = fresh("t", args);
    Some(integral_over(
        &(pow(&t, &-n) * exp(&(-&t * x))),
        &t,
        &int(1),
        &s::infinity(),
    ))
}

// ---------------------------------------------------------------------------
// li

/// The head of `li`.
pub struct LiHead;

impl Head for LiHead {
    fn class_id(&self) -> C {
        C::Li
    }

    crate::series::hooks::series_hooks! {
        nseries_to = series::li_nseries;
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let z = &args[0];
        if yes(z.is_zero()) {
            return Some(s::zero());
        } else if z.is_cls(C::One) {
            return Some(s::negative_infinity());
        } else if z.is_cls(C::Infinity) {
            return Some(s::infinity());
        }
        if yes(z.is_zero()) {
            return Some(s::zero());
        }
        None
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        let arg = e.arg(0);
        if argindex == 1 {
            s::one() / log(arg)
        } else {
            argument_index_error(e, argindex);
        }
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        let z = e.arg(0);
        if !yes(z.is_extended_negative()) {
            return Some(call(e.cls(), vec![conjugate(z)]));
        }
        None
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        match e.handler_owner(fact) {
            Some("li._eval_is_zero") => (|| {
                let z = e.arg(0);
                if yes(z.is_zero()) {
                    return Some(true);
                }
                None
            })(),
            _ => default_eval_is(e, fact),
        }
    }
}

/// `li._eval_rewrite_as_Li`.
fn li_rewrite_li(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    Some(li_offset(z) + li(&int(2)))
}

/// `li._eval_rewrite_as_Ei`.
fn li_rewrite_ei(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    Some(ei(&log(z)))
}

/// `li._eval_rewrite_as_uppergamma`.
fn li_rewrite_uppergamma(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    Some(
        -uppergamma(&int(0), &-log(z)) + s::half() * (log(&log(z)) - log(&(s::one() / log(z))))
            - log(&-log(z)),
    )
}

/// `li._eval_rewrite_as_Si`.
fn li_rewrite_si(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    Some(
        ci(&(i() * log(z)))
            - i() * si(&(i() * log(z)))
            - s::half() * (log(&(s::one() / log(z))) - log(&log(z)))
            - log(&(i() * log(z))),
    )
}

/// `li._eval_rewrite_as_Shi`.
fn li_rewrite_shi(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    Some(chi(&log(z)) - shi(&log(z)) - s::half() * (log(&(s::one() / log(z))) - log(&log(z))))
}

/// `li._eval_rewrite_as_hyper`.
fn li_rewrite_hyper(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    Some(
        log(z) * hyper(&[int(1), int(1)], &[int(2), int(2)], &log(z))
            + s::half() * (log(&log(z)) - log(&(s::one() / log(z))))
            + s::euler_gamma(),
    )
}

/// `li._eval_rewrite_as_meijerg`.
fn li_rewrite_meijerg(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    Some(
        -log(&-log(z))
            - s::half() * (log(&(s::one() / log(z))) - log(&log(z)))
            - meijerg(&[], &[int(1)], &[int(0), int(0)], &[], &-log(z)),
    )
}

// ---------------------------------------------------------------------------
// Li

/// The head of `Li`.
pub struct LiOffsetHead;

impl Head for LiOffsetHead {
    fn class_id(&self) -> C {
        C::LiOffset
    }

    crate::series::hooks::series_hooks! {
        nseries_to = series::li_offset_nseries;
    }

    /// `Li._eval_evalf(prec)`: `self.rewrite(li).evalf(prec)`.
    fn eval_evalf(&self, e: &Expr, prec: i64) -> Option<Expr> {
        Some(crate::evalf::evalf(&e.rewrite("li"), prec))
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let z = &args[0];
        if z.is_cls(C::Infinity) {
            return Some(s::infinity());
        } else if py_eq(z, &int(2)) {
            return Some(s::zero());
        }
        None
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        let arg = e.arg(0);
        if argindex == 1 {
            s::one() / log(arg)
        } else {
            argument_index_error(e, argindex);
        }
    }
}

/// `Li._eval_rewrite_as_li`.
fn li_offset_rewrite_li(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    Some(li(z) - li(&int(2)))
}

// ---------------------------------------------------------------------------
// Si

/// The head of `Si`.
pub struct SiHead;

impl Head for SiHead {
    fn class_id(&self) -> C {
        C::Si
    }

    crate::series::hooks::series_hooks! {
        nseries_to = series::trigonometric_nseries;
        leading_term = series::trigonometric_leading_term;
        aseries = series::trigonometric_aseries;
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let limits = Limits {
            atzero: s::zero,
            atinf: si_atinf,
            atneginf: si_atneginf,
            minusfactor: si_minusfactor,
            ifactor: si_ifactor,
        };
        trigonometric_integral_eval(C::Si, &limits, &args[0])
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        trigonometric_integral_fdiff(e, argindex)
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        match e.handler_owner(fact) {
            Some("Si._eval_is_zero") => (|| {
                let z = e.arg(0);
                if yes(z.is_zero()) {
                    return Some(true);
                }
                None
            })(),
            _ => default_eval_is(e, fact),
        }
    }
}

/// `Si._atinf`.
fn si_atinf() -> Expr {
    pi() * s::half()
}

/// `Si._atneginf`.
fn si_atneginf() -> Expr {
    -pi() * s::half()
}

/// `Si._minusfactor`.
fn si_minusfactor(z: &Expr) -> Expr {
    -si(z)
}

/// `Si._Ifactor`.
fn si_ifactor(z: &Expr, sign: &Expr) -> Expr {
    i() * shi(z) * sign
}

/// `Si._eval_rewrite_as_expint`.
fn si_rewrite_expint(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    Some(pi() / 2 + (e1(&(polar_lift(&i()) * z)) - e1(&(polar_lift(&-i()) * z))) / 2 / i())
}

/// `Si._eval_rewrite_as_Integral`.
fn si_rewrite_integral(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    let t = fresh("t", &[z]);
    Some(integral_over(&sinc(&t), &t, &int(0), z))
}

// ---------------------------------------------------------------------------
// Ci

/// The head of `Ci`.
pub struct CiHead;

impl Head for CiHead {
    fn class_id(&self) -> C {
        C::Ci
    }

    crate::series::hooks::series_hooks! {
        nseries_to = series::trigonometric_nseries;
        leading_term = series::trigonometric_leading_term;
        aseries = series::trigonometric_aseries;
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let limits = Limits {
            atzero: s::complex_infinity,
            atinf: ci_atinf,
            atneginf: ci_atneginf,
            minusfactor: ci_minusfactor,
            ifactor: ci_ifactor,
        };
        trigonometric_integral_eval(C::Ci, &limits, &args[0])
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        trigonometric_integral_fdiff(e, argindex)
    }
}

/// `Ci._atinf`.
fn ci_atinf() -> Expr {
    s::zero()
}

/// `Ci._atneginf`.
fn ci_atneginf() -> Expr {
    i() * pi()
}

/// `Ci._minusfactor`.
fn ci_minusfactor(z: &Expr) -> Expr {
    ci(z) + i() * pi()
}

/// `Ci._Ifactor`.
fn ci_ifactor(z: &Expr, sign: &Expr) -> Expr {
    chi(z) + i() * pi() / 2 * sign
}

/// `Ci._eval_rewrite_as_expint`.
fn ci_rewrite_expint(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    Some(-(e1(&(polar_lift(&i()) * z)) + e1(&(polar_lift(&-i()) * z))) / 2)
}

/// `Ci._eval_rewrite_as_Integral`.
fn ci_rewrite_integral(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    let t = fresh("t", &[z]);
    Some(s::euler_gamma() + log(z) - integral_over(&((s::one() - cos(&t)) / &t), &t, &int(0), z))
}

// ---------------------------------------------------------------------------
// Shi

/// The head of `Shi`.
pub struct ShiHead;

impl Head for ShiHead {
    fn class_id(&self) -> C {
        C::Shi
    }

    crate::series::hooks::series_hooks! {
        nseries_to = series::trigonometric_nseries;
        leading_term = series::trigonometric_leading_term;
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let limits = Limits {
            atzero: s::zero,
            atinf: shi_atinf,
            atneginf: shi_atneginf,
            minusfactor: shi_minusfactor,
            ifactor: shi_ifactor,
        };
        trigonometric_integral_eval(C::Shi, &limits, &args[0])
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        trigonometric_integral_fdiff(e, argindex)
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        match e.handler_owner(fact) {
            Some("Shi._eval_is_zero") => (|| {
                let z = e.arg(0);
                if yes(z.is_zero()) {
                    return Some(true);
                }
                None
            })(),
            _ => default_eval_is(e, fact),
        }
    }
}

/// `Shi._atinf`.
fn shi_atinf() -> Expr {
    s::infinity()
}

/// `Shi._atneginf`.
fn shi_atneginf() -> Expr {
    s::negative_infinity()
}

/// `Shi._minusfactor`.
fn shi_minusfactor(z: &Expr) -> Expr {
    -shi(z)
}

/// `Shi._Ifactor`.
fn shi_ifactor(z: &Expr, sign: &Expr) -> Expr {
    i() * si(z) * sign
}

/// `Shi._eval_rewrite_as_expint`.
fn shi_rewrite_expint(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    Some((e1(z) - e1(&(exp_polar(&(i() * pi())) * z))) / 2 - i() * pi() / 2)
}

// ---------------------------------------------------------------------------
// Chi

/// The head of `Chi`.
pub struct ChiHead;

impl Head for ChiHead {
    fn class_id(&self) -> C {
        C::Chi
    }

    crate::series::hooks::series_hooks! {
        nseries_to = series::trigonometric_nseries;
        leading_term = series::trigonometric_leading_term;
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let limits = Limits {
            atzero: s::complex_infinity,
            atinf: chi_atinf,
            atneginf: chi_atneginf,
            minusfactor: chi_minusfactor,
            ifactor: chi_ifactor,
        };
        trigonometric_integral_eval(C::Chi, &limits, &args[0])
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        trigonometric_integral_fdiff(e, argindex)
    }
}

/// `Chi._atinf`.
fn chi_atinf() -> Expr {
    s::infinity()
}

/// `Chi._atneginf`.
fn chi_atneginf() -> Expr {
    s::infinity()
}

/// `Chi._minusfactor`.
fn chi_minusfactor(z: &Expr) -> Expr {
    chi(z) + i() * pi()
}

/// `Chi._Ifactor`.
fn chi_ifactor(z: &Expr, sign: &Expr) -> Expr {
    ci(z) + i() * pi() / 2 * sign
}

/// `Chi._eval_rewrite_as_expint`.
fn chi_rewrite_expint(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    Some(-i() * pi() / 2 - (e1(z) + e1(&(exp_polar(&(i() * pi())) * z))) / 2)
}

// ---------------------------------------------------------------------------
// fresnels

/// The head of `fresnels`.
pub struct FresnelsHead;

impl Head for FresnelsHead {
    fn class_id(&self) -> C {
        C::Fresnels
    }

    crate::series::hooks::series_hooks! {
        leading_term = series::fresnel_leading_term;
        aseries = series::fresnel_aseries;
        taylor_term = super::taylor::taylor_term;
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        fresnel_eval(C::Fresnels, &args[0])
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        fresnel_fdiff(e, argindex)
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        fresnel_eval_is(e, fact)
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        Some(call(e.cls(), vec![conjugate(e.arg(0))]))
    }

    fn as_real_imag(&self, e: &Expr, deep: bool, hints: &Hints) -> Option<(Expr, Expr)> {
        real_to_real_as_real_imag(e, deep, hints)
    }
}

/// `fresnels._eval_rewrite_as_erf`.
fn fresnels_rewrite_erf(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    Some(
        (s::one() + i()) / 4
            * (erf(&((s::one() + i()) / 2 * sqrt(&pi()) * z))
                - i() * erf(&((s::one() - i()) / 2 * sqrt(&pi()) * z))),
    )
}

/// `fresnels._eval_rewrite_as_hyper`.
fn fresnels_rewrite_hyper(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    Some(
        pi() * z.powi(3) / 6
            * hyper(
                &[Expr::rational(3, 4)],
                &[Expr::rational(3, 2), Expr::rational(7, 4)],
                &(-pi().powi(2) * z.powi(4) / 16),
            ),
    )
}

/// `fresnels._eval_rewrite_as_meijerg`.
fn fresnels_rewrite_meijerg(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    Some(
        pi() * pow(z, &Expr::rational(9, 4))
            / (sqrt(&int(2))
                * pow(&z.powi(2), &Expr::rational(3, 4))
                * pow(&-z, &Expr::rational(3, 4)))
            * meijerg(
                &[],
                &[int(1)],
                &[Expr::rational(3, 4)],
                &[Expr::rational(1, 4), int(0)],
                &(-pi().powi(2) * z.powi(4) / 16),
            ),
    )
}

/// `fresnels._eval_rewrite_as_Integral`.
fn fresnels_rewrite_integral(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    let t = fresh("t", &[z]);
    Some(integral_over(&sin(&(pi() * t.powi(2) / 2)), &t, &int(0), z))
}

// ---------------------------------------------------------------------------
// fresnelc

/// The head of `fresnelc`.
pub struct FresnelcHead;

impl Head for FresnelcHead {
    fn class_id(&self) -> C {
        C::Fresnelc
    }

    crate::series::hooks::series_hooks! {
        leading_term = series::fresnel_leading_term;
        aseries = series::fresnel_aseries;
        taylor_term = super::taylor::taylor_term;
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        fresnel_eval(C::Fresnelc, &args[0])
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        fresnel_fdiff(e, argindex)
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        fresnel_eval_is(e, fact)
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        Some(call(e.cls(), vec![conjugate(e.arg(0))]))
    }

    fn as_real_imag(&self, e: &Expr, deep: bool, hints: &Hints) -> Option<(Expr, Expr)> {
        real_to_real_as_real_imag(e, deep, hints)
    }
}

/// `fresnelc._eval_rewrite_as_erf`.
fn fresnelc_rewrite_erf(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    Some(
        (s::one() - i()) / 4
            * (erf(&((s::one() + i()) / 2 * sqrt(&pi()) * z))
                + i() * erf(&((s::one() - i()) / 2 * sqrt(&pi()) * z))),
    )
}

/// `fresnelc._eval_rewrite_as_hyper`.
fn fresnelc_rewrite_hyper(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    Some(
        z * hyper(
            &[Expr::rational(1, 4)],
            &[s::half(), Expr::rational(5, 4)],
            &(-pi().powi(2) * z.powi(4) / 16),
        ),
    )
}

/// `fresnelc._eval_rewrite_as_meijerg`.
fn fresnelc_rewrite_meijerg(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    Some(
        pi() * pow(z, &Expr::rational(3, 4)) / (sqrt(&int(2)) * root(&z.powi(2), 4) * root(&-z, 4))
            * meijerg(
                &[],
                &[int(1)],
                &[Expr::rational(1, 4)],
                &[Expr::rational(3, 4), int(0)],
                &(-pi().powi(2) * z.powi(4) / 16),
            ),
    )
}

/// `fresnelc._eval_rewrite_as_Integral`.
fn fresnelc_rewrite_integral(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    let t = fresh("t", &[z]);
    Some(integral_over(&cos(&(pi() * t.powi(2) / 2)), &t, &int(0), z))
}

// ---------------------------------------------------------------------------
// _erfs

/// The head of `_erfs`.
pub struct ErfsHead;

impl Head for ErfsHead {
    fn class_id(&self) -> C {
        C::Erfs
    }

    crate::series::hooks::series_hooks! {
        aseries = series::erfs_aseries;
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let arg = &args[0];
        if yes(arg.is_zero()) {
            return Some(s::one());
        }
        None
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex == 1 {
            let z = e.arg(0);
            int(-2) / sqrt(&pi()) + int(2) * z * erfs(z)
        } else {
            argument_index_error(e, argindex);
        }
    }
}

/// `_erfs._eval_rewrite_as_intractable`.
fn _erfs_rewrite_intractable(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    Some((s::one() - erf(z)) * exp(&z.powi(2)))
}

// ---------------------------------------------------------------------------
// _eis

/// The head of `_eis`.
pub struct EisHead;

impl Head for EisHead {
    fn class_id(&self) -> C {
        C::Eis
    }

    crate::series::hooks::series_hooks! {
        nseries_to = series::eis_nseries;
        leading_term = series::eis_leading_term;
        aseries = series::eis_aseries;
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex == 1 {
            let z = e.arg(0);
            s::one() / z - eis(z)
        } else {
            argument_index_error(e, argindex);
        }
    }
}

/// `_eis._eval_rewrite_as_intractable`.
fn _eis_rewrite_intractable(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    Some(exp(&-z) * ei(z))
}

/// The rewrites of this module: (defining class, target, function).
pub(crate) static REWRITES: &[(&str, &str, RewriteFn)] = &[
    ("erf", "uppergamma", erf_rewrite_uppergamma),
    ("erf", "fresnels", erf_rewrite_fresnels),
    ("erf", "fresnelc", erf_rewrite_fresnelc),
    ("erf", "meijerg", erf_rewrite_meijerg),
    ("erf", "hyper", erf_rewrite_hyper),
    ("erf", "expint", erf_rewrite_expint),
    ("erf", "erfc", erf_rewrite_erfc),
    ("erf", "tractable", erf_rewrite_tractable),
    ("erfc", "tractable", via_erf_rewrite_tractable),
    ("erfi", "tractable", via_erf_rewrite_tractable),
    ("li", "tractable", li_rewrite_tractable),
    ("Ei", "tractable", ei_rewrite_tractable),
    ("Li", "tractable", li_offset_rewrite_tractable),
    (
        "TrigonometricIntegral",
        "Ei",
        trigonometric_integral_rewrite_ei,
    ),
    (
        "TrigonometricIntegral",
        "uppergamma",
        trigonometric_integral_rewrite_uppergamma,
    ),
    ("erf", "erfi", erf_rewrite_erfi),
    ("erfc", "erf", erfc_rewrite_erf),
    ("erfc", "erfi", erfc_rewrite_erfi),
    ("erfc", "fresnels", erfc_rewrite_fresnels),
    ("erfc", "fresnelc", erfc_rewrite_fresnelc),
    ("erfc", "meijerg", erfc_rewrite_meijerg),
    ("erfc", "hyper", erfc_rewrite_hyper),
    ("erfc", "uppergamma", erfc_rewrite_uppergamma),
    ("erfc", "expint", erfc_rewrite_expint),
    ("erfi", "erf", erfi_rewrite_erf),
    ("erfi", "erfc", erfi_rewrite_erfc),
    ("erfi", "fresnels", erfi_rewrite_fresnels),
    ("erfi", "fresnelc", erfi_rewrite_fresnelc),
    ("erfi", "meijerg", erfi_rewrite_meijerg),
    ("erfi", "hyper", erfi_rewrite_hyper),
    ("erfi", "uppergamma", erfi_rewrite_uppergamma),
    ("erfi", "expint", erfi_rewrite_expint),
    ("erf2", "erf", erf2_rewrite_erf),
    ("erf2", "erfc", erf2_rewrite_erfc),
    ("erf2", "erfi", erf2_rewrite_erfi),
    ("erf2", "fresnels", erf2_rewrite_fresnels),
    ("erf2", "fresnelc", erf2_rewrite_fresnelc),
    ("erf2", "meijerg", erf2_rewrite_meijerg),
    ("erf2", "hyper", erf2_rewrite_hyper),
    ("erf2", "uppergamma", erf2_rewrite_uppergamma),
    ("erf2", "expint", erf2_rewrite_expint),
    ("erfinv", "erfcinv", erfinv_rewrite_erfcinv),
    ("erfcinv", "erfinv", erfcinv_rewrite_erfinv),
    ("Ei", "uppergamma", ei_rewrite_uppergamma),
    ("Ei", "expint", ei_rewrite_expint),
    ("Ei", "li", ei_rewrite_li),
    ("Ei", "Si", ei_rewrite_si),
    ("Ei", "Integral", ei_rewrite_integral),
    ("Ei", "Ci", ei_rewrite_si),
    ("Ei", "Chi", ei_rewrite_si),
    ("Ei", "Shi", ei_rewrite_si),
    ("expint", "uppergamma", expint_rewrite_uppergamma),
    ("expint", "Ei", expint_rewrite_ei),
    ("expint", "Si", expint_rewrite_si),
    ("expint", "Integral", expint_rewrite_integral),
    ("expint", "Ci", expint_rewrite_si),
    ("expint", "Chi", expint_rewrite_si),
    ("expint", "Shi", expint_rewrite_si),
    ("li", "Li", li_rewrite_li),
    ("li", "Ei", li_rewrite_ei),
    ("li", "uppergamma", li_rewrite_uppergamma),
    ("li", "Si", li_rewrite_si),
    ("li", "Shi", li_rewrite_shi),
    ("li", "hyper", li_rewrite_hyper),
    ("li", "meijerg", li_rewrite_meijerg),
    ("li", "Ci", li_rewrite_si),
    ("li", "Chi", li_rewrite_shi),
    ("Li", "li", li_offset_rewrite_li),
    ("Si", "expint", si_rewrite_expint),
    ("Si", "Integral", si_rewrite_integral),
    ("Si", "sinc", si_rewrite_integral),
    ("Ci", "expint", ci_rewrite_expint),
    ("Ci", "Integral", ci_rewrite_integral),
    ("Shi", "expint", shi_rewrite_expint),
    ("Chi", "expint", chi_rewrite_expint),
    ("fresnels", "erf", fresnels_rewrite_erf),
    ("fresnels", "hyper", fresnels_rewrite_hyper),
    ("fresnels", "meijerg", fresnels_rewrite_meijerg),
    ("fresnels", "Integral", fresnels_rewrite_integral),
    ("fresnelc", "erf", fresnelc_rewrite_erf),
    ("fresnelc", "hyper", fresnelc_rewrite_hyper),
    ("fresnelc", "meijerg", fresnelc_rewrite_meijerg),
    ("fresnelc", "Integral", fresnelc_rewrite_integral),
    ("_erfs", "intractable", _erfs_rewrite_intractable),
    ("_eis", "intractable", _eis_rewrite_intractable),
];

/// The expand hints of this module.
pub(crate) static EXPANDS: &[(&str, &str, ExpandFn)] = &[
    ("erfc", "func", erfc_expand_func),
    ("erfi", "func", erfi_expand_func),
    ("erf2", "func", erf2_expand_func),
    ("expint", "func", expint_expand_func),
];
