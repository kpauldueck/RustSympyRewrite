//! `sympy.functions.elementary.trigonometric`: `sin`, `cos`, `atan` and
//! `atan2`, which the evaluation of `exp`, `log`, `Abs` and `arg` runs on.
//!
//! Ported: `eval`, the assumption handlers, `fdiff`, `inverse`,
//! `as_real_imag`, `_eval_conjugate` and the rewrites among these classes
//! and to `exp` and `log`. Results that need `AccumBounds`, `Heaviside`,
//! `Piecewise` or a hyperbolic function stop at those.

use rsympy_num::Int;

use crate::assume::fuzzy_not;
use crate::complexparts::RealImag;
use crate::error::not_ported;
use crate::expr::Expr;
use crate::exprtools::py_gt;
use crate::facts::Fact;
use crate::functions::complexes::as_coefficient;
use crate::functions::exponential::argument_index_error;
use crate::functions::{
    FunctionClass, Head, HintValue, Hints, arg as argument, call, call_with, conjugate, cos,
    default_eval_is, exp, im, log, sin,
};
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::ops;
use crate::power::pow;

fn int(n: i64) -> Expr {
    Expr::integer(n)
}

fn yes(x: Option<bool>) -> bool {
    x == Some(true)
}

fn sqrt(x: &Expr) -> Expr {
    pow(x, &s::half())
}

/// `pi*p/q`.
fn pi_times(p: i64, q: i64) -> Expr {
    ops::mul(&s::pi(), &Expr::rational(p, q))
}

fn atan(x: &Expr) -> Expr {
    call(C::Atan, vec![x.clone()])
}

/// `_imaginary_unit_as_coefficient(arg)`.
pub(crate) fn imaginary_unit_as_coefficient(arg: &Expr) -> Option<Expr> {
    if arg.is_Float() {
        return None;
    }
    as_coefficient(arg, &s::imaginary_unit())
}

/// `_peeloff_pi(arg)`: `(rest, n)` with `arg = rest + n*pi` and `2*n` an
/// integer.
fn peeloff_pi(arg: &Expr) -> (Expr, Expr) {
    let mut pi_coeff = s::zero();
    let mut rest_terms = Vec::new();
    for a in arg.add_args() {
        let k = a.coeff(&s::pi(), 1, false);
        if k.truthy() && yes(k.is_rational()) {
            pi_coeff = ops::add(&pi_coeff, &k);
        } else {
            rest_terms.push(a);
        }
    }

    if pi_coeff.is_cls(C::Zero) {
        return (arg.clone(), s::zero());
    }

    let m1 = ops::rem(&pi_coeff, &s::half());
    let m2 = ops::sub(&pi_coeff, &m1);
    if yes(m2.is_integer())
        || (yes(ops::mul(&int(2), &m2).is_integer()) && m2.is_even() == Some(false))
    {
        rest_terms.push(ops::mul(&m1, &s::pi()));
        return (crate::add::add(rest_terms), m2);
    }
    (arg.clone(), s::zero())
}

/// `_pi_coeff(arg)`: `c` with `arg == c*pi`, `c` normalized to the range
/// `[0, 2)` where it is a rational times an integer.
pub(crate) fn pi_coeff(arg: &Expr) -> Option<Expr> {
    if arg.is_cls(C::Pi) {
        return Some(s::one());
    } else if !arg.truthy() {
        return Some(s::zero());
    } else if arg.is_Mul() {
        let mut cx = arg.coeff(&s::pi(), 1, false);
        if cx.truthy() {
            let (mut c, x) = cx.as_coeff_Mul(false); // pi is not included as coeff
            if c.is_Float() {
                // recast exact binary fractions to Rationals
                let f = ops::rem(&ops::abs(&c), &s::one());
                if f.truthy() {
                    // p = -int(round(log(f, 2).evalf()))
                    let p = -(crate::numbers::number_float(&f).log2().round_ties_even() as i64);
                    let m = Expr::integer(Int::small(2).pow(p.max(0) as u64));
                    let cm = ops::mul(&c, &m);
                    let i = crate::numbers::number_int(&cm).expect("a finite Float");
                    if crate::numbers::equal_valued(&Expr::integer(i.clone()), &cm) {
                        c = Expr::rational(i, m.p());
                        cx = ops::mul(&c, &x);
                    }
                } else {
                    c = Expr::integer(crate::numbers::number_int(&c).expect("a finite Float"));
                    cx = ops::mul(&c, &x);
                }
            }
            if yes(x.is_integer()) {
                let c2 = ops::rem(&c, &int(2));
                if c2.is_cls(C::One) {
                    return Some(x);
                } else if !c2.truthy() {
                    if x.is_even().is_some() {
                        // known parity
                        return Some(s::zero());
                    }
                    return Some(int(2));
                } else {
                    return Some(ops::mul(&c2, &x));
                }
            }
            return Some(cx);
        }
    } else if yes(arg.is_zero()) {
        return Some(s::zero());
    }
    None
}

// ---------------------------------------------------------------------------
// TrigonometricFunction

/// `TrigonometricFunction._eval_is_rational` and `_eval_is_algebraic`.
fn trig_eval_is(e: &Expr, fact: Fact) -> Option<bool> {
    let owner = e.handler_owner(fact);
    if !owner.is_some_and(|o| o.starts_with("TrigonometricFunction.")) {
        return default_eval_is(e, fact);
    }
    let v = call(e.cls(), e.args().to_vec());
    let same = v.is_cls(e.cls());
    let x = e.arg(0);
    match owner {
        Some("TrigonometricFunction._eval_is_rational") => {
            if !same {
                return v.is_rational();
            }
            let a = v.arg(0);
            (yes(a.is_rational()) && yes(fuzzy_not(a.is_zero()))).then_some(false)
        }
        Some("TrigonometricFunction._eval_is_algebraic") => {
            if !same {
                return v.is_algebraic();
            }
            if yes(fuzzy_not(x.is_zero())) && yes(x.is_algebraic()) {
                return Some(false);
            }
            pi_coeff(x)
                .is_some_and(|c| yes(c.is_rational()))
                .then_some(true)
        }
        _ => default_eval_is(e, fact),
    }
}

/// `TrigonometricFunction._as_real_imag(deep, **hints)`.
fn trig_as_real_imag(e: &Expr, deep: bool, hints: &Hints) -> (Expr, Expr) {
    let x = e.arg(0);
    if yes(x.is_extended_real()) {
        if deep {
            let mut hints = hints.clone();
            hints.set("complex", HintValue::Bool(false));
            return (x.expand(deep, &hints), s::zero());
        }
        return (x.clone(), s::zero());
    }
    if deep {
        x.expand(deep, hints).as_real_imag()
    } else {
        x.as_real_imag()
    }
}

/// `TrigonometricFunction._eval_expand_complex(**hints)`.
pub(crate) fn trig_expand_complex(e: &Expr, hints: &Hints) -> Expr {
    crate::expand::expr_eval_expand_complex(e, hints)
}

fn cosh(x: &Expr) -> Expr {
    call(C::Cosh, vec![x.clone()])
}

fn sinh(x: &Expr) -> Expr {
    call(C::Sinh, vec![x.clone()])
}

// ---------------------------------------------------------------------------
// sin

/// The head of `sin`.
pub struct SinHead;

impl Head for SinHead {
    fn class_id(&self) -> C {
        C::Sin
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        sin_eval(&args[0])
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex == 1 {
            cos(e.arg(0))
        } else {
            argument_index_error(e, argindex)
        }
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        let x = e.arg(0);
        match e.handler_owner(fact) {
            Some("sin._eval_is_zero") => {
                let (rest, pi_mult) = peeloff_pi(x);
                if yes(rest.is_zero()) {
                    return pi_mult.is_integer();
                }
                None
            }
            Some(o) if o.starts_with("sin.") => real_or_complex(x, fact),
            _ => trig_eval_is(e, fact),
        }
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        Some(sin(&conjugate(e.arg(0))))
    }

    fn as_real_imag(&self, e: &Expr, deep: bool, hints: &Hints) -> RealImag {
        let (re, im) = trig_as_real_imag(e, deep, hints);
        Some((
            ops::mul(&sin(&re), &cosh(&im)),
            ops::mul(&cos(&re), &sinh(&im)),
        ))
    }
}

/// `_eval_is_extended_real`, `_eval_is_finite`, `_eval_is_complex` of `sin`
/// and `cos`.
fn real_or_complex(x: &Expr, fact: Fact) -> Option<bool> {
    let v = match fact {
        Fact::ExtendedReal | Fact::Finite => yes(x.is_extended_real()),
        Fact::Complex => yes(x.is_extended_real()) || yes(x.is_complex()),
        _ => unreachable!("sin and cos have no other handler"),
    };
    v.then_some(true)
}

/// `sin.eval(arg)`.
fn sin_eval(arg: &Expr) -> Option<Expr> {
    if arg.is_Number() {
        if arg.is_cls(C::NaN) {
            return Some(s::nan());
        } else if yes(arg.is_zero()) {
            return Some(s::zero());
        } else if arg.is_cls(C::Infinity) || arg.is_cls(C::NegativeInfinity) {
            not_ported("sin.eval: AccumBounds(-1, 1)");
        }
    }

    if arg.is_cls(C::ComplexInfinity) {
        return Some(s::nan());
    }

    if arg.is_cls(C::AccumulationBounds) {
        not_ported("sin.eval of AccumBounds");
    }

    if arg.could_extract_minus_sign() {
        return Some(ops::neg(&sin(&ops::neg(arg))));
    }

    if let Some(i_coeff) = imaginary_unit_as_coefficient(arg) {
        return Some(ops::mul(&s::imaginary_unit(), &sinh(&i_coeff)));
    }

    if let Some(pi_coeff) = pi_coeff(arg) {
        if yes(pi_coeff.is_integer()) {
            return Some(s::zero());
        }

        if yes(ops::mul(&int(2), &pi_coeff).is_integer()) {
            // is_even-case handled above as then pi_coeff.is_integer,
            // so check if known to be not even
            if pi_coeff.is_even() == Some(false) {
                return Some(ops::pow(
                    &s::negative_one(),
                    &ops::sub(&pi_coeff, &s::half()),
                ));
            }
        }

        if !pi_coeff.is_Rational() {
            let narg = ops::mul(&pi_coeff, &s::pi());
            return (narg != *arg).then(|| sin(&narg));
        }

        // https://github.com/sympy/sympy/issues/6048
        // transform a sine to a cosine, to avoid redundant code
        let one = s::one();
        let x = ops::rem(&pi_coeff, &int(2));
        if py_gt(&x, &one) {
            return Some(ops::neg(&sin(&ops::mul(&ops::rem(&x, &one), &s::pi()))));
        }
        if py_gt(&ops::mul(&int(2), &x), &one) {
            return Some(sin(&ops::mul(&ops::sub(&one, &x), &s::pi())));
        }
        let c = ops::rem(&ops::add(&pi_coeff, &Expr::rational(3, 2)), &int(2));
        let result = cos(&ops::mul(&c, &s::pi()));
        if !result.is_cls(C::Cos) {
            return Some(result);
        }
        let narg = ops::mul(&pi_coeff, &s::pi());
        return (narg != *arg).then(|| sin(&narg));
    }

    if arg.is_Add() {
        let (x, m) = peeloff_pi(arg);
        if m.truthy() {
            let m = ops::mul(&m, &s::pi());
            return Some(ops::add(
                &ops::mul(&sin(&m), &cos(&x)),
                &ops::mul(&cos(&m), &sin(&x)),
            ));
        }
    }

    if yes(arg.is_zero()) {
        return Some(s::zero());
    }

    let one = s::one();
    let x = arg.args().first();
    let sq = |x: &Expr| ops::pow(x, &int(2));
    match (arg.cls(), x) {
        (C::Asin, Some(x)) => Some(x.clone()),
        (C::Atan, Some(x)) => Some(ops::div(x, &sqrt(&ops::add(&one, &sq(x))))),
        (C::Atan2, Some(y)) => {
            let x = arg.arg(1);
            Some(ops::div(y, &sqrt(&ops::add(&sq(x), &sq(y)))))
        }
        (C::Acos, Some(x)) => Some(sqrt(&ops::sub(&one, &sq(x)))),
        (C::Acot, Some(x)) => {
            let r = sqrt(&ops::add(&one, &ops::div(&one, &sq(x))));
            Some(ops::div(&one, &ops::mul(&r, x)))
        }
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// cos

/// The head of `cos`.
pub struct CosHead;

impl Head for CosHead {
    fn class_id(&self) -> C {
        C::Cos
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        cos_eval(&args[0])
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex == 1 {
            ops::neg(&sin(e.arg(0)))
        } else {
            argument_index_error(e, argindex)
        }
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        let x = e.arg(0);
        match e.handler_owner(fact) {
            Some("cos._eval_is_zero") => {
                let (rest, pi_mult) = peeloff_pi(x);
                if yes(rest.is_zero()) && pi_mult.truthy() {
                    return ops::sub(&pi_mult, &s::half()).is_integer();
                }
                None
            }
            Some(o) if o.starts_with("cos.") => real_or_complex(x, fact),
            _ => trig_eval_is(e, fact),
        }
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        Some(cos(&conjugate(e.arg(0))))
    }

    fn as_real_imag(&self, e: &Expr, deep: bool, hints: &Hints) -> RealImag {
        let (re, im) = trig_as_real_imag(e, deep, hints);
        Some((
            ops::mul(&cos(&re), &cosh(&im)),
            ops::mul(&ops::neg(&sin(&re)), &sinh(&im)),
        ))
    }
}

/// `_table2()`: `cos(pi*p/q)` as a sum of the angles `pi*p/a` and `pi*p/b`.
fn table2(q: i64) -> Option<(i64, i64)> {
    Some(match q {
        12 => (3, 4),
        20 => (4, 5),
        30 => (5, 6),
        15 => (6, 10),
        24 => (6, 8),
        40 => (8, 10),
        60 => (20, 30),
        120 => (40, 60),
        _ => return None,
    })
}

/// `cos.eval(arg)`.
fn cos_eval(arg: &Expr) -> Option<Expr> {
    let one = s::one();
    if arg.is_Number() {
        if arg.is_cls(C::NaN) {
            return Some(s::nan());
        } else if yes(arg.is_zero()) {
            return Some(one);
        } else if arg.is_cls(C::Infinity) || arg.is_cls(C::NegativeInfinity) {
            not_ported("cos.eval: AccumBounds(-1, 1)");
        }
    }

    if arg.is_cls(C::ComplexInfinity) {
        return Some(s::nan());
    }

    if arg.is_cls(C::AccumulationBounds) {
        not_ported("cos.eval of AccumBounds");
    }

    if yes(arg.is_extended_real()) && arg.is_finite() == Some(false) {
        not_ported("cos.eval: AccumBounds(-1, 1)");
    }

    if arg.could_extract_minus_sign() {
        return Some(cos(&ops::neg(arg)));
    }

    if let Some(i_coeff) = imaginary_unit_as_coefficient(arg) {
        return Some(cosh(&i_coeff));
    }

    if let Some(pi_coeff) = pi_coeff(arg) {
        if yes(pi_coeff.is_integer()) {
            return Some(ops::pow(&s::negative_one(), &pi_coeff));
        }

        if yes(ops::mul(&int(2), &pi_coeff).is_integer()) && pi_coeff.is_even() == Some(false) {
            // is_even-case handled above as then pi_coeff.is_integer,
            // so check if known to be not even
            return Some(s::zero());
        }

        if !pi_coeff.is_Rational() {
            let narg = ops::mul(&pi_coeff, &s::pi());
            return (narg != *arg).then(|| cos(&narg));
        }

        // cosine formula #####################
        // https://github.com/sympy/sympy/issues/6048
        let q = pi_coeff.q();
        let p = pi_coeff.p().py_mod(&(&q * &Int::small(2))).expect("q > 0");
        if p > q {
            let narg = ops::mul(&ops::sub(&pi_coeff, &one), &s::pi());
            return Some(ops::neg(&cos(&narg)));
        }
        if &p * &Int::small(2) > q {
            let narg = ops::mul(&ops::sub(&one, &pi_coeff), &s::pi());
            return Some(ops::neg(&cos(&narg)));
        }

        // If nested sqrt's are worse than un-evaluation
        // you can require q to be in (1, 2, 3, 4, 6, 12)
        // q <= 12, q=15, q=20, q=24, q=30, q=40, q=60, q=120 return
        // expressions with 2 or fewer sqrt nestings.
        let q = q.as_i64().filter(|&q| q <= 120)?;
        let p = Expr::integer(p);
        if let Some((a, b)) = table2(q) {
            let part = |k: i64| ops::div(&ops::mul(&p, &s::pi()), &int(k));
            let (a, b) = (part(a), part(b));
            let (nvala, nvalb) = (cos(&a), cos(&b));
            let half_pi = pi_times(1, 2);
            return Some(ops::add(
                &ops::mul(&nvala, &nvalb),
                &ops::mul(&cos(&ops::sub(&half_pi, &a)), &cos(&ops::sub(&half_pi, &b))),
            ));
        }

        if q > 12 {
            return None;
        }

        // chebyshevt(p, cts).expand(), with 0 < p < q/2: p is 1 or 2
        if q == 3 || q == 5 {
            let cts = if q == 3 {
                s::half()
            } else {
                ops::div(&ops::add(&sqrt(&int(5)), &one), &int(4))
            };
            let v = if pi_coeff.p().is_one() {
                cts
            } else {
                // chebyshevt(2, x) = 2*x**2 - 1
                ops::sub(&ops::mul(&int(2), &ops::pow(&cts, &int(2))), &one)
            };
            return Some(v.expand(true, &Hints::default()));
        }

        if q % 2 == 0 {
            let nval = cos(&ops::mul(&ops::mul(&pi_coeff, &int(2)), &s::pi()));
            // x = (2*pi_coeff + 1)/2, 0 < pi_coeff < 1/2:
            // sign_cos = (-1)**int(abs(x)) = 1
            return Some(sqrt(&ops::div(&ops::add(&one, &nval), &int(2))));
        }
        return None;
    }

    if arg.is_Add() {
        let (x, m) = peeloff_pi(arg);
        if m.truthy() {
            let m = ops::mul(&m, &s::pi());
            return Some(ops::sub(
                &ops::mul(&cos(&m), &cos(&x)),
                &ops::mul(&sin(&m), &sin(&x)),
            ));
        }
    }

    if yes(arg.is_zero()) {
        return Some(one);
    }

    let x = arg.args().first();
    let sq = |x: &Expr| ops::pow(x, &int(2));
    let inv = |x: &Expr| ops::div(&one, x);
    match (arg.cls(), x) {
        (C::Acos, Some(x)) => Some(x.clone()),
        (C::Atan, Some(x)) => Some(inv(&sqrt(&ops::add(&one, &sq(x))))),
        (C::Atan2, Some(y)) => {
            let x = arg.arg(1);
            Some(ops::div(x, &sqrt(&ops::add(&sq(x), &sq(y)))))
        }
        (C::Asin, Some(x)) => Some(sqrt(&ops::sub(&one, &sq(x)))),
        (C::Acot, Some(x)) => Some(inv(&sqrt(&ops::add(&one, &inv(&sq(x)))))),
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// rewrites of sin and cos

/// `arg.func(arg.args[0]).rewrite(exp)` for a trigonometric or hyperbolic
/// `arg` in `sin._eval_rewrite_as_exp` and `cos._eval_rewrite_as_exp`.
fn rewrite_inner(arg: &Expr) -> Expr {
    if arg.is_a(Tag::TrigonometricFunction) || arg.is_a(Tag::HyperbolicFunction) {
        not_ported("_eval_rewrite_as_exp of a nested trigonometric function (rewrite)");
    }
    arg.clone()
}

/// `sin._eval_rewrite_as_exp(arg)`.
pub(crate) fn sin_rewrite_exp(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let a = rewrite_inner(&args[0]);
    let i = s::imaginary_unit();
    let (p, m) = (ops::mul(&a, &i), ops::mul(&ops::neg(&a), &i));
    Some(ops::div(
        &ops::sub(&exp(&p), &exp(&m)),
        &ops::mul(&int(2), &i),
    ))
}

/// `cos._eval_rewrite_as_exp(arg)`.
pub(crate) fn cos_rewrite_exp(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let a = rewrite_inner(&args[0]);
    let i = s::imaginary_unit();
    let (p, m) = (ops::mul(&a, &i), ops::mul(&ops::neg(&a), &i));
    Some(ops::div(&ops::add(&exp(&p), &exp(&m)), &int(2)))
}

/// `sin._eval_rewrite_as_cos(arg)`: `cos(arg - pi/2, evaluate=False)`.
pub(crate) fn sin_rewrite_cos(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let a = ops::sub(&args[0], &pi_times(1, 2));
    Some(call_with(C::Cos, vec![a], Some(false)))
}

/// `cos._eval_rewrite_as_sin(arg)`: `sin(arg + pi/2, evaluate=False)`.
pub(crate) fn cos_rewrite_sin(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let a = ops::add(&args[0], &pi_times(1, 2));
    Some(call_with(C::Sin, vec![a], Some(false)))
}

/// `x**I` and `x**-I` for `arg = log(x)`.
fn powers_of_log(arg: &Expr) -> Option<(Expr, Expr)> {
    let x = arg.is_cls(C::Log).then(|| arg.arg(0))?;
    let i = s::imaginary_unit();
    Some((ops::pow(x, &i), ops::pow(x, &ops::neg(&i))))
}

/// `sin._eval_rewrite_as_Pow(log(x))`: `I*x**-I/2 - I*x**I/2`.
pub(crate) fn sin_rewrite_pow(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let (p, m) = powers_of_log(&args[0])?;
    let i = s::imaginary_unit();
    let part = |v: &Expr| ops::div(&ops::mul(&i, v), &int(2));
    Some(ops::sub(&part(&m), &part(&p)))
}

/// `cos._eval_rewrite_as_Pow(log(x))`: `x**I/2 + x**-I/2`.
pub(crate) fn cos_rewrite_pow(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let (p, m) = powers_of_log(&args[0])?;
    Some(ops::add(&ops::div(&p, &int(2)), &ops::div(&m, &int(2))))
}

// ---------------------------------------------------------------------------
// atan

/// The head of `atan`.
pub struct AtanHead;

impl Head for AtanHead {
    fn class_id(&self) -> C {
        C::Atan
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        atan_eval(&args[0])
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex == 1 {
            let d = ops::add(&s::one(), &ops::pow(e.arg(0), &int(2)));
            ops::div(&s::one(), &d)
        } else {
            argument_index_error(e, argindex)
        }
    }

    fn inverse(&self, _e: &Expr, _argindex: usize) -> FunctionClass {
        FunctionClass::Defined(C::Tan)
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        let x = e.arg(0);
        match e.handler_owner(fact) {
            Some("atan._eval_is_rational") => {
                let v = atan(x);
                if v.is_cls(C::Atan) {
                    yes(v.arg(0).is_rational()).then_some(false)
                } else {
                    v.is_rational()
                }
            }
            Some("atan._eval_is_positive") => x.is_extended_positive(),
            Some("atan._eval_is_nonnegative") => x.is_extended_nonnegative(),
            Some("atan._eval_is_zero") => x.is_zero(),
            Some("atan._eval_is_real") => x.is_extended_real(),
            _ => default_eval_is(e, fact),
        }
    }
}

/// `InverseTrigonometricFunction._atan_table()[arg]`.
fn atan_table(arg: &Expr) -> Option<Expr> {
    // Only keys with could_extract_minus_sign() == False
    // are actually needed.
    crate::ctx::with_evaluate(true, || {
        let (s2, s3) = (sqrt(&int(2)), sqrt(&int(3)));
        let s5 = |n: i64, d: i64| ops::mul(&Expr::rational(n, d), &sqrt(&int(5)));
        if arg.is_Add() {
            let table = [
                (ops::sub(&s2, &int(1)), (1, 8)),
                (ops::sub(&int(1), &s2), (-1, 8)),
                (ops::add(&int(1), &s2), (3, 8)),
                (ops::sub(&int(2), &s3), (1, 12)),
                (ops::sub(&s3, &int(2)), (-1, 12)),
                (ops::add(&int(2), &s3), (5, 12)),
            ];
            return table
                .iter()
                .find(|(k, _)| k == arg)
                .map(|(_, (p, q))| pi_times(*p, *q));
        }
        if !(arg.is_Mul() || arg.is_Pow()) {
            return None;
        }
        let table = [
            (ops::div(&s3, &int(3)), (1, 6)),
            (s3, (1, 3)),
            (sqrt(&ops::add(&int(5), &s5(-2, 1))), (1, 5)),
            (sqrt(&ops::add(&int(5), &s5(2, 1))), (2, 5)),
            (sqrt(&ops::add(&int(1), &s5(-2, 5))), (1, 10)),
            (sqrt(&ops::add(&int(1), &s5(2, 5))), (3, 10)),
        ];
        table
            .iter()
            .find(|(k, _)| k == arg)
            .map(|(_, (p, q))| pi_times(*p, *q))
    })
}

/// `atan.eval(arg)`.
fn atan_eval(arg: &Expr) -> Option<Expr> {
    if arg.is_Number() {
        if arg.is_cls(C::NaN) {
            return Some(s::nan());
        } else if arg.is_cls(C::Infinity) {
            return Some(pi_times(1, 2));
        } else if arg.is_cls(C::NegativeInfinity) {
            return Some(pi_times(-1, 2));
        } else if yes(arg.is_zero()) {
            return Some(s::zero());
        } else if arg.is_cls(C::One) {
            return Some(pi_times(1, 4));
        } else if arg.is_cls(C::NegativeOne) {
            return Some(pi_times(-1, 4));
        }
    }

    if arg.is_cls(C::ComplexInfinity) {
        not_ported("atan.eval: AccumBounds(-pi/2, pi/2)");
    }

    if arg.could_extract_minus_sign() {
        return Some(ops::neg(&atan(&ops::neg(arg))));
    }

    if arg.is_number()
        && let Some(v) = atan_table(arg)
    {
        return Some(v);
    }

    if let Some(i_coeff) = imaginary_unit_as_coefficient(arg) {
        let v = call(C::Atanh, vec![i_coeff]);
        return Some(ops::mul(&s::imaginary_unit(), &v));
    }

    if yes(arg.is_zero()) {
        return Some(s::zero());
    }

    if (arg.is_cls(C::Tan) || arg.is_cls(C::Cot)) && arg.arg(0).is_comparable() {
        let pi = s::pi();
        let half_pi = pi_times(1, 2);
        let mut ang = if arg.is_cls(C::Tan) {
            ops::rem(arg.arg(0), &pi) // restrict to [0,pi)
        } else {
            // atan(x) + acot(x) = pi/2
            ops::sub(&half_pi, &call(C::Acot, vec![arg.clone()]))
        };
        if py_gt(&ang, &half_pi) {
            // restrict to [-pi/2,pi/2]
            ang = ops::sub(&ang, &pi);
        }
        return Some(ang);
    }
    None
}

/// `atan._eval_rewrite_as_log(x)`: `I/2*(log(1 - I*x) - log(1 + I*x))`.
pub(crate) fn atan_rewrite_log(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let i = s::imaginary_unit();
    let ix = ops::mul(&i, &args[0]);
    let d = ops::sub(
        &log(&ops::sub(&s::one(), &ix)),
        &log(&ops::add(&s::one(), &ix)),
    );
    Some(ops::mul(&ops::div(&i, &int(2)), &d))
}

// ---------------------------------------------------------------------------
// atan2

/// The head of `atan2`.
pub struct Atan2Head;

impl Head for Atan2Head {
    fn class_id(&self) -> C {
        C::Atan2
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        atan2_eval(&args[0], &args[1])
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        let (y, x) = (e.arg(0), e.arg(1));
        let d = ops::add(&ops::pow(x, &int(2)), &ops::pow(y, &int(2)));
        match argindex {
            1 => ops::div(x, &d),
            2 => ops::div(&ops::neg(y), &d),
            _ => argument_index_error(e, argindex),
        }
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        match e.handler_owner(fact) {
            // self.args[0].is_extended_real and self.args[1].is_extended_real
            Some("atan2._eval_is_extended_real") => match e.arg(0).is_extended_real() {
                Some(true) => e.arg(1).is_extended_real(),
                falsy => falsy,
            },
            _ => default_eval_is(e, fact),
        }
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        Some(call(
            C::Atan2,
            vec![conjugate(e.arg(0)), conjugate(e.arg(1))],
        ))
    }

    fn eval_evalf(&self, e: &Expr, prec: i64) -> Option<Expr> {
        if yes(e.arg(1).is_extended_real()) && yes(e.arg(0).is_extended_real()) {
            return crate::functions::application::function_eval_evalf(self, e, prec);
        }
        None
    }
}

/// `atan2.eval(y, x)`.
fn atan2_eval(y: &Expr, x: &Expr) -> Option<Expr> {
    let pi = s::pi();
    let (mut y, mut x) = (y.clone(), x.clone());
    if x.is_cls(C::NegativeInfinity) {
        if yes(y.is_zero()) {
            // Special case y = 0 because we define Heaviside(0) = 1/2
            return Some(pi);
        }
        let h = call(C::Heaviside, vec![crate::functions::re(&y)]);
        let two_pi = ops::mul(&int(2), &pi);
        return Some(ops::sub(&ops::mul(&two_pi, &h), &pi));
    } else if x.is_cls(C::Infinity) {
        return Some(s::zero());
    } else if yes(x.is_imaginary()) && yes(y.is_imaginary()) && x.is_number() && y.is_number() {
        x = im(&x);
        y = im(&y);
    }

    if yes(x.is_extended_real()) && yes(y.is_extended_real()) {
        if yes(x.is_positive()) {
            return Some(atan(&ops::div(&y, &x)));
        } else if yes(x.is_negative()) {
            if yes(y.is_negative()) {
                return Some(ops::sub(&atan(&ops::div(&y, &x)), &pi));
            } else if yes(y.is_nonnegative()) {
                return Some(ops::add(&atan(&ops::div(&y, &x)), &pi));
            }
        } else if yes(x.is_zero()) {
            if yes(y.is_positive()) {
                return Some(pi_times(1, 2));
            } else if yes(y.is_negative()) {
                return Some(pi_times(-1, 2));
            } else if yes(y.is_zero()) {
                return Some(s::nan());
            }
        }
    }
    if yes(y.is_zero()) {
        if yes(x.is_extended_nonzero()) {
            let h = call(C::Heaviside, vec![x]);
            return Some(ops::mul(&pi, &ops::sub(&s::one(), &h)));
        }
        if x.is_number() {
            // Piecewise((pi, re(x) < 0), (0, Ne(x, 0)), (S.NaN, True))
            return Some(super::piecewise::piecewise(vec![
                (pi, ops::lt(&super::re(&x), &s::zero())),
                (s::zero(), crate::relational::unequality(&x, &s::zero())),
                (s::nan(), s::true_()),
            ]));
        }
    }
    if x.is_number() && y.is_number() {
        return atan2_log(&y, &x);
    }
    None
}

/// `-I*log((x + I*y)/sqrt(x**2 + y**2))`.
fn atan2_log(y: &Expr, x: &Expr) -> Option<Expr> {
    let i = s::imaginary_unit();
    let n = ops::add(x, &ops::mul(&i, y));
    let d = sqrt(&ops::add(&ops::pow(x, &int(2)), &ops::pow(y, &int(2))));
    Some(ops::mul(&ops::neg(&i), &log(&ops::div(&n, &d))))
}

/// `atan2._eval_rewrite_as_log(y, x)`.
pub(crate) fn atan2_rewrite_log(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    atan2_log(&args[0], &args[1])
}

/// `atan2._eval_rewrite_as_arg(y, x)`.
pub(crate) fn atan2_rewrite_arg(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let (y, x) = (&args[0], &args[1]);
    let i = s::imaginary_unit();
    if yes(x.is_extended_real()) && yes(y.is_extended_real()) {
        return Some(argument(&ops::add(x, &ops::mul(y, &i))));
    }
    let n = ops::add(x, &ops::mul(&i, y));
    let d = ops::add(&ops::pow(x, &int(2)), &ops::pow(y, &int(2)));
    let l = log(&ops::div(&ops::abs(&n), &sqrt(&ops::abs(&d))));
    Some(ops::sub(
        &argument(&ops::div(&n, &sqrt(&d))),
        &ops::mul(&i, &l),
    ))
}
