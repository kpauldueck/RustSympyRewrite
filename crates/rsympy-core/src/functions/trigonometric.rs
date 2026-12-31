//! `sympy.functions.elementary.trigonometric`.
//!
//! This file has the shared helpers, `sin`, `cos` and `atan2`; the
//! submodules have `tan` and `cot` (`tan`), `sec`, `csc` and `sinc`
//! (`reciprocal`), the other inverse functions (`inverse`),
//! `_eval_expand_trig` (`expand`), the rewrites (`rewrites`), values in
//! square roots (`special`) and `period`.
//!
//! The series methods are in `series`. Not ported: results that need a
//! Bessel function.

mod series;

pub(crate) mod expand;
mod inverse;
mod period;
mod reciprocal;
mod rewrites;
pub mod special;
mod tan;
mod taylor;

pub use inverse::InverseHead;
pub use period::period;
pub use reciprocal::{ReciprocalHead, SincHead};
pub(crate) use rewrites::{EXPANDS, REWRITES};
pub use tan::{CotHead, TanHead};
pub use taylor::taylor_term;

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
    FunctionClass, Head, HintValue, Hints, arg as argument, call, conjugate, cos, default_eval_is,
    exp, im, log, sin,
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

/// `x**2`.
fn sq(x: &Expr) -> Expr {
    ops::pow(x, &int(2))
}

/// `cls(x)`.
fn one_arg(cls: C, x: &Expr) -> Expr {
    call(cls, vec![x.clone()])
}

macro_rules! constructors {
    ($($name:ident => $cls:ident),* $(,)?) => {
        $(fn $name(x: &Expr) -> Expr {
            one_arg(C::$cls, x)
        })*
    };
}

constructors! {
    tan => Tan, cot => Cot, sec => Sec, csc => Csc, asin => Asin, acos => Acos, atan => Atan,
    acot => Acot, asec => Asec, acsc => Acsc, sinh => Sinh, cosh => Cosh,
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
pub fn peeloff_pi(arg: &Expr) -> (Expr, Expr) {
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

    crate::series::hooks::series_hooks! {
        taylor_term = series::taylor_term;
        nseries = series::nseries;
        leading_term = series::leading_term;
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

/// The part of `sin.eval` and `tan.eval` that moves an AccumBounds by whole
/// periods: its new ends, and whether it meets the points of `sets`.
fn shifted_bounds(arg: &Expr, period: &Expr, sets: &[&[Expr]]) -> (Expr, Expr, Vec<bool>) {
    let (mut min, mut max) = (arg.arg(0).clone(), arg.arg(1).clone());
    let d = call(C::Floor, vec![&min / period]);
    if !min.is_cls(C::NegativeInfinity) {
        min = &min - &d * period;
    }
    if !max.is_cls(C::Infinity) {
        max = &max - &d * period;
    }
    let bounds = crate::accumbounds::new(&min, &max);
    if !crate::accumbounds::is_bounds(&bounds) {
        crate::error::raise(
            crate::error::ErrorKind::AttributeError,
            format!(
                "'{}' object has no attribute 'intersection'",
                bounds.class_name()
            ),
        );
    }
    let meets = sets
        .iter()
        .map(|points| {
            let points = crate::sets::finite_set(points.to_vec());
            crate::accumbounds::intersection(&bounds, &points)
                .is_some_and(|common| !common.is_cls(C::EmptySet))
        })
        .collect();
    (min, max, meets)
}

/// `sin.eval(arg)` of an AccumBounds.
fn sin_bounds(arg: &Expr) -> Expr {
    let top = [pi_times(1, 2), pi_times(5, 2)];
    let bottom = [pi_times(3, 2), pi_times(7, 2)];
    // (SymPy writes 8/2 here, where it has 7/2 above)
    let bottom2 = [pi_times(3, 2), pi_times(8, 2)];
    let (min, max, meets) = shifted_bounds(arg, &pi_times(2, 1), &[&top, &bottom, &bottom2]);
    let ends = |cls| call(cls, vec![sin(&min), sin(&max)]);
    let (lo, hi) = match meets[..] {
        [true, true, _] => return crate::accumbounds::unit(),
        [true, false, _] => (ends(C::Min), s::one()),
        [_, _, true] => (s::negative_one(), ends(C::Max)),
        _ => (ends(C::Min), ends(C::Max)),
    };
    crate::accumbounds::new(&lo, &hi)
}

/// `sin.eval(arg)`.
fn sin_eval(arg: &Expr) -> Option<Expr> {
    if arg.is_Number() {
        if arg.is_cls(C::NaN) {
            return Some(s::nan());
        } else if yes(arg.is_zero()) {
            return Some(s::zero());
        } else if arg.is_cls(C::Infinity) || arg.is_cls(C::NegativeInfinity) {
            return Some(crate::accumbounds::unit());
        }
    }

    if arg.is_cls(C::ComplexInfinity) {
        return Some(s::nan());
    }

    if arg.is_cls(C::AccumulationBounds) {
        return Some(sin_bounds(arg));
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
        (C::Acsc, Some(x)) => Some(ops::div(&one, x)),
        (C::Asec, Some(x)) => Some(sqrt(&ops::sub(&one, &ops::div(&one, &sq(x))))),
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

    crate::series::hooks::series_hooks! {
        taylor_term = series::taylor_term;
        nseries = series::nseries;
        leading_term = series::leading_term;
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
            return Some(crate::accumbounds::unit());
        }
    }

    if arg.is_cls(C::ComplexInfinity) {
        return Some(s::nan());
    }

    if arg.is_cls(C::AccumulationBounds) {
        return Some(sin(&(arg + pi_times(1, 2))));
    }

    if yes(arg.is_extended_real()) && arg.is_finite() == Some(false) {
        return Some(crate::accumbounds::unit());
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
        (C::Acsc, Some(x)) => Some(sqrt(&ops::sub(&one, &inv(&sq(x))))),
        (C::Asec, Some(x)) => Some(inv(x)),
        _ => None,
    }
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
    let (mut y, mut x) = (y.clone(), x.clone());
    atan2_known(&mut y, &mut x).or_else(|| {
        let numbers = x.is_number() && y.is_number();
        numbers.then(|| atan2_log(&y, &x)).flatten()
    })
}

/// `atan2.eval(y, x)` up to its last case, a logarithm for the numbers `y`
/// and `x`, which it may change.
pub(crate) fn atan2_known(y: &mut Expr, x: &mut Expr) -> Option<Expr> {
    let pi = s::pi();
    if x.is_cls(C::NegativeInfinity) {
        if yes(y.is_zero()) {
            // Special case y = 0 because we define Heaviside(0) = 1/2
            return Some(pi);
        }
        let h = call(C::Heaviside, vec![crate::functions::re(y)]);
        let two_pi = ops::mul(&int(2), &pi);
        return Some(ops::sub(&ops::mul(&two_pi, &h), &pi));
    } else if x.is_cls(C::Infinity) {
        return Some(s::zero());
    } else if yes(x.is_imaginary()) && yes(y.is_imaginary()) && x.is_number() && y.is_number() {
        *x = im(x);
        *y = im(y);
    }

    if yes(x.is_extended_real()) && yes(y.is_extended_real()) {
        if yes(x.is_positive()) {
            return Some(atan(&ops::div(y, x)));
        } else if yes(x.is_negative()) {
            if yes(y.is_negative()) {
                return Some(ops::sub(&atan(&ops::div(y, x)), &pi));
            } else if yes(y.is_nonnegative()) {
                return Some(ops::add(&atan(&ops::div(y, x)), &pi));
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
            let h = call(C::Heaviside, vec![x.clone()]);
            return Some(ops::mul(&pi, &ops::sub(&s::one(), &h)));
        }
        if x.is_number() {
            // Piecewise((pi, re(x) < 0), (0, Ne(x, 0)), (S.NaN, True))
            return Some(super::piecewise::piecewise(vec![
                (pi, ops::lt(&super::re(x), &s::zero())),
                (s::zero(), crate::relational::unequality(x, &s::zero())),
                (s::nan(), s::true_()),
            ]));
        }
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

/// `atan2._eval_rewrite_as_atan(y, x)`.
pub(crate) fn atan2_rewrite_atan(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let (y, x) = (&args[0], &args[1]);
    let zero = s::zero();
    let r = sqrt(&(ops::pow(x, &int(2)) + ops::pow(y, &int(2))));
    Some(crate::functions::piecewise::piecewise(vec![
        (
            int(2) * atan(&(y / (x + r))),
            crate::relational::unequality(y, &zero),
        ),
        (s::pi(), ops::lt(&crate::functions::re(x), &zero)),
        (zero.clone(), crate::relational::unequality(x, &zero)),
        (s::nan(), s::true_()),
    ]))
}
