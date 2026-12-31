//! `sympy.functions.elementary.hyperbolic`.
//!
//! Here: `HyperbolicFunction`'s `sinh`, `cosh`, `tanh` and `coth` (`eval`,
//! the assumption handlers, `fdiff`, `inverse`, `as_real_imag`,
//! `_eval_conjugate`, `_eval_expand_trig`). Submodules:
//! - `reciprocal`: `ReciprocalHyperbolicFunction`, `csch`, `sech`;
//! - `inverse`: `asinh`, `acosh`, `atanh`, `acoth`, `asech`, `acsch`;
//! - `rewrites`: every `_eval_rewrite_as_<target>`;
//! - `series`: `taylor_term` and the series methods.

mod inverse;
mod reciprocal;
mod rewrites;
mod series;

pub use inverse::{AcoshHead, AcothHead, AcschHead, AsechHead, AsinhHead, AtanhHead};
pub use reciprocal::{CschHead, SechHead};
pub(crate) use rewrites::REWRITES;
pub use series::taylor_term;

use rsympy_num::Int;

use crate::add::add;
use crate::assume::{fuzzy_and, fuzzy_or};
use crate::complexparts::RealImag;
use crate::error::not_ported;
use crate::expand::expr_eval_expand_complex;
use crate::expr::Expr;
use crate::facts::Fact;
use crate::functions::exponential::{argument_index_error, equal_zero};
use crate::functions::trigonometric::imaginary_unit_as_coefficient;
use crate::functions::{
    ExpandFn, FunctionClass, Head, HintValue, Hints, call, call_with, conjugate, cos,
    default_eval_is, sin,
};
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::polys::specialpolys::symmetric_poly;
use crate::power::pow;
use crate::relational::Fuzzy;

fn int(n: i64) -> Expr {
    Expr::integer(n)
}

fn yes(x: Option<bool>) -> bool {
    x == Some(true)
}

fn sqrt(x: &Expr) -> Expr {
    pow(x, &s::half())
}

fn square(x: &Expr) -> Expr {
    ops::pow(x, &int(2))
}

/// `pi*p/q`.
fn pi_times(p: i64, q: i64) -> Expr {
    ops::mul(&s::pi(), &Expr::rational(p, q))
}

/// `pi*I`.
fn i_pi() -> Expr {
    ops::mul(&s::pi(), &s::imaginary_unit())
}

/// `pi*I/2`.
fn half_i_pi() -> Expr {
    ops::div(&i_pi(), &int(2))
}

fn one_arg(cls: C, x: &Expr) -> Expr {
    call(cls, vec![x.clone()])
}

fn sinh(x: &Expr) -> Expr {
    one_arg(C::Sinh, x)
}

fn cosh(x: &Expr) -> Expr {
    one_arg(C::Cosh, x)
}

fn tanh(x: &Expr) -> Expr {
    one_arg(C::Tanh, x)
}

fn coth(x: &Expr) -> Expr {
    one_arg(C::Coth, x)
}

/// `_peeloff_ipi(arg)`: `(rest, m)` with `arg = rest + m*I*pi`, `m` a
/// Rational multiple of 1/2.
pub fn peeloff_ipi(arg: &Expr) -> (Expr, Expr) {
    let ipi = i_pi();
    let mut found = None;
    for a in arg.add_args() {
        if a == ipi {
            found = Some(s::one());
            break;
        } else if a.is_Mul() {
            let (k, p) = crate::mul::as_two_terms(&a);
            if p == ipi && k.is_Rational() {
                found = Some(k);
                break;
            }
        }
    }
    let Some(k) = found else {
        return (arg.clone(), s::zero());
    };
    let m1 = ops::rem(&k, &s::half());
    let m2 = ops::sub(&k, &m1);
    (ops::sub(arg, &ops::mul(&m2, &ipi)), m2)
}

/// The arguments `(re, im)` of `as_real_imag(deep, **hints)` of `sinh`,
/// `cosh`, `tanh` and `coth`, or `Err(result)` for a real argument.
fn split(e: &Expr, deep: bool, hints: &Hints) -> Result<(Expr, Expr), (Expr, Expr)> {
    let x = e.arg(0);
    if yes(x.is_extended_real()) {
        if deep {
            let mut hints = hints.clone();
            hints.set("complex", HintValue::Bool(false));
            return Err((e.expand(deep, &hints), s::zero()));
        }
        return Err((e.clone(), s::zero()));
    }
    Ok(if deep {
        x.expand(deep, hints).as_real_imag()
    } else {
        x.as_real_imag()
    })
}

/// The `x + y` that `_eval_expand_trig(deep, **hints)` splits the argument
/// into (`None`: it does not), and the argument.
fn expand_trig_terms(e: &Expr, hints: &Hints) -> (Expr, Option<(Expr, Expr)>) {
    // the default of the `deep` parameter; the hints passed on lack it
    let mut hints = hints.clone();
    let deep = match hints.pop("deep") {
        Some(HintValue::Bool(b)) => b,
        _ => true,
    };
    let arg = if deep {
        e.arg(0).expand(deep, &hints)
    } else {
        e.arg(0).clone()
    };
    if arg.is_Add() {
        // Add.as_two_terms()
        let tail = crate::add::new_rawargs(&arg, arg.args()[1..].to_vec());
        let xy = (arg.arg(0).clone(), tail);
        return (arg, Some(xy));
    }
    let (coeff, terms) = arg.as_coeff_Mul(true);
    if !coeff.is_cls(C::One) && coeff.is_Integer() && !terms.is_cls(C::One) {
        let y = ops::mul(&ops::sub(&coeff, &s::one()), &terms);
        return (arg, Some((terms, y)));
    }
    (arg, None)
}

/// `.expand(trig=True)`.
fn expand_trig(e: &Expr) -> Expr {
    let mut hints = Hints::default();
    hints.set("trig", HintValue::Bool(true));
    e.expand(true, &hints)
}

/// `sinh._eval_expand_trig(deep, **hints)`.
fn sinh_expand_trig(e: &Expr, hints: &Hints) -> Expr {
    match expand_trig_terms(e, hints) {
        (_, Some((x, y))) => expand_trig(&ops::add(
            &ops::mul(&sinh(&x), &cosh(&y)),
            &ops::mul(&sinh(&y), &cosh(&x)),
        )),
        (arg, None) => sinh(&arg),
    }
}

/// `cosh._eval_expand_trig(deep, **hints)`.
fn cosh_expand_trig(e: &Expr, hints: &Hints) -> Expr {
    match expand_trig_terms(e, hints) {
        (_, Some((x, y))) => expand_trig(&ops::add(
            &ops::mul(&cosh(&x), &cosh(&y)),
            &ops::mul(&sinh(&x), &sinh(&y)),
        )),
        (arg, None) => cosh(&arg),
    }
}

/// `(im % m).is_zero`.
fn multiple_of(im: &Expr, m: &Expr) -> Option<bool> {
    ops::rem(im, m).is_zero()
}

// ---------------------------------------------------------------------------
// sinh

/// The head of `sinh`.
pub struct SinhHead;

impl Head for SinhHead {
    fn class_id(&self) -> C {
        C::Sinh
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        sinh_eval(&args[0])
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex == 1 {
            cosh(e.arg(0))
        } else {
            argument_index_error(e, argindex)
        }
    }

    fn inverse(&self, _e: &Expr, _argindex: usize) -> FunctionClass {
        FunctionClass::Defined(C::Asinh)
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        let x = e.arg(0);
        match e.handler_owner(fact) {
            Some("sinh._eval_is_real") => {
                if yes(x.is_real()) {
                    return Some(true);
                }
                // if `im` is of the form n*pi
                // else, check if it is a number
                multiple_of(&x.as_real_imag().1, &s::pi())
            }
            Some("sinh._eval_is_zero") => {
                let (rest, ipi_mult) = peeloff_ipi(x);
                if yes(rest.is_zero()) {
                    return ipi_mult.is_integer();
                }
                None
            }
            Some("sinh._eval_is_finite") => x.is_finite(),
            Some(o) if o.starts_with("sinh.") => real_or_signed(x, fact),
            _ => default_eval_is(e, fact),
        }
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        Some(sinh(&conjugate(e.arg(0))))
    }

    fn as_real_imag(&self, e: &Expr, deep: bool, hints: &Hints) -> RealImag {
        Some(match split(e, deep, hints) {
            Err(done) => done,
            Ok((re, im)) => (
                ops::mul(&sinh(&re), &cos(&im)),
                ops::mul(&cosh(&re), &sin(&im)),
            ),
        })
    }

    crate::series::hooks::series_hooks! {
        taylor_term = series::taylor_term;
        leading_term = series::leading_term;
    }
}

/// `_eval_is_extended_real`, `_eval_is_positive` and `_eval_is_negative` of
/// `sinh`, `tanh`, `coth` and `csch`.
fn real_or_signed(x: &Expr, fact: Fact) -> Option<bool> {
    if !yes(x.is_extended_real()) {
        return None;
    }
    match fact {
        Fact::ExtendedReal => Some(true),
        Fact::Positive => x.is_positive(),
        Fact::Negative => x.is_negative(),
        _ => unreachable!("no other handler of this kind"),
    }
}

/// `sinh.eval(arg)`.
fn sinh_eval(arg: &Expr) -> Option<Expr> {
    if arg.is_Number() {
        if arg.is_cls(C::NaN) || arg.is_cls(C::Infinity) || arg.is_cls(C::NegativeInfinity) {
            return Some(arg.clone());
        } else if yes(arg.is_zero()) {
            return Some(s::zero());
        } else if yes(arg.is_negative()) {
            return Some(ops::neg(&sinh(&ops::neg(arg))));
        }
        return None;
    }
    if arg.is_cls(C::ComplexInfinity) {
        return Some(s::nan());
    }
    if let Some(i_coeff) = imaginary_unit_as_coefficient(arg) {
        return Some(ops::mul(&s::imaginary_unit(), &sin(&i_coeff)));
    } else if arg.could_extract_minus_sign() {
        return Some(ops::neg(&sinh(&ops::neg(arg))));
    }
    if arg.is_Add() {
        let (x, m) = peeloff_ipi(arg);
        if m.truthy() {
            let m = ops::mul(&ops::mul(&m, &s::pi()), &s::imaginary_unit());
            return Some(ops::add(
                &ops::mul(&sinh(&m), &cosh(&x)),
                &ops::mul(&cosh(&m), &sinh(&x)),
            ));
        }
    }
    if yes(arg.is_zero()) {
        return Some(s::zero());
    }
    let one = s::one();
    let x = arg.args().first()?;
    match arg.cls() {
        C::Asinh => Some(x.clone()),
        C::Acosh => Some(sqrt_product(x)),
        C::Atanh => Some(ops::div(x, &sqrt(&ops::sub(&one, &square(x))))),
        C::Acoth => Some(ops::div(&one, &sqrt_product(x))),
        _ => None,
    }
}

/// `sqrt(x - 1)*sqrt(x + 1)`.
fn sqrt_product(x: &Expr) -> Expr {
    let one = s::one();
    ops::mul(&sqrt(&ops::sub(x, &one)), &sqrt(&ops::add(x, &one)))
}

// ---------------------------------------------------------------------------
// cosh

/// The head of `cosh`.
pub struct CoshHead;

impl Head for CoshHead {
    fn class_id(&self) -> C {
        C::Cosh
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        cosh_eval(&args[0])
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex == 1 {
            sinh(e.arg(0))
        } else {
            argument_index_error(e, argindex)
        }
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        let z = e.arg(0);
        match e.handler_owner(fact) {
            Some("cosh._eval_is_real") => {
                // `cosh(x)` is real for real OR purely imaginary `x`
                if yes(z.is_real()) || yes(z.is_imaginary()) {
                    return Some(true);
                }
                // cosh(a+ib) = cos(b)*cosh(a) + i*sin(b)*sinh(a)
                // the imaginary part can be an expression like n*pi
                // if not, check if the imaginary part is a number
                multiple_of(&z.as_real_imag().1, &s::pi())
            }
            Some("cosh._eval_is_positive") => cosh_sign(z, ops::lt, ops::gt),
            Some("cosh._eval_is_nonnegative") => cosh_sign(z, ops::le, ops::ge),
            Some("cosh._eval_is_finite") => z.is_finite(),
            Some("cosh._eval_is_zero") => {
                let (rest, ipi_mult) = peeloff_ipi(z);
                if ipi_mult.truthy() && yes(rest.is_zero()) {
                    return ops::sub(&ipi_mult, &s::half()).is_integer();
                }
                None
            }
            _ => default_eval_is(e, fact),
        }
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        Some(cosh(&conjugate(e.arg(0))))
    }

    fn as_real_imag(&self, e: &Expr, deep: bool, hints: &Hints) -> RealImag {
        Some(match split(e, deep, hints) {
            Err(done) => done,
            Ok((re, im)) => (
                ops::mul(&cosh(&re), &cos(&im)),
                ops::mul(&sinh(&re), &sin(&im)),
            ),
        })
    }

    crate::series::hooks::series_hooks! {
        taylor_term = series::taylor_term;
        leading_term = series::leading_term;
    }
}

type Compare = fn(&Expr, &Expr) -> Expr;

/// `cosh._eval_is_positive` (`below` is `<`, `above` is `>`) and
/// `_eval_is_nonnegative` (`<=`, `>=`).
fn cosh_sign(z: &Expr, below: Compare, above: Compare) -> Option<bool> {
    // (nothing is known of a multiple of a symbol without assumptions)
    let (_, symbol) = z.as_coeff_Mul(true);
    if symbol
        .symbol_data()
        .is_some_and(|d| d.assumptions0_items() == [("commutative", true)])
    {
        return None;
    }
    let (x, y) = z.as_real_imag();
    let ymod = ops::rem(&y, &ops::mul(&int(2), &s::pi()));

    let yzero = ymod.is_zero();
    // shortcut if ymod is zero
    if yes(yzero) {
        return Some(true);
    }

    let xzero = x.is_zero();
    // shortcut x is not zero
    if xzero == Some(false) {
        return yzero;
    }

    let near = [
        Fuzzy::Sym(below(&ymod, &pi_times(1, 2))).fuzzy_bool(),
        Fuzzy::Sym(above(&ymod, &pi_times(3, 2))).fuzzy_bool(),
    ];
    fuzzy_or([yzero, fuzzy_and([xzero, fuzzy_or(near)])])
}

/// `cosh.eval(arg)`.
fn cosh_eval(arg: &Expr) -> Option<Expr> {
    let one = s::one();
    if arg.is_Number() {
        if arg.is_cls(C::NaN) {
            return Some(s::nan());
        } else if arg.is_cls(C::Infinity) || arg.is_cls(C::NegativeInfinity) {
            return Some(s::infinity());
        } else if yes(arg.is_zero()) {
            return Some(one);
        } else if yes(arg.is_negative()) {
            return Some(cosh(&ops::neg(arg)));
        }
        return None;
    }
    if arg.is_cls(C::ComplexInfinity) {
        return Some(s::nan());
    }
    if let Some(i_coeff) = imaginary_unit_as_coefficient(arg) {
        return Some(cos(&i_coeff));
    } else if arg.could_extract_minus_sign() {
        return Some(cosh(&ops::neg(arg)));
    }
    if arg.is_Add() {
        let (x, m) = peeloff_ipi(arg);
        if m.truthy() {
            let m = ops::mul(&ops::mul(&m, &s::pi()), &s::imaginary_unit());
            return Some(ops::add(
                &ops::mul(&cosh(&m), &cosh(&x)),
                &ops::mul(&sinh(&m), &sinh(&x)),
            ));
        }
    }
    if yes(arg.is_zero()) {
        return Some(one);
    }
    let x = arg.args().first()?;
    match arg.cls() {
        C::Asinh => Some(sqrt(&ops::add(&one, &square(x)))),
        C::Acosh => Some(x.clone()),
        C::Atanh => Some(ops::div(&one, &sqrt(&ops::sub(&one, &square(x))))),
        C::Acoth => Some(ops::div(x, &sqrt_product(x))),
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// tanh

/// The head of `tanh`.
pub struct TanhHead;

impl Head for TanhHead {
    fn class_id(&self) -> C {
        C::Tanh
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        tanh_eval(&args[0])
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex == 1 {
            ops::sub(&s::one(), &square(&tanh(e.arg(0))))
        } else {
            argument_index_error(e, argindex)
        }
    }

    fn inverse(&self, _e: &Expr, _argindex: usize) -> FunctionClass {
        FunctionClass::Defined(C::Atanh)
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        let x = e.arg(0);
        match e.handler_owner(fact) {
            Some("tanh._eval_is_real") => {
                if yes(x.is_real()) {
                    return Some(true);
                }
                let (re, im) = x.as_real_imag();
                let half_pi = pi_times(1, 2);
                // if denom = 0, tanh(arg) = zoo
                if equal_zero(&re) && ops::rem(&im, &s::pi()) == half_pi {
                    return None;
                }
                // check if im is of the form n*pi/2 to make sin(2*im) = 0
                // if not, im could be a number, return False in that case
                multiple_of(&im, &half_pi)
            }
            Some("tanh._eval_is_finite") => {
                let (re, im) = x.as_real_imag();
                let denom = ops::add(&square(&cos(&im)), &square(&sinh(&re)));
                if equal_zero(&denom) {
                    return Some(false);
                } else if denom.is_number() {
                    return Some(true);
                }
                yes(x.is_extended_real()).then_some(true)
            }
            Some("tanh._eval_is_zero") => yes(x.is_zero()).then_some(true),
            Some(o) if o.starts_with("tanh.") => real_or_signed(x, fact),
            _ => default_eval_is(e, fact),
        }
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        Some(tanh(&conjugate(e.arg(0))))
    }

    fn as_real_imag(&self, e: &Expr, deep: bool, hints: &Hints) -> RealImag {
        Some(match split(e, deep, hints) {
            Err(done) => done,
            Ok((re, im)) => {
                let denom = ops::add(&square(&sinh(&re)), &square(&cos(&im)));
                (
                    ops::div(&ops::mul(&sinh(&re), &cosh(&re)), &denom),
                    ops::div(&ops::mul(&sin(&im), &cos(&im)), &denom),
                )
            }
        })
    }

    crate::series::hooks::series_hooks! {
        taylor_term = series::taylor_term;
        leading_term = series::leading_term;
    }
}

/// `tanh.eval(arg)`.
fn tanh_eval(arg: &Expr) -> Option<Expr> {
    let one = s::one();
    if arg.is_Number() {
        if arg.is_cls(C::NaN) {
            return Some(s::nan());
        } else if arg.is_cls(C::Infinity) {
            return Some(one);
        } else if arg.is_cls(C::NegativeInfinity) {
            return Some(s::negative_one());
        } else if yes(arg.is_zero()) {
            return Some(s::zero());
        } else if yes(arg.is_negative()) {
            return Some(ops::neg(&tanh(&ops::neg(arg))));
        }
        return None;
    }
    if arg.is_cls(C::ComplexInfinity) {
        return Some(s::nan());
    }
    let i = s::imaginary_unit();
    if let Some(i_coeff) = imaginary_unit_as_coefficient(arg) {
        if i_coeff.could_extract_minus_sign() {
            let t = one_arg(C::Tan, &ops::neg(&i_coeff));
            return Some(ops::mul(&ops::neg(&i), &t));
        }
        return Some(ops::mul(&i, &one_arg(C::Tan, &i_coeff)));
    } else if arg.could_extract_minus_sign() {
        return Some(ops::neg(&tanh(&ops::neg(arg))));
    }
    if arg.is_Add() {
        let (x, m) = peeloff_ipi(arg);
        if m.truthy() {
            let tanhm = tanh(&ops::mul(&ops::mul(&m, &s::pi()), &i));
            if tanhm.is_cls(C::ComplexInfinity) {
                return Some(coth(&x));
            }
            // tanhm == 0
            return Some(tanh(&x));
        }
    }
    if yes(arg.is_zero()) {
        return Some(s::zero());
    }
    let x = arg.args().first()?;
    match arg.cls() {
        C::Asinh => Some(ops::div(x, &sqrt(&ops::add(&one, &square(x))))),
        C::Acosh => Some(ops::div(&sqrt_product(x), x)),
        C::Atanh => Some(x.clone()),
        C::Acoth => Some(ops::div(&one, x)),
        _ => None,
    }
}

/// `arg = coeff*terms` with an Integer `coeff > 1`, as `_eval_expand_trig`
/// of `tanh` and `coth` asks.
fn integer_multiple(arg: &Expr, rational: bool) -> Option<(i64, Expr)> {
    let (coeff, terms) = arg.as_coeff_Mul(rational);
    let n = coeff.as_int()?;
    if *n <= Int::ONE {
        return None;
    }
    let n = n
        .as_i64()
        .unwrap_or_else(|| not_ported("_eval_expand_trig with a huge coefficient"));
    Some((n, terms))
}

/// `binomial(n, k)` for `0 <= k <= n`.
fn binomial(n: i64, k: i64) -> Expr {
    let b = (1..=k).fold(Int::ONE, |b, i| {
        let b = &b * &Int::from(n - k + i);
        b.floor_div(&Int::from(i)).expect("i is not 0")
    });
    Expr::integer(b)
}

/// `[cls(x, evaluate=False)._eval_expand_trig() for x in arg.args]`.
fn expanded_terms(arg: &Expr, cls: C, f: ExpandFn) -> Vec<Expr> {
    arg.args()
        .iter()
        .map(|x| {
            let e = call_with(cls, vec![x.clone()], Some(false));
            f(&e, &Hints::default())
        })
        .collect()
}

/// `tanh._eval_expand_trig(**hints)`.
fn tanh_expand_trig(e: &Expr, _hints: &Hints) -> Expr {
    let arg = e.arg(0);
    if arg.is_Add() {
        let tx = expanded_terms(arg, C::Tanh, tanh_expand_trig);
        let mut p = [s::zero(), s::zero()]; // [den, num]
        for i in 0..=tx.len() {
            p[i % 2] = ops::add(&p[i % 2], &symmetric_poly(i, &tx));
        }
        return ops::div(&p[1], &p[0]);
    } else if arg.is_Mul()
        && let Some((coeff, terms)) = integer_multiple(arg, false)
    {
        let t = tanh(&terms);
        // nC(range(coeff), k)*T**k
        let sum = |first: i64| {
            let term = |k: i64| ops::mul(&binomial(coeff, k), &ops::pow(&t, &int(k)));
            add((first..=coeff).step_by(2).map(term).collect())
        };
        return ops::div(&sum(1), &sum(0));
    }
    tanh(arg)
}

// ---------------------------------------------------------------------------
// coth

/// The head of `coth`.
pub struct CothHead;

impl Head for CothHead {
    fn class_id(&self) -> C {
        C::Coth
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        coth_eval(&args[0])
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex == 1 {
            ops::div(&s::negative_one(), &square(&sinh(e.arg(0))))
        } else {
            argument_index_error(e, argindex)
        }
    }

    fn inverse(&self, _e: &Expr, _argindex: usize) -> FunctionClass {
        FunctionClass::Defined(C::Acoth)
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        match e.handler_owner(fact) {
            Some(o) if o.starts_with("coth.") => real_or_signed(e.arg(0), fact),
            _ => default_eval_is(e, fact),
        }
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        Some(coth(&conjugate(e.arg(0))))
    }

    fn as_real_imag(&self, e: &Expr, deep: bool, hints: &Hints) -> RealImag {
        Some(match split(e, deep, hints) {
            Err(done) => done,
            Ok((re, im)) => {
                let denom = ops::add(&square(&sinh(&re)), &square(&sin(&im)));
                (
                    ops::div(&ops::mul(&sinh(&re), &cosh(&re)), &denom),
                    ops::div(&ops::mul(&ops::neg(&sin(&im)), &cos(&im)), &denom),
                )
            }
        })
    }

    crate::series::hooks::series_hooks! {
        taylor_term = series::taylor_term;
        leading_term = series::leading_term;
    }
}

/// `coth.eval(arg)`.
fn coth_eval(arg: &Expr) -> Option<Expr> {
    let one = s::one();
    if arg.is_Number() {
        if arg.is_cls(C::NaN) {
            return Some(s::nan());
        } else if arg.is_cls(C::Infinity) {
            return Some(one);
        } else if arg.is_cls(C::NegativeInfinity) {
            return Some(s::negative_one());
        } else if yes(arg.is_zero()) {
            return Some(s::complex_infinity());
        } else if yes(arg.is_negative()) {
            return Some(ops::neg(&coth(&ops::neg(arg))));
        }
        return None;
    }
    if arg.is_cls(C::ComplexInfinity) {
        return Some(s::nan());
    }
    let i = s::imaginary_unit();
    if let Some(i_coeff) = imaginary_unit_as_coefficient(arg) {
        if i_coeff.could_extract_minus_sign() {
            return Some(ops::mul(&i, &one_arg(C::Cot, &ops::neg(&i_coeff))));
        }
        return Some(ops::mul(&ops::neg(&i), &one_arg(C::Cot, &i_coeff)));
    } else if arg.could_extract_minus_sign() {
        return Some(ops::neg(&coth(&ops::neg(arg))));
    }
    if arg.is_Add() {
        let (x, m) = peeloff_ipi(arg);
        if m.truthy() {
            let cothm = coth(&ops::mul(&ops::mul(&m, &s::pi()), &i));
            if cothm.is_cls(C::ComplexInfinity) {
                return Some(coth(&x));
            }
            // cothm == 0
            return Some(tanh(&x));
        }
    }
    if yes(arg.is_zero()) {
        return Some(s::complex_infinity());
    }
    let x = arg.args().first()?;
    match arg.cls() {
        C::Asinh => Some(ops::div(&sqrt(&ops::add(&one, &square(x))), x)),
        C::Acosh => Some(ops::div(x, &sqrt_product(x))),
        C::Atanh => Some(ops::div(&one, x)),
        C::Acoth => Some(x.clone()),
        _ => None,
    }
}

/// `coth._eval_expand_trig(**hints)`.
fn coth_expand_trig(e: &Expr, _hints: &Hints) -> Expr {
    let arg = e.arg(0);
    // Add(*p[0])/Add(*p[1]) for the terms of descending order n, n - 1, ...
    let quotient = |n: usize, term: &dyn Fn(usize) -> Expr| {
        let part = |top: usize| add((0..=top).rev().step_by(2).map(term).collect());
        ops::div(&part(n), &part(n - 1))
    };
    if arg.is_Add() {
        let cx = expanded_terms(arg, C::Coth, coth_expand_trig);
        return quotient(cx.len(), &|i| symmetric_poly(i, &cx));
    } else if arg.is_Mul()
        && let Some((coeff, x)) = integer_multiple(arg, true)
    {
        let c = call_with(C::Coth, vec![x], Some(false));
        return quotient(coeff as usize, &|i| {
            let i = i as i64;
            ops::mul(&binomial(coeff, i), &ops::pow(&c, &int(i)))
        });
    }
    coth(arg)
}

// ---------------------------------------------------------------------------
// expand hints

/// The `_eval_expand_<hint>` methods of this module.
pub(crate) static EXPANDS: &[(&str, &str, ExpandFn)] = &[
    ("sinh", "complex", expr_eval_expand_complex),
    ("cosh", "complex", expr_eval_expand_complex),
    (
        "ReciprocalHyperbolicFunction",
        "complex",
        expr_eval_expand_complex,
    ),
    ("sinh", "trig", sinh_expand_trig),
    ("cosh", "trig", cosh_expand_trig),
    ("tanh", "trig", tanh_expand_trig),
    ("coth", "trig", coth_expand_trig),
    (
        "ReciprocalHyperbolicFunction",
        "trig",
        reciprocal::expand_trig,
    ),
];
