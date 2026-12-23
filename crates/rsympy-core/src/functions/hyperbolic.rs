//! `sympy.functions.elementary.hyperbolic`: `sinh`, `cosh`, `tanh` and
//! `atanh`, which `sin`, `cos`, `atan`, `exp.as_real_imag` and their like
//! return at complex arguments.
//!
//! Ported: `eval`, the assumption handlers, `fdiff`, `inverse`,
//! `as_real_imag`, `_eval_conjugate`, `_eval_expand_complex`,
//! `_eval_expand_trig` of `sinh` and `cosh`, and the rewrites among these
//! classes and to `exp` and `log`. Taylor terms (`bernoulli`) and series are
//! not.

use crate::assume::{fuzzy_and, fuzzy_not, fuzzy_or};
use crate::complexparts::RealImag;
use crate::error::not_ported;
use crate::expr::Expr;
use crate::facts::Fact;
use crate::functions::exponential::{argument_index_error, equal_zero, match_real_imag};
use crate::functions::trigonometric::imaginary_unit_as_coefficient;
use crate::functions::{
    FunctionClass, Head, HintValue, Hints, call, call_with, conjugate, cos, default_eval_is, exp,
    log, sin,
};
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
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

/// `_peeloff_ipi(arg)`: `(rest, m)` with `arg = rest + m*I*pi`, `m` a
/// Rational multiple of 1/2.
fn peeloff_ipi(arg: &Expr) -> (Expr, Expr) {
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
/// `cosh` and `tanh`, or `Err(result)` for a real argument.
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
pub(crate) fn sinh_expand_trig(e: &Expr, hints: &Hints) -> Expr {
    match expand_trig_terms(e, hints) {
        (_, Some((x, y))) => expand_trig(&ops::add(
            &ops::mul(&sinh(&x), &cosh(&y)),
            &ops::mul(&sinh(&y), &cosh(&x)),
        )),
        (arg, None) => sinh(&arg),
    }
}

/// `cosh._eval_expand_trig(deep, **hints)`.
pub(crate) fn cosh_expand_trig(e: &Expr, hints: &Hints) -> Expr {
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
}

/// `_eval_is_extended_real`, `_eval_is_positive` and `_eval_is_negative` of
/// `sinh` and `tanh`.
fn real_or_signed(x: &Expr, fact: Fact) -> Option<bool> {
    if !yes(x.is_extended_real()) {
        return None;
    }
    match fact {
        Fact::ExtendedReal => Some(true),
        Fact::Positive => x.is_positive(),
        Fact::Negative => x.is_negative(),
        _ => unreachable!("sinh and tanh have no other handler"),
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
        // (acoth has no ClassId)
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
}

type Compare = fn(&Expr, &Expr) -> Expr;

/// `cosh._eval_is_positive` (`below` is `<`, `above` is `>`) and
/// `_eval_is_nonnegative` (`<=`, `>=`).
fn cosh_sign(z: &Expr, below: Compare, above: Compare) -> Option<bool> {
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
        // (acoth has no ClassId)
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
                return Some(one_arg(C::Coth, &x));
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
        // (acoth has no ClassId)
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// atanh

/// The head of `atanh`.
pub struct AtanhHead;

impl Head for AtanhHead {
    fn class_id(&self) -> C {
        C::Atanh
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        atanh_eval(&args[0])
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex == 1 {
            ops::div(&s::one(), &ops::sub(&s::one(), &square(e.arg(0))))
        } else {
            argument_index_error(e, argindex)
        }
    }

    fn inverse(&self, _e: &Expr, _argindex: usize) -> FunctionClass {
        FunctionClass::Defined(C::Tanh)
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        let x = e.arg(0);
        let one = s::one();
        match e.handler_owner(fact) {
            Some("atanh._eval_is_zero") => yes(x.is_zero()).then_some(true),
            Some("atanh._eval_is_extended_real") => fuzzy_and([
                x.is_extended_real(),
                ops::sub(&one, x).is_nonnegative(),
                ops::add(x, &one).is_nonnegative(),
            ]),
            Some("atanh._eval_is_finite") => fuzzy_not(fuzzy_or([
                ops::sub(x, &one).is_zero(),
                ops::add(x, &one).is_zero(),
            ])),
            Some("atanh._eval_is_imaginary") => x.is_imaginary(),
            _ => default_eval_is(e, fact),
        }
    }
}

/// `atanh.eval(arg)`.
fn atanh_eval(arg: &Expr) -> Option<Expr> {
    let i = s::imaginary_unit();
    let atan = |x: &Expr| one_arg(C::Atan, x);
    let atanh = |x: &Expr| one_arg(C::Atanh, x);
    if arg.is_Number() {
        if arg.is_cls(C::NaN) {
            return Some(s::nan());
        } else if yes(arg.is_zero()) {
            return Some(s::zero());
        } else if arg.is_cls(C::One) {
            return Some(s::infinity());
        } else if arg.is_cls(C::NegativeOne) {
            return Some(s::negative_infinity());
        } else if arg.is_cls(C::Infinity) {
            return Some(ops::mul(&ops::neg(&i), &atan(arg)));
        } else if arg.is_cls(C::NegativeInfinity) {
            return Some(ops::mul(&i, &atan(&ops::neg(arg))));
        } else if yes(arg.is_negative()) {
            return Some(ops::neg(&atanh(&ops::neg(arg))));
        }
    } else {
        if arg.is_cls(C::ComplexInfinity) {
            not_ported("atanh.eval: AccumBounds(-pi/2, pi/2)");
        }
        if let Some(i_coeff) = imaginary_unit_as_coefficient(arg) {
            return Some(ops::mul(&i, &atan(&i_coeff)));
        } else if arg.could_extract_minus_sign() {
            return Some(ops::neg(&atanh(&ops::neg(arg))));
        }
    }

    if yes(arg.is_zero()) {
        return Some(s::zero());
    }

    if arg.is_cls(C::Tanh) && arg.arg(0).is_number() {
        let z = arg.arg(0);
        if yes(z.is_real()) {
            return Some(z.clone());
        }
        if let Some((_, im)) = match_real_imag(z) {
            let pi = s::pi();
            let f = one_arg(C::Floor, &ops::div(&ops::mul(&int(2), &im), &pi));
            let even = f.is_even();
            let ifpi = ops::mul(&ops::mul(&i, &f), &pi);
            let m = ops::sub(z, &ops::div(&ifpi, &int(2)));
            match even {
                Some(true) => return Some(m),
                Some(false) => return Some(ops::sub(&m, &half_i_pi())),
                None => {}
            }
        }
    }
    None
}

// ---------------------------------------------------------------------------
// rewrites

fn unevaluated(cls: C, x: Expr) -> Expr {
    call_with(cls, vec![x], Some(false))
}

/// `sinh._eval_rewrite_as_exp(arg)`: `(exp(arg) - exp(-arg))/2`.
pub(crate) fn sinh_rewrite_exp(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let (p, n) = (exp(&args[0]), exp(&ops::neg(&args[0])));
    Some(ops::div(&ops::sub(&p, &n), &int(2)))
}

/// `sinh._eval_rewrite_as_sin(arg)`: `-I*sin(I*arg)`.
pub(crate) fn sinh_rewrite_sin(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let i = s::imaginary_unit();
    Some(ops::mul(&ops::neg(&i), &sin(&ops::mul(&i, &args[0]))))
}

/// `sinh._eval_rewrite_as_cosh(arg)`: `-I*cosh(arg + pi*I/2)`.
pub(crate) fn sinh_rewrite_cosh(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let c = cosh(&ops::add(&args[0], &half_i_pi()));
    Some(ops::mul(&ops::neg(&s::imaginary_unit()), &c))
}

/// `sinh._eval_rewrite_as_tanh(arg)`.
pub(crate) fn sinh_rewrite_tanh(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let t = tanh(&ops::mul(&s::half(), &args[0]));
    Some(ops::div(
        &ops::mul(&int(2), &t),
        &ops::sub(&s::one(), &square(&t)),
    ))
}

/// `cosh._eval_rewrite_as_exp(arg)`: `(exp(arg) + exp(-arg))/2`.
pub(crate) fn cosh_rewrite_exp(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let (p, n) = (exp(&args[0]), exp(&ops::neg(&args[0])));
    Some(ops::div(&ops::add(&p, &n), &int(2)))
}

/// `cosh._eval_rewrite_as_cos(arg)`: `cos(I*arg, evaluate=False)`.
pub(crate) fn cosh_rewrite_cos(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let x = ops::mul(&s::imaginary_unit(), &args[0]);
    Some(unevaluated(C::Cos, x))
}

/// `cosh._eval_rewrite_as_sinh(arg)`: `-I*sinh(arg + pi*I/2,
/// evaluate=False)`.
pub(crate) fn cosh_rewrite_sinh(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let v = unevaluated(C::Sinh, ops::add(&args[0], &half_i_pi()));
    Some(ops::mul(&ops::neg(&s::imaginary_unit()), &v))
}

/// `cosh._eval_rewrite_as_tanh(arg)`.
pub(crate) fn cosh_rewrite_tanh(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let t = square(&tanh(&ops::mul(&s::half(), &args[0])));
    let one = s::one();
    Some(ops::div(&ops::add(&one, &t), &ops::sub(&one, &t)))
}

/// `tanh._eval_rewrite_as_exp(arg)`.
pub(crate) fn tanh_rewrite_exp(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let (n, p) = (exp(&ops::neg(&args[0])), exp(&args[0]));
    Some(ops::div(&ops::sub(&p, &n), &ops::add(&p, &n)))
}

/// `tanh._eval_rewrite_as_sinh(arg)`: `I*sinh(arg)/sinh(pi*I/2 - arg,
/// evaluate=False)`.
pub(crate) fn tanh_rewrite_sinh(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let d = unevaluated(C::Sinh, ops::sub(&half_i_pi(), &args[0]));
    let n = ops::mul(&s::imaginary_unit(), &sinh(&args[0]));
    Some(ops::div(&n, &d))
}

/// `tanh._eval_rewrite_as_cosh(arg)`: `I*cosh(pi*I/2 - arg,
/// evaluate=False)/cosh(arg)`.
pub(crate) fn tanh_rewrite_cosh(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let n = unevaluated(C::Cosh, ops::sub(&half_i_pi(), &args[0]));
    let n = ops::mul(&s::imaginary_unit(), &n);
    Some(ops::div(&n, &cosh(&args[0])))
}

/// `atanh._eval_rewrite_as_log(x)`: `(log(1 + x) - log(1 - x))/2`.
pub(crate) fn atanh_rewrite_log(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let one = s::one();
    let d = ops::sub(
        &log(&ops::add(&one, &args[0])),
        &log(&ops::sub(&one, &args[0])),
    );
    Some(ops::div(&d, &int(2)))
}
