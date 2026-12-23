//! `as_real_imag` (`Expr`, `Add`, `Mul`, `Pow`, `exp`, `log`, ...) and
//! `conjugate()`.
//!
//! Real and imaginary parts are taken with `re(x)` and `im(x)`. The first
//! branches of `re.eval` and `im.eval` (NaN, zoo, extended real and
//! imaginary arguments) are repeated here, because they are all that a
//! numeric tree needs most of the time; anything else goes to the classes'
//! heads in [`crate::functions`].

use crate::add::add;
use crate::ctx;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expand::{expand_mul, expand_multinomial};
use crate::expr::Expr;
use crate::functions::{self, Hints};
use crate::generated::{ClassId as C, Method, Tag};
use crate::mul::{mul, mul_with};
use crate::numbers::s;
use crate::ops;
use crate::power::pow;

/// Whether `re.eval`/`im.eval` answers for `x` with one of its first
/// branches (`None`: it does not, or evaluation is off).
enum Part {
    Nan,
    Real,
    Imaginary,
}

fn simple_part(x: &Expr) -> Option<Part> {
    // Results that are themselves instances of re and im go through
    // Function._new_'s auto-evalf, so they are left to the heads.
    if !ctx::evaluate() || matches!(x.cls(), C::Re | C::Im) {
        return None;
    }
    if x.is_cls(C::NaN) || x.is_cls(C::ComplexInfinity) {
        return Some(Part::Nan);
    }
    if x.is_extended_real() == Some(true) {
        return Some(Part::Real);
    }
    if x.is_imaginary() == Some(true)
        || ops::mul(&s::imaginary_unit(), x).is_extended_real() == Some(true)
    {
        return Some(Part::Imaginary);
    }
    None
}

/// `re(x)`.
pub fn re(x: &Expr) -> Expr {
    match simple_part(x) {
        Some(Part::Nan) => s::nan(),
        Some(Part::Real) => x.clone(),
        Some(Part::Imaginary) => s::zero(),
        None => functions::call(C::Re, vec![x.clone()]),
    }
}

/// `im(x)`.
pub fn im(x: &Expr) -> Expr {
    match simple_part(x) {
        Some(Part::Nan) => s::nan(),
        Some(Part::Real) => s::zero(),
        Some(Part::Imaginary) => ops::mul(&ops::neg(&s::imaginary_unit()), x),
        None => functions::call(C::Im, vec![x.clone()]),
    }
}

/// `x.conjugate()`: `conjugate(x)`, whose `eval` is `x._eval_conjugate()`.
pub fn conjugate(x: &Expr) -> Expr {
    if !ctx::evaluate() || x.is_a(Tag::Application) {
        return functions::call(C::Conjugate, vec![x.clone()]);
    }
    let parts = |x: &Expr| x.args().iter().map(conjugate).collect::<Vec<_>>();
    match x.method_owner(Method::EvalConjugate) {
        "Number" => x.clone(),
        "ImaginaryUnit" => ops::neg(x),
        "Add" => add(parts(x)),
        "Mul" => mul(parts(x)),
        _ => functions::call(C::Conjugate, vec![x.clone()]),
    }
}

/// `cos(x)`, with `cos.eval`'s answer for zero.
fn cos(x: &Expr) -> Expr {
    if ctx::evaluate() && x.is_cls(C::Zero) {
        return s::one();
    }
    functions::call(C::Cos, vec![x.clone()])
}

/// `sin(x)`, with `sin.eval`'s answer for zero.
fn sin(x: &Expr) -> Expr {
    if ctx::evaluate() && x.is_cls(C::Zero) {
        return s::zero();
    }
    functions::call(C::Sin, vec![x.clone()])
}

/// `atan2(y, x)`, with `atan2.eval`'s answer for `y = 0`: `atan(0/x)` for a
/// positive real `x`, and `pi` more for a negative one.
fn atan2(y: &Expr, x: &Expr) -> Expr {
    if ctx::evaluate() && y.is_cls(C::Zero) && x.is_extended_real() == Some(true) {
        if x.is_positive() == Some(true) {
            return s::zero();
        } else if x.is_negative() == Some(true) {
            return s::pi();
        }
    }
    functions::call(C::Atan2, vec![y.clone(), x.clone()])
}

impl Expr {
    /// `self.as_real_imag()`.
    pub fn as_real_imag(&self) -> (Expr, Expr) {
        as_real_imag(self, true, None).expect("no `ignore` hint")
    }
}

/// `e.as_real_imag(deep, ignore=ignore)`; `None` only when `ignore` is the
/// expression it would have to split.
pub fn as_real_imag(e: &Expr, deep: bool, ignore: Option<&Expr>) -> Option<(Expr, Expr)> {
    match e.method_owner(Method::AsRealImag) {
        "Expr" | "Symbol" => {
            if ignore == Some(e) {
                return None;
            }
            Some((re(e), im(e)))
        }
        "re" | "im" => Some((e.clone(), s::zero())),
        "Add" => {
            let (mut re_part, mut im_part) = (Vec::new(), Vec::new());
            for term in e.args() {
                let (r, i) = as_real_imag(term, deep, None).expect("no `ignore` hint");
                re_part.push(r);
                im_part.push(i);
            }
            Some((add(re_part), add(im_part)))
        }
        "Mul" => mul_as_real_imag(e, ignore),
        "Pow" => pow_as_real_imag(e, deep, ignore),
        "exp" => {
            let (mut r, mut i) = e.arg(0).as_real_imag();
            if deep {
                (r, i) = (r.expand(), i.expand());
            }
            let (c, sn) = (cos(&i), sin(&i));
            let exp = |x: &Expr| functions::exp(x);
            Some((ops::mul(&exp(&r), &c), ops::mul(&exp(&r), &sn)))
        }
        "log" => {
            let sarg = if deep {
                e.arg(0).expand()
            } else {
                e.arg(0).clone()
            };
            let sarg_abs = ops::abs(&sarg);
            if sarg_abs == sarg {
                return Some((e.clone(), s::zero()));
            }
            let sarg_arg = functions::call(C::Arg, vec![sarg]);
            Some((functions::call(C::Log, vec![sarg_abs]), sarg_arg))
        }
        "" => raise(
            ErrorKind::AttributeError,
            format!(
                "'{}' object has no attribute 'as_real_imag'",
                e.class_name()
            ),
        ),
        o => not_ported(format!("{o}.as_real_imag")),
    }
}

/// `Mul.as_real_imag(ignore=ignore)`.
fn mul_as_real_imag(e: &Expr, ignore: Option<&Expr>) -> Option<(Expr, Expr)> {
    let iu = s::imaginary_unit();
    let mut other: Vec<Expr> = Vec::new();
    let mut coeffr = Vec::new();
    let mut coeffi = Vec::new();
    let mut addterms = s::one();
    for a in e.args() {
        let (r, i) = a.as_real_imag();
        if i.is_zero() == Some(true) {
            coeffr.push(r);
        } else if r.is_zero() == Some(true) {
            coeffi.push(ops::mul(&i, &iu));
        } else if a.is_commutative() == Some(true) {
            let aconj = if other.is_empty() {
                None
            } else {
                Some(conjugate(a))
            };
            // search for complex conjugate pairs:
            if let Some(k) = other.iter().position(|x| Some(x) == aconj.as_ref()) {
                let x = other.remove(k);
                coeffr.push(ops::pow(
                    &functions::call(C::Abs, vec![x]),
                    &Expr::integer(2),
                ));
            } else if a.is_Add() {
                addterms = ops::mul(&addterms, a);
            } else {
                other.push(a.clone());
            }
        } else {
            other.push(a.clone());
        }
    }
    let m = mul(other);
    if ignore == Some(&m) {
        return None;
    }
    let imco = if coeffi.len() % 2 == 1 {
        // all other pairs make a real factor; they will be
        // put into reco below
        im(&coeffi.remove(0))
    } else {
        s::zero()
    };
    coeffr.extend(coeffi);
    let reco = mul(coeffr);
    let (mut r, mut i) = (ops::mul(&reco, &re(&m)), ops::mul(&reco, &im(&m)));
    let neg_imco = |i: &Expr| ops::mul(&ops::neg(&imco), i);
    if addterms.is_cls(C::One) {
        if m.is_cls(C::One) {
            if imco.is_zero() == Some(true) {
                return Some((reco, s::zero()));
            }
            return Some((s::zero(), ops::mul(&reco, &imco)));
        }
        if imco.is_cls(C::Zero) {
            return Some((r, i));
        }
        return Some((neg_imco(&i), ops::mul(&imco, &r)));
    }
    let (addre, addim) = expand_mul(&addterms, false).as_real_imag();
    let first = |r: &Expr, i: &Expr| ops::sub(&ops::mul(r, &addre), &ops::mul(i, &addim));
    if imco.is_cls(C::Zero) {
        let second = ops::add(&ops::mul(&i, &addre), &ops::mul(&r, &addim));
        return Some((first(&r, &i), second));
    }
    (r, i) = (neg_imco(&i), ops::mul(&imco, &r));
    let second = ops::add(&ops::mul(&r, &addim), &ops::mul(&i, &addre));
    Some((first(&r, &i), second))
}

/// `Pow.as_real_imag(deep, ignore=ignore)`.
fn pow_as_real_imag(p: &Expr, deep: bool, ignore: Option<&Expr>) -> Option<(Expr, Expr)> {
    let (base, exp) = (p.arg(0), p.arg(1));
    let part = |e: &Expr| as_real_imag(e, deep, None).expect("no `ignore` hint");
    let two = Expr::integer(2);
    if exp.is_Integer() {
        let (mut re_e, mut im_e) = part(base);
        if !im_e.truthy() {
            return Some((p.clone(), s::zero()));
        }
        if !exp.p().is_negative() {
            if re_e.is_Number() && im_e.is_Number() {
                // We can be more efficient in this case
                let expr = expand_multinomial(&ops::pow(base, exp), true);
                if expr != *p {
                    return Some(expr.as_real_imag());
                }
            }
        } else {
            let mag = ops::add(&ops::pow(&re_e, &two), &ops::pow(&im_e, &two));
            (re_e, im_e) = (ops::div(&re_e, &mag), ops::div(&ops::neg(&im_e), &mag));
            if re_e.is_Number() && im_e.is_Number() {
                // We can be more efficient in this case
                let z = ops::add(&re_e, &ops::mul(&im_e, &s::imaginary_unit()));
                let expr = expand_multinomial(&ops::pow(&z, &ops::neg(exp)), true);
                if expr != *p {
                    return Some(expr.as_real_imag());
                }
            }
        }
        not_ported("Pow.as_real_imag: poly((a + b)**n)");
    }
    if exp.is_Rational() {
        let (re_e, im_e) = part(base);
        if im_e.is_zero() == Some(true) && exp.is_cls(C::Half) {
            if re_e.is_extended_nonnegative() == Some(true) {
                return Some((p.clone(), s::zero()));
            }
            if re_e.is_extended_nonpositive() == Some(true) {
                return Some((s::zero(), ops::pow(&ops::neg(base), exp)));
            }
        }
        // XXX: This is not totally correct since for x**(p/q) with
        //      x being imaginary there are actually q roots, but
        //      only a single one is returned from here.
        let r = pow(&ops::add(&pow(&re_e, &two), &pow(&im_e, &two)), &s::half());
        let t = atan2(&im_e, &re_e);
        let (rp, tp) = (pow(&r, exp), ops::mul(&t, exp));
        return Some((ops::mul(&rp, &cos(&tp)), ops::mul(&rp, &sin(&tp))));
    }
    if base.is_cls(C::Exp1) {
        let (mut re_e, mut im_e) = exp.as_real_imag();
        if deep {
            (re_e, im_e) = (re_e.expand(), im_e.expand());
        }
        let (c, sn) = (cos(&im_e), sin(&im_e));
        let e = |x: &Expr| functions::exp(x);
        return Some((ops::mul(&e(&re_e), &c), ops::mul(&e(&re_e), &sn)));
    }
    if deep {
        // hints['complex'] = False
        let expanded = crate::expand::expand(p, deep, &Hints::default());
        if ignore == Some(&expanded) {
            return None;
        }
        return Some((re(&expanded), im(&expanded)));
    }
    Some((re(p), im(p)))
}

/// `Mul(x, y, evaluate=False)`.
pub(crate) fn mul_unevaluated(x: Expr, y: Expr) -> Expr {
    mul_with(vec![x, y], false)
}
