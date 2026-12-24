//! `sympy.functions.elementary.integers`: `floor` and `ceiling`
//! (`RoundFunction`), and `frac` (`frac`). The comparison methods of `floor`
//! and `ceiling` are in [`crate::relational`], the series methods in
//! `series`.
//!
//! A numerical part is rounded with `get_integer_part` ([`crate::evalf`]).

pub(crate) mod frac;
mod series;

use rsympy_num::Int;

use crate::assume::fuzzy_and;
use crate::error::{ErrorKind, catch_kind, not_ported};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::functions::{Head, Hints, call, call_with, default_eval_is, im};
use crate::generated::{ClassId as C, Tag};
use crate::numbers::{int_valued, s};
use crate::ops;
use crate::relational::{is_le, is_lt};

/// The head of `floor`.
pub struct FloorHead;

/// The head of `ceiling`.
pub struct CeilingHead;

impl Head for FloorHead {
    fn class_id(&self) -> C {
        C::Floor
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        round_eval(C::Floor, &args[0])
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        round_eval_is(e, fact)
    }

    crate::series::hooks::series_hooks! {
        nseries = series::nseries;
        leading_term = series::leading_term;
    }
}

impl Head for CeilingHead {
    fn class_id(&self) -> C {
        C::Ceiling
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        round_eval(C::Ceiling, &args[0])
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        round_eval_is(e, fact)
    }

    crate::series::hooks::series_hooks! {
        nseries = series::nseries;
        leading_term = series::leading_term;
    }
}

/// The head of `frac`.
pub struct FracHead;

impl Head for FracHead {
    fn class_id(&self) -> C {
        C::Frac
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let i = s::imaginary_unit();
        let part = |arg: &Expr| {
            if arg.is_infinite() == Some(true) && arg.is_Number() {
                return crate::accumbounds::new(&s::zero(), &s::one());
            }
            if arg.is_integer() == Some(true) {
                return s::zero();
            }
            if arg.is_number() {
                if matches!(arg.cls(), C::NaN | C::ComplexInfinity) {
                    return s::nan();
                }
                return ops::sub(arg, &call(C::Floor, vec![arg.clone()]));
            }
            call_with(C::Frac, vec![arg.clone()], Some(false))
        };
        let (mut real, mut imag) = (s::zero(), s::zero());
        for t in args[0].add_args() {
            // Two checks are needed for complex arguments
            if imaginary(&t) {
                let m = im(&t);
                if !m.has(&i) {
                    imag = ops::add(&imag, &m);
                    continue;
                }
            }
            real = ops::add(&real, &t);
        }
        Some(ops::add(&part(&real), &ops::mul(&i, &part(&imag))))
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        let a = e.arg(0);
        match e.handler_owner(fact) {
            Some("frac._eval_is_finite") => Some(true),
            Some("frac._eval_is_real") => a.is_extended_real(),
            Some("frac._eval_is_imaginary") => a.is_imaginary(),
            Some("frac._eval_is_integer") => a.is_integer(),
            Some("frac._eval_is_zero") => crate::assume::fuzzy_or([a.is_zero(), a.is_integer()]),
            Some("frac._eval_is_negative") => Some(false),
            _ => default_eval_is(e, fact),
        }
    }
}

/// `frac._value_one_or_more(other)`: true, or not known.
pub(crate) fn frac_reached_by(other: &Expr) -> bool {
    if other.is_extended_real() != Some(true) {
        return false;
    }
    if other.is_number() {
        let res = ops::ge(other, &s::one());
        if res.truthy() && !res.is_Relational() {
            return true;
        }
    }
    other.is_integer() == Some(true) && other.is_positive() == Some(true)
}

/// `floor`, `ceiling` and `frac` in terms of one another: `x - floor(x)`
/// is `frac(x)`.
pub(crate) fn rewrite_with_frac(e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let x = &args[0];
    let minus = ops::neg(x);
    Some(if e.is_cls(C::Floor) {
        ops::sub(x, &call(C::Frac, vec![x.clone()]))
    } else {
        // ceiling
        ops::add(x, &call(C::Frac, vec![minus]))
    })
}

/// `frac._eval_rewrite_as_floor(arg)`.
pub(crate) fn frac_rewrite_floor(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    Some(ops::sub(&args[0], &call(C::Floor, vec![args[0].clone()])))
}

/// `frac._eval_rewrite_as_ceiling(arg)`.
pub(crate) fn frac_rewrite_ceiling(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let up = call(C::Ceiling, vec![ops::neg(&args[0])]);
    Some(ops::add(&args[0], &up))
}

/// The `_eval_is_*` handlers of `RoundFunction`, `floor` and `ceiling`.
pub(crate) fn round_eval_is(e: &Expr, fact: Fact) -> Option<bool> {
    let a = e.arg(0);
    match e.handler_owner(fact) {
        Some("RoundFunction._eval_is_finite") => a.is_finite(),
        Some("RoundFunction._eval_is_real" | "RoundFunction._eval_is_integer") => a.is_real(),
        Some("float_floor._eval_is_integer" | "float_ceiling._eval_is_integer") => Some(false),
        Some("floor._eval_is_negative") => a.is_negative(),
        Some("floor._eval_is_nonnegative") => a.is_nonnegative(),
        Some("ceiling._eval_is_positive") => a.is_positive(),
        Some("ceiling._eval_is_nonpositive") => a.is_nonpositive(),
        _ => default_eval_is(e, fact),
    }
}

/// Whether `cls` is `floor` or a subclass, and not `ceiling`.
fn is_floor(cls: C) -> bool {
    matches!(cls, C::Floor | C::FloatFloor)
}

/// `Number.floor()` or `Number.ceiling()`.
fn round_number(cls: C, x: &Expr) -> Expr {
    let ceiling = !is_floor(cls);
    if x.is_Rational() {
        let (p, q) = (x.p(), x.q());
        let floor = |p: &Int| p.floor_div(&q).expect("q > 0");
        return Expr::integer(if ceiling { -floor(&-&p) } else { floor(&p) });
    }
    if let Some((m, _)) = x.as_float() {
        use rsympy_mpf as mpf;
        let rnd = mpf::Rnd::Nearest;
        let r = if ceiling {
            mpf::mpf_ceil(m, 0, rnd)
        } else {
            mpf::mpf_floor(m, 0, rnd)
        };
        return match mpf::to_int(&r, None) {
            Ok(i) => Expr::integer(i),
            Err(_) => not_ported("floor or ceiling of a NaN or infinite Float"),
        };
    }
    // Infinity.floor(), NaN.floor(), ...: self
    x.clone()
}

/// `floor._eval_number(arg)` and `ceiling._eval_number(arg)`.
fn eval_number(cls: C, arg: &Expr) -> Option<Expr> {
    if arg.is_Number() {
        return Some(round_number(cls, arg));
    }
    let rounded = |e: &Expr| e.is_a(Tag::RoundFunction);
    if rounded(arg) || rounded(&ops::neg(arg)) {
        return Some(arg.clone());
    }
    if arg.is_NumberSymbol() {
        // arg.approximation_interval(Integer)
        let lo = match arg.cls() {
            C::Pi => 3,
            C::Exp1 => 2,
            C::GoldenRatio | C::TribonacciConstant => 1,
            C::EulerGamma | C::Catalan => 0,
            _ => not_ported("approximation_interval(Integer)"),
        };
        return Some(Expr::integer(lo + i64::from(!is_floor(cls))));
    }
    None
}

/// `floor._eval_const_number(arg)` and `ceiling._eval_const_number(arg)`:
/// a quotient known to be within two of zero.
fn eval_const_number(cls: C, arg: &Expr) -> Option<Expr> {
    if arg.is_real() != Some(true) {
        return None;
    }
    if arg.is_zero() == Some(true) {
        return Some(s::zero());
    }
    // num/den with a positive den; None when den's sign is not known
    let fraction = || {
        let (num, den) = arg.as_numer_denom();
        match den.is_negative() {
            None => None,
            Some(true) => Some((ops::neg(&num), ops::neg(&den))),
            Some(false) => Some((num, den)),
        }
    };
    let yes = |v: Option<bool>| v == Some(true);
    let times = |n: i64, d: &Expr| ops::mul(&Expr::integer(n), d);
    let floor = is_floor(cls);
    // `fuzzy_and([a, b])` on lists: both are evaluated
    if arg.is_positive() == Some(true) {
        let (num, den) = fraction()?;
        if floor {
            // 0 <= num/den < 1 -> 0
            if yes(is_lt(&num, &den)) {
                return Some(s::zero());
            }
            // 1 <= num/den < 2 -> 1
            if yes(fuzzy_and([is_le(&den, &num), is_lt(&num, &times(2, &den))])) {
                return Some(s::one());
            }
        } else {
            // 0 < num/den <= 1 -> 1
            if yes(is_le(&num, &den)) {
                return Some(s::one());
            }
            // 1 < num/den <= 2 -> 2
            if yes(fuzzy_and([is_lt(&den, &num), is_le(&num, &times(2, &den))])) {
                return Some(Expr::integer(2));
            }
        }
    }
    if arg.is_negative() == Some(true) {
        let (num, den) = fraction()?;
        if floor {
            // -1 <= num/den < 0 -> -1
            if yes(is_le(&ops::neg(&den), &num)) {
                return Some(s::negative_one());
            }
            // -2 <= num/den < -1 -> -2
            if yes(fuzzy_and([
                is_le(&times(-2, &den), &num),
                is_lt(&num, &ops::neg(&den)),
            ])) {
                return Some(Expr::integer(-2));
            }
        } else {
            // -1 < num/den <= 0 -> 0
            if yes(is_lt(&ops::neg(&den), &num)) {
                return Some(s::zero());
            }
            // -2 < num/den <= -1 -> -1
            if yes(fuzzy_and([
                is_lt(&times(-2, &den), &num),
                is_le(&num, &ops::neg(&den)),
            ])) {
                return Some(s::negative_one());
            }
        }
    }
    None
}

/// `arg.is_imaginary or (S.ImaginaryUnit*arg).is_real`.
fn imaginary(arg: &Expr) -> bool {
    arg.is_imaginary() == Some(true) || ops::mul(&s::imaginary_unit(), arg).is_real() == Some(true)
}

/// `RoundFunction.eval(arg)`.
pub(crate) fn round_eval(cls: C, arg: &Expr) -> Option<Expr> {
    if let Some(v) = eval_number(cls, arg) {
        return Some(v);
    }
    if let Some(v) = eval_const_number(cls, arg) {
        return Some(v);
    }

    if arg.is_integer() == Some(true) || arg.is_finite() == Some(false) {
        return Some(arg.clone());
    }
    let i = s::imaginary_unit();
    if imaginary(arg) {
        let m = im(arg);
        if !m.has(&i) {
            return Some(ops::mul(&call(cls, vec![m]), &i));
        }
        return Some(call_with(cls, vec![arg.clone()], Some(false)));
    }

    // Integral, numerical, symbolic part
    let (mut ipart, mut npart, mut spart) = (s::zero(), s::zero(), s::zero());

    // Extract integral (or complex integral) terms
    let intof = |x: &Expr| -> Option<Expr> {
        if int_valued(x) {
            crate::numbers::number_int(x).map(Expr::integer)
        } else {
            (x.is_integer() == Some(true)).then(|| x.clone())
        }
    };
    for t in arg.add_args() {
        if t.is_imaginary() == Some(true)
            && let Some(n) = intof(&im(&t))
        {
            ipart = ops::add(&ipart, &ops::mul(&n, &i));
        } else if let Some(n) = intof(&t) {
            ipart = ops::add(&ipart, &n);
        } else if t.is_number() {
            npart = ops::add(&npart, &t);
        } else {
            spart = ops::add(&spart, &t);
        }
    }

    if !(npart.truthy() || spart.truthy()) {
        return Some(ipart);
    }

    // Evaluate npart numerically if independent of spart
    if npart.truthy()
        && (!spart.truthy()
            || npart.is_real() == Some(true) && imaginary(&spart)
            || npart.is_imaginary() == Some(true) && spart.is_real() == Some(true))
        && let Some(r) = integer_part(cls, &npart)
    {
        ipart = ops::add(&ipart, &r);
        npart = s::zero();
    }

    let spart = ops::add(&spart, &npart);
    Some(if !spart.truthy() {
        ipart
    } else if imaginary(&spart) {
        let m = call_with(cls, vec![im(&spart)], Some(false));
        ops::add(&ipart, &ops::mul(&m, &i))
    } else if spart.is_a(Tag::RoundFunction) {
        ops::add(&ipart, &spart)
    } else {
        ops::add(&ipart, &call_with(cls, vec![spart], Some(false)))
    })
}

/// `get_integer_part(npart, cls._dir, {}, return_ints=True)` as
/// `Integer(r) + Integer(i)*I`; `None` when it gives up
/// (`PrecisionExhausted` or `NotImplementedError`).
fn integer_part(cls: C, x: &Expr) -> Option<Expr> {
    let dir = if is_floor(cls) { -1 } else { 1 };
    let (re, im) = catch_kind(ErrorKind::PrecisionExhausted, || {
        catch_kind(ErrorKind::NotImplementedError, || {
            crate::evalf::integer_part_ints(x, dir)
        })
    })??;
    Some(ops::add(
        &Expr::integer(re),
        &ops::mul(&Expr::integer(im), &s::imaginary_unit()),
    ))
}

/// `floor._eval_rewrite_as_ceiling(arg)`: `-ceiling(-arg)`, and
/// `ceiling._eval_rewrite_as_floor(arg)`: `-floor(-arg)`.
pub(crate) fn rewrite_as_other(e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let other = if e.is_cls(C::Floor) {
        C::Ceiling
    } else {
        C::Floor
    };
    Some(ops::neg(&call(other, vec![ops::neg(&args[0])])))
}
