//! The number conversions of `sympy.core.expr`: `Expr.round`, `__int__`,
//! `__float__`, `__complex__`, `_mag`, and the part of `Expr.equals` they
//! need.

use rsympy_mpf::{self as mlib, Rnd};
use rsympy_num::Int;

use crate::basic::Pattern;
use crate::error::{ErrorKind, not_ported, raise, raise_mpf};
use crate::evalf::{EvalfOptions, evalf, n_with, pure_complex};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::{self, s};
use crate::ops;
use crate::parsing::Obj;
use crate::parsing::eval::Args;
use crate::power::pow;
use crate::relational;

fn n(x: &Expr, digits: i64) -> Expr {
    n_with(x, digits, &EvalfOptions::default())
}

/// `(a < b) is S.true` and `if a < b:` differ: this is the second one,
/// which raises TypeError for an undecided relation.
fn truth(rel: Expr) -> bool {
    rel.truthy()
}

/// `Expr.equals(self, other)`, as far as it needs no simplification: equal
/// trees, and a difference that is a Number.
pub(crate) fn expr_equals(e: &Expr, other: &Expr) -> Option<bool> {
    if numbers::py_eq(e, other) {
        return Some(true);
    }
    // diff = factor_terms(simplify(self - other), radical=True)
    let diff = ops::sub(e, other);
    if diff.is_Number() {
        // no Add or Mod in it: nonzero means different
        return Some(!diff.truthy());
    }
    by_name("equals", vec![e.clone(), other.clone()], vec![])
}

/// `Expr.equals` and `Expr.is_constant` need `simplify` and `solve`, so the
/// crate that has those answers them.
pub(crate) fn by_name(name: &str, args: Vec<Expr>, kw: Vec<(String, Obj)>) -> Option<bool> {
    let args = Args {
        name: name.to_string(),
        pos: args.into_iter().map(Obj::Expr).collect(),
        kw,
    };
    match crate::parsing::ext::call(&format!("sympy.core.expr.Expr.{name}"), args) {
        Ok(Obj::Bool(b)) => Some(b),
        Ok(_) => None,
        Err(_) => not_ported(format!("Expr.{name} (needs simplify)")),
    }
}

/// `_mag(x)`: the integer `i` such that `0.1 <= x/10**i < 1`.
pub fn mag(x: &Expr) -> i64 {
    let xpos = ops::abs(&n(x, 15));
    if !xpos.truthy() {
        return 0;
    }
    let one = s::one();
    // int(ceil(log10(xpos))), ValueError and OverflowError caught
    let l = py_float(&xpos).log10().ceil();
    let mut mag_first_dig = if l.is_finite() {
        l as i64
    } else {
        // int(ceil(Float(mpf_log(xpos._mpf_, 53))/log(10)))
        let Some((m, _)) = xpos.as_float() else {
            raise(
                ErrorKind::AttributeError,
                format!("'{}' object has no attribute '_mpf_'", xpos.class_name()),
            )
        };
        let l = mlib::mpf_log(m, 53, mlib::ROUND_FAST).unwrap_or_else(|e| raise_mpf(e));
        let q = ops::div(
            &numbers::float_new(l, 53, true),
            &numbers::float_from_f64(std::f64::consts::LN_10),
        );
        let (q, _) = q.as_float().expect("a Float");
        mlib::to_int(q, Some(Rnd::Ceiling))
            .ok()
            .and_then(|i| i.as_i64())
            .expect("a finite magnitude")
    };
    // check that we aren't off by 1
    let ratio = ops::div(
        &xpos,
        &pow(&Expr::integer(10), &Expr::integer(mag_first_dig)),
    );
    if truth(relational::ge(&ratio, &one)) {
        if !truth(relational::lt(&ratio, &Expr::integer(10))) {
            raise(ErrorKind::AssertionError, "");
        }
        mag_first_dig += 1;
    }
    mag_first_dig
}

/// Python's `round(i, ndigits)` for an int: half to even.
fn int_round(i: &Int, ndigits: i64) -> Int {
    if ndigits >= 0 {
        return i.clone();
    }
    let unit = Int::small(10).pow(ndigits.unsigned_abs());
    let (q, r) = i.div_mod(&unit).expect("unit > 0");
    let twice = &r * &Int::small(2);
    let up = twice > unit || twice == unit && q.is_odd();
    &(if up { &q + 1 } else { q }) * &unit
}

/// `x.round(n)`: `x` rounded to `n` decimal places, a complex number part
/// by part.
pub fn round(x: &Expr, ndigits: Option<i64>) -> Expr {
    if !x.is_a(Tag::Expr) {
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'round'", x.class_name()),
        );
    }
    if !x.is_number() {
        raise(ErrorKind::TypeError, "Cannot round symbolic expression");
    }
    if !x.is_Atom() {
        if pure_complex(&n(x, 2), true).is_none() {
            raise(
                ErrorKind::TypeError,
                format!("Expected a number but got {}:", x.class_name()),
            );
        }
    } else if is_illegal(x) {
        return x.clone();
    }
    let xr = x.is_extended_real();
    if xr != Some(true) {
        let (r, i) = x.as_real_imag();
        let check = || {
            if r == *x {
                // SymPy rounds the real part, x itself, again and again
                raise(
                    ErrorKind::RecursionError,
                    "maximum recursion depth exceeded",
                );
            }
        };
        if xr == Some(false) {
            check();
            let (r, i) = (round(&r, ndigits), round(&i, ndigits));
            return ops::add(&r, &ops::mul(&s::imaginary_unit(), &i));
        }
        if expr_equals(&i, &s::zero()) == Some(true) {
            check();
            return round(&r, ndigits);
        }
    }
    if !x.truthy() {
        return if ndigits.is_none() {
            s::zero()
        } else {
            x.clone()
        };
    }

    let p = ndigits.unwrap_or(0);

    if let Some(i) = x.as_int() {
        return Expr::integer(int_round(i, p));
    }

    let digits_to_decimal = mag(x); // _mag(12) = 2, _mag(.012) = -1
    let mut allow = digits_to_decimal + p;
    let prec = crate::basic::atoms(x, &[Pattern::Class(C::Float)])
        .iter()
        .map(numbers::num_prec)
        .max();
    let dps = match prec {
        // assume everything is exact so use the Python
        // float default or whatever was requested
        None => allow.max(15),
        Some(p) => {
            let dps = mlib::prec_to_dps(p);
            allow = allow.min(dps);
            dps
        }
    };
    // this will shift all digits to right of decimal
    // and give us dps to work with as an int
    let shift = -digits_to_decimal + dps;
    let extra = 1; // how far we look past known digits
    // (SymPy explains at length here why the extra digit decides ties)
    let scale = pow(&Expr::integer(10), &Expr::integer(shift));
    let xf = ops::mul(&n(x, dps + extra), &scale);
    if xf.is_Number() && numbers::num_prec(&xf) == 1 {
        // is x == 0?
        if expr_equals(x, &s::zero()) == Some(true) {
            return numbers::float_from_str("0", None, None);
        }
        raise(ErrorKind::ValueError, "not computing with precision");
    }
    let mut xi = crate::functions::core_mod::py_int(&xf).unwrap_or_else(|| {
        raise(
            ErrorKind::TypeError,
            "Argument of Integer should be of numeric type",
        )
    });
    // use the last digit to select the value of xi
    // nearest to x before rounding at the desired digit
    let sign = if truth(relational::gt(x, &s::zero())) {
        1
    } else {
        -1
    };
    let dif2 = n(
        &ops::mul(
            &Expr::integer(sign),
            &ops::sub(&xf, &Expr::integer(xi.clone())),
        ),
        extra,
    );
    let half = numbers::float_from_f64(0.5);
    if truth(relational::lt(&dif2, &s::zero())) {
        raise(
            ErrorKind::NotImplementedError,
            "not expecting int(x) to round away from 0",
        );
    }
    if truth(relational::gt(&dif2, &half)) {
        xi = &xi + sign; // round away from 0
    } else if numbers::py_eq(&dif2, &half) {
        xi = &xi + if xi.is_odd() { sign } else { -sign }; // round toward even
    }
    // shift p to the new position
    let ip = p - shift;
    // let Python handle the int rounding then rescale
    let xr = int_round(&xi, ip);
    // restore scale
    let rv = ops::div(&Expr::integer(xr), &scale);
    // return Float or Integer
    if rv.is_Integer() {
        if ndigits.is_none() {
            // the single-arg case
            return rv;
        }
        // use str or else it won't be a float
        numbers::float_from_str(&rv.p().to_string(), Some(dps), None) // keep same precision
    } else {
        if allow == 0 && truth(relational::gt(&rv, x)) {
            allow += 1;
        }
        numbers::float_of_number(&rv, mlib::dps_to_prec(allow))
    }
}

/// `x in _illegal`: nan, oo, -oo or zoo.
fn is_illegal(x: &Expr) -> bool {
    matches!(
        x.cls(),
        C::NaN | C::Infinity | C::NegativeInfinity | C::ComplexInfinity
    )
}

/// `Expr.__int__(self)`.
pub fn expr_int(x: &Expr) -> Int {
    if !x.is_number() {
        raise(ErrorKind::TypeError, "Cannot convert symbols to int");
    }
    let r = round(x, Some(2));
    if !r.is_Number() {
        raise(ErrorKind::TypeError, "Cannot convert complex to int");
    }
    if is_illegal(&r) {
        raise(ErrorKind::TypeError, format!("Cannot convert {r} to int"));
    }
    let i = numbers::number_int(&r).expect("a finite Number");
    if i.is_zero() {
        return i;
    }
    if numbers::int_valued(&r) {
        // non-integer self should pass one of these tests
        let ie = Expr::integer(i.clone());
        let is_true = |e: Expr| e.is_cls(C::BooleanTrue);
        if is_true(relational::gt(x, &ie)) {
            return i;
        }
        if is_true(relational::lt(x, &ie)) {
            return &i - 1;
        }
        return match expr_equals(x, &ie) {
            None => raise(ErrorKind::TypeError, "cannot compute int value accurately"),
            Some(true) => i,
            // off by one
            Some(false) => {
                let one = if i.is_positive() { 1 } else { -1 };
                &i - one
            }
        };
    }
    i
}

/// `float(x)`: `Number.__float__`, else `Expr.__float__`.
pub fn py_float(x: &Expr) -> f64 {
    if x.is_Number() {
        return numbers::number_float(x);
    }
    // Don't bother testing if it's a number; if it's not this is going
    // to fail, and if it is we still need to check that it evalf'ed to
    // a number.
    let result = evalf(x, 15);
    if result.is_Number() {
        return numbers::number_float(&result);
    }
    if result.is_number() && result.as_real_imag().1.truthy() {
        raise(ErrorKind::TypeError, "Cannot convert complex to float");
    }
    raise(ErrorKind::TypeError, "Cannot convert expression to float")
}

/// `complex(x)`: `Expr.__complex__`.
pub fn py_complex(x: &Expr) -> (f64, f64) {
    let (re, im) = evalf(x, 15).as_real_imag();
    (py_float(&re), py_float(&im))
}
