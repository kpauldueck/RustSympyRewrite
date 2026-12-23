//! Methods and functions of `sympy.core.numbers` beyond arithmetic:
//! `divmod`, `gcd`, `lcm`, `floor`, `limit_denominator`,
//! `approximation_interval`, `comp`, `all_close`.

use rsympy_num::Int;

use crate::basic::{Pattern, has};
use crate::construct::raw;
use crate::error::{ErrorKind, raise};
use crate::evalf::pure_complex;
use crate::expr::Expr;
use crate::functions::sign;
use crate::generated::ClassId as C;
use crate::numbers::{self, py_eq, s};
use crate::ops;
use crate::py::PyDict;

/// `divmod(a, b)` of two Numbers (`Number.__divmod__` and `Integer`'s).
pub fn number_divmod(a: &Expr, b: &Expr) -> Expr {
    let tuple = |w: Expr, r: Expr| raw(C::Tuple, vec![w, r]);
    if a.is_infinite() == Some(true) || a.is_cls(C::NaN) || b.is_cls(C::NaN) {
        return tuple(s::nan(), s::nan());
    }
    if !b.truthy() || b.is_zero() == Some(true) {
        raise(ErrorKind::ZeroDivisionError, "modulo by zero");
    }
    if let (Some(x), Some(y)) = (a.as_int(), b.as_int()) {
        return tuple(
            Expr::integer(x.floor_div(y).expect("not 0")),
            Expr::integer(x.py_mod(y).expect("not 0")),
        );
    }
    let rat = if b.is_Float() {
        ops::div(a, &numbers::float_to_rational(b))
    } else {
        ops::div(a, b)
    };
    if b.is_finite() == Some(true) {
        let trunc = Expr::integer(numbers::number_int(&rat).expect("a finite Number"));
        let mut w = if rat.is_extended_nonnegative() == Some(true) {
            trunc
        } else {
            ops::sub(&trunc, &s::one())
        };
        let float = |x: &Expr| {
            let prec = x.as_float().map_or(53, |(_, p)| p);
            if x.is_Float() {
                x.clone()
            } else {
                numbers::float_new(numbers::as_mpf_val(x, prec), prec, false)
            }
        };
        let mut r = ops::sub(a, &ops::mul(b, &w));
        if py_eq(&r, &float(b)) {
            w = ops::add(&w, &s::one());
            r = s::zero();
        }
        if a.is_Float() || b.is_Float() {
            r = float(&r); // in case w or r is 0
        }
        tuple(w, r)
    } else {
        let same = a.is_zero() == Some(true) || sign(a) == sign(b);
        if same {
            tuple(s::zero(), a.clone())
        } else {
            tuple(s::negative_one(), b.clone())
        }
    }
}

/// `Rational.gcd(other)` for a Rational `other`.
pub fn rational_gcd(a: &Expr, b: &Expr) -> Expr {
    if b.is_cls(C::Zero) {
        return b.clone();
    }
    Expr::rational(Int::gcd(&a.p(), &b.p()), Int::lcm(&a.q(), &b.q()))
}

/// `Rational.lcm(other)` for a Rational `other`.
pub fn rational_lcm(a: &Expr, b: &Expr) -> Expr {
    let g = Int::gcd(&a.p(), &b.p());
    let q = a.p().floor_div(&g).unwrap_or_else(|_| {
        raise(
            ErrorKind::ZeroDivisionError,
            "integer division or modulo by zero",
        )
    });
    Expr::rational(q * b.p(), Int::gcd(&a.q(), &b.q()))
}

/// `Rational.limit_denominator(max_denominator)`:
/// `fractions.Fraction.limit_denominator`.
pub fn limit_denominator(x: &Expr, max: &Int) -> Expr {
    if *max < Int::from(1) {
        raise(
            ErrorKind::ValueError,
            "max_denominator should be at least 1",
        );
    }
    if x.q() <= *max {
        return x.clone();
    }
    let (mut p0, mut q0, mut p1, mut q1) = (Int::from(0), Int::from(1), Int::from(1), Int::from(0));
    let (mut n, mut d) = (x.p(), x.q());
    loop {
        let a = n.floor_div(&d).expect("not 0");
        let q2 = &q0 + &(&a * &q1);
        if q2 > *max {
            break;
        }
        let p2 = &p0 + &(&a * &p1);
        (p0, q0, p1, q1) = (p1, q1, p2, q2);
        let r = &n - &(&a * &d);
        (n, d) = (d, r);
    }
    let k = (max - &q0).floor_div(&q1).expect("not 0");
    // Determine which of the candidates (p0+k*p1)/(q0+k*q1) and p1/q1 is
    // closer to self. The distance between them is 1/(q1*(q0+k*q1)), while
    // the distance from p1/q1 to self is d/(q1*self._denominator).
    if Int::from(2) * &d * (&q0 + &(&k * &q1)) <= x.q() {
        Expr::rational(p1, q1)
    } else {
        Expr::rational(&p0 + &(&k * &p1), &q0 + &(&k * &q1))
    }
}

/// `x.floor()` and `x.ceiling()` of a Number.
pub fn floor_or_ceiling(x: &Expr, ceiling: bool) -> Expr {
    if x.is_Rational() {
        let (p, q) = (x.p(), x.q());
        return Expr::integer(if ceiling {
            -(-p).floor_div(&q).expect("not 0")
        } else {
            p.floor_div(&q).expect("not 0")
        });
    }
    if !x.is_Float() {
        return x.clone(); // the infinities and nan
    }
    crate::functions::call(if ceiling { C::Ceiling } else { C::Floor }, vec![x.clone()])
}

/// `x.approximation_interval(Integer)` or, with `rational`, of `Rational`,
/// of a NumberSymbol; `None` where the method returns nothing.
pub fn approximation_interval(x: &Expr, rational: bool) -> Option<(Expr, Expr)> {
    let r = |p: i64, q: i64| Expr::rational(p, q);
    Some(match (x.cls(), rational) {
        (C::Exp1, false) => (r(2, 1), r(3, 1)),
        (C::Pi, false) => (r(3, 1), r(4, 1)),
        (C::Pi, true) => (r(223, 71), r(22, 7)),
        (C::GoldenRatio | C::TribonacciConstant, false) => (r(1, 1), r(2, 1)),
        (C::EulerGamma | C::Catalan, false) => (r(0, 1), r(1, 1)),
        (C::EulerGamma, true) => (r(1, 2), r(3, 5)),
        (C::Catalan, true) => (r(9, 10), r(1, 1)),
        _ => return None,
    })
}

/// What `comp` returns: a Python bool or the SymPy object of a comparison.
pub enum Comp {
    Bool(bool),
    Expr(Expr),
}

/// `comp(z1, z2)`: whether two numbers agree to the precision of their
/// Floats.
pub fn comp(z1: &Expr, z2: &Expr) -> bool {
    let (mut a, mut b) = (z1.clone(), z2.clone());
    let zero = |z: &Expr| z.is_Number() && z.is_zero() == Some(true);
    if zero(&a) {
        std::mem::swap(&mut a, &mut b);
    }
    if zero(&a) {
        return true;
    }
    if !a.is_number() || !b.is_number() {
        raise(ErrorKind::ValueError, "expecting 2 numbers");
    }
    let floats = |e: &Expr| -> Vec<i64> {
        crate::basic::atoms(e, &[Pattern::Class(C::Float)])
            .iter()
            .map(|f| f.as_float().expect("a Float").1)
            .collect()
    };
    let (mut fa, mut fb) = (floats(&a), floats(&b));
    if fa.is_empty() && fb.is_empty() {
        // no floats -- compare exactly
        return py_eq(&a, &b);
    }
    let evaluated = |e: &Expr, f: &[i64]| {
        let prec = *f.iter().min().expect("a Float");
        crate::evalf::n_with(
            e,
            rsympy_mpf::prec_to_dps(prec),
            &crate::evalf::EvalfOptions::default(),
        )
    };
    // get a to be pure_complex
    let mut ca = None;
    for _ in 0..2 {
        ca = pure_complex(&a, true);
        if ca.is_none() {
            if !fa.is_empty() {
                a = evaluated(&a, &fa);
                ca = pure_complex(&a, true);
                break;
            }
            std::mem::swap(&mut fa, &mut fb);
            std::mem::swap(&mut a, &mut b);
        }
    }
    let mut cb = pure_complex(&b, false);
    if cb.is_none() && !fb.is_empty() {
        b = evaluated(&b, &fb);
        cb = pure_complex(&b, true);
    }
    if let (Some(ca), Some(cb)) = (&ca, &cb)
        && !(zero(&ca.1) && zero(&cb.1))
    {
        return comp(&ca.0, &cb.0) && comp(&ca.1, &cb.1);
    }
    // Number._prec is -1
    let prec = |e: &Expr| match e.as_float() {
        Some((_, p)) => Some(p),
        None => e.is_Number().then_some(-1),
    };
    let Some(pa) = prec(&a) else {
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute '_prec'", a.class_name()),
        );
    };
    let p = rsympy_mpf::prec_to_dps(pa.min(prec(&b).unwrap_or(pa)));
    let tol = Expr::integer(Int::from(10).pow(p.unsigned_abs()));
    let d = ops::mul(&ops::abs(&ops::sub(&a, &b)), &tol);
    numbers::number_int(&d).unwrap_or_else(|| crate::rounding::expr_int(&d)) <= Int::from(5)
}

/// `comp(z1, z2, tol)` with a number as `tol`.
pub fn comp_tol(z1: &Expr, z2: &Expr, tol: &Expr) -> Comp {
    let (mut z1, mut z2) = (z1, z2);
    let zero = |z: &Expr| z.is_Number() && z.is_zero() == Some(true);
    if zero(z1) {
        std::mem::swap(&mut z1, &mut z2);
    }
    if zero(z1) {
        return Comp::Bool(true);
    }
    let diff = ops::abs(&ops::sub(z1, z2));
    let az1 = ops::abs(z1);
    Comp::Expr(if !zero(z2) && ops::gt(&az1, &s::one()).truthy() {
        ops::le(&ops::div(&diff, &az1), tol)
    } else {
        ops::le(&diff, tol)
    })
}

/// `e.as_coeff_mul(rational=False)`.
fn as_coeff_mul_any(e: &Expr) -> (Expr, Vec<Expr>) {
    if e.is_Number() {
        return (e.clone(), vec![]);
    }
    if e.is_Mul() {
        return crate::mul::as_coeff_mul(e, false);
    }
    e.as_coeff_mul()
}

/// `all_close(expr1, expr2, rtol, atol)` for two SymPy objects.
pub fn all_close(e1: &Expr, e2: &Expr, rtol: &Expr, atol: &Expr) -> bool {
    let num = |e: &Expr| e.is_Rational() || e.is_Float();
    let close = |a: &Expr, b: &Expr| {
        let bound = ops::add(atol, &ops::mul(rtol, &ops::abs(b)));
        ops::le(&ops::abs(&ops::sub(a, b)), &bound).truthy()
    };
    if num(e1) != num(e2) {
        return false;
    }
    if num(e1) {
        return close(e1, e2);
    }
    let ac = |e: &Expr| e.is_Add() || e.is_Mul();
    if !ac(e1) && !ac(e2) {
        return Pattern::type_of(e1) == Pattern::type_of(e2)
            && e1.args().len() == e2.args().len()
            && e1
                .args()
                .iter()
                .zip(e2.args())
                .all(|(a, b)| all_close(a, b, rtol, atol));
    }
    if e1.is_Mul() || e2.is_Mul() {
        // as_coeff_mul automatically will supply coeff of 1
        let ((c1, s1), (c2, s2)) = (as_coeff_mul_any(e1), as_coeff_mul_any(e2));
        if !close(&c1, &c2) {
            return false;
        }
        let left = |a: &[Expr], b: &[Expr]| -> Vec<Expr> {
            crate::sets::unique(a.iter().filter(|x| !b.contains(x)).cloned())
        };
        let (s1, s2) = (left(&s1, &s2), left(&s2, &s1));
        if s1.is_empty() {
            return true;
        }
        let float = [Pattern::Class(C::Float)];
        if !s1.iter().chain(&s2).any(|i| has(i, &float)) {
            return false;
        }
        // factors might not be matching, e.g.
        // x != x**1.0, exp(x) != exp(1.0*x), etc...
        let pairs = |v: Vec<Expr>| -> Vec<(Expr, Expr)> {
            crate::compare::ordered(v)
                .iter()
                .map(Expr::as_base_exp)
                .collect()
        };
        let (s1, s2) = (pairs(s1), pairs(s2));
        let mut unmatched: Vec<usize> = (0..s1.len()).collect();
        for (b1, x1) in &s1 {
            let found = unmatched.iter().position(|i| {
                let Some((b2, x2)) = s2.get(*i) else {
                    raise(ErrorKind::IndexError, "list index out of range");
                };
                all_close(b1, b2, rtol, atol) && all_close(x1, x2, rtol, atol)
            });
            match found {
                Some(i) => {
                    unmatched.remove(i);
                }
                None => return false,
            }
        }
        return unmatched.is_empty();
    }
    let mut cd1 = e1.as_coefficients_dict(&[]);
    let mut cd2 = e2.as_coefficients_dict(&[]);
    // this test will assure that the key of 1 is in each dict and that
    // they have equal values
    let constant = |d: &mut PyDict<Expr, Expr>| d.setdefault_with(s::one(), s::zero).clone();
    if !close(&constant(&mut cd1), &constant(&mut cd2)) {
        return false;
    }
    if cd1.len() != cd2.len() {
        return false;
    }
    let keys: Vec<Expr> = cd1.keys().cloned().collect();
    for k in &keys {
        if cd2.contains_key(k) {
            let (a, b) = (cd1.remove(k), cd2.remove(k));
            if !close(&a.expect("a key"), &b.expect("a key")) {
                return false;
            }
        }
        // k (or a close version in cd2) might have Floats in a factor of
        // the term which will be handled below
    }
    for (k1, v1) in cd1.iter() {
        // XXX there could be a corner case where
        // more than 1 might match and the numbers are
        // such that one is better than the other
        // that is not being considered here
        let found = cd2.iter().find(|(k2, _)| all_close(k1, k2, rtol, atol));
        match found {
            Some((_, v2)) if close(v1, v2) => {}
            _ => return false,
        }
    }
    true
}

/// `polys.polytools.gcd(a, b)` for two Rationals (over ZZ or QQ).
pub fn polys_gcd(a: &Expr, b: &Expr) -> Expr {
    Expr::rational(Int::gcd(&a.p(), &b.p()), Int::lcm(&a.q(), &b.q()))
}
