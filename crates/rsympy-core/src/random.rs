//! `sympy.core.random`: numerical checks at random points, and the
//! comparison of approximate numbers they end with
//! (`sympy.core.numbers.comp`).
//!
//! Ported from SymPy 1.14 (BSD licence, see `oracle/suite/LICENSE-SYMPY`).
//! The random stream is `ctx`'s `rng`. The symbols of an expression are a
//! set in SymPy, so which of them gets which number is not repeatable:
//! [`verify_numerically`] answers only if that makes no difference.

use rsympy_mpf::ctx::{self as mp, Value};
use rsympy_mpf::prec_to_dps;

use crate::basic::Pattern;
use crate::basic::{SubsArgs, atoms, subs};
use crate::ctx;
use crate::derivative::{derivative, variables};
use crate::error::{ErrorKind, not_ported, raise, raise_ctx};
use crate::evalf::{EvalfOptions, evalf, from_mpmath, n_with, pure_complex};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::nsimplify::{NsimplifyOptions, Tolerance, mpmath_value, nsimplify};
use crate::numbers::{float_from_f64, number_int, s};
use crate::ops;
use crate::rounding::expr_int;

/// What `comp` returns: a Python bool or a SymPy Boolean.
#[derive(Clone, Debug, PartialEq)]
pub enum Comparison {
    Python(bool),
    Sympy(Expr),
}

impl Comparison {
    /// `bool(self)`.
    pub fn truthy(&self) -> bool {
        match self {
            Comparison::Python(b) => *b,
            Comparison::Sympy(e) => e.truthy(),
        }
    }
}

/// `comp(z1, z2, tol)`: whether the numbers agree to within `tol`, relative
/// to `z1` when that is over 1. Without `tol`, they are compared to the
/// precision of their Floats.
pub fn comp(z1: &Expr, z2: &Expr, tol: Option<&Expr>) -> Comparison {
    let (mut z1, mut z2) = (z1, z2);
    if !z1.truthy() {
        (z1, z2) = (z2, z1);
    }
    if !z1.truthy() {
        return Comparison::Python(true);
    }
    let Some(tol) = tol else {
        return Comparison::Python(comp_to_precision(z1, z2));
    };
    let diff = ops::abs(&(z1 - z2));
    let az1 = ops::abs(z1);
    let relative = z2.truthy() && ops::gt(&az1, &s::one()).truthy();
    let diff = if relative { diff / az1 } else { diff };
    Comparison::Sympy(ops::le(&diff, tol))
}

/// The smallest precision of the Floats in `e`, if there are any.
fn float_precision(e: &Expr) -> Option<i64> {
    atoms(e, &[Pattern::Tag(Tag::Number)])
        .iter()
        .filter_map(|x| x.as_float().map(|(_, prec)| prec))
        .min()
}

/// `e._prec`, which every Number has: -1 unless it is a Float.
fn precision_attribute(e: &Expr) -> Option<i64> {
    match e.as_float() {
        Some((_, prec)) => Some(prec),
        None => e.is_Number().then_some(-1),
    }
}

/// `comp(a, b)` with `tol=None`.
fn comp_to_precision(a: &Expr, b: &Expr) -> bool {
    let (mut a, mut b) = (a.clone(), b.clone());
    if !(a.is_number() && b.is_number()) {
        raise(ErrorKind::ValueError, "expecting 2 numbers");
    }
    let (mut fa, mut fb) = (float_precision(&a), float_precision(&b));
    if fa.is_none() && fb.is_none() {
        // no floats: compare exactly
        return a == b;
    }
    let digits = |e: &Expr, prec: i64| n_with(e, prec_to_dps(prec), &EvalfOptions::default());

    let mut ca = None;
    for _ in 0..2 {
        ca = pure_complex(&a, true);
        if ca.is_none() {
            if let Some(prec) = fa {
                a = digits(&a, prec);
                ca = pure_complex(&a, true);
                break;
            }
            std::mem::swap(&mut fa, &mut fb);
            std::mem::swap(&mut a, &mut b);
        }
    }
    let mut cb = pure_complex(&b, false);
    if cb.is_none()
        && let Some(prec) = fb
    {
        b = digits(&b, prec);
        cb = pure_complex(&b, true);
    }
    if let (Some(ca), Some(cb)) = (&ca, &cb)
        && (ca.1.truthy() || cb.1.truthy())
    {
        return comp(&ca.0, &cb.0, None).truthy() && comp(&ca.1, &cb.1, None).truthy();
    }
    let Some(prec) = precision_attribute(&a) else {
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute '_prec'", a.class_name()),
        );
    };
    let prec = precision_attribute(&b).map_or(prec, |p| p.min(prec));
    let scaled = ops::abs(&(a - b)) * Expr::integer(10).powi(prec_to_dps(prec));
    let whole = number_int(&scaled).unwrap_or_else(|| expr_int(&scaled));
    whole <= 5
}

/// The rectangle `a <= re <= c`, `b <= im <= d` of `random_complex_number`.
#[derive(Clone, Copy, Debug)]
pub struct Region {
    pub a: f64,
    pub b: f64,
    pub c: f64,
    pub d: f64,
}

impl Default for Region {
    fn default() -> Region {
        Region {
            a: 2.0,
            b: -1.0,
            c: 3.0,
            d: 1.0,
        }
    }
}

/// The real and imaginary part of a random number in `region`.
fn random_point(region: Region) -> (f64, f64) {
    // rng.uniform(low, high)
    let uniform = |low: f64, high: f64| low + (high - low) * ctx::with_nt(|nt| nt.rng.random());
    let re = uniform(region.a, region.c);
    (re, uniform(region.b, region.d))
}

/// `random_complex_number(a, b, c, d)`.
pub fn random_complex_number(region: Region) -> Expr {
    let (re, im) = random_point(region);
    float_from_f64(re) + s::imaginary_unit() * float_from_f64(im)
}

/// `random_complex_number(a, b, c, d, rational=True, tolerance=tolerance)`.
pub fn random_rational_complex_number(region: Region, tolerance: Option<Tolerance>) -> Expr {
    let (re, im) = random_point(region);
    let options = NsimplifyOptions {
        rational: Some(true),
        tolerance,
        ..NsimplifyOptions::default()
    };
    let rational = |x: f64| nsimplify(&float_from_f64(x), &options);
    rational(re) + s::imaginary_unit() * rational(im)
}

/// `verify_numerically(f, g, z, tol, a, b, c, d)`: whether `f` and `g`
/// agree at a random point. `z` are the symbols to replace, by default all.
pub fn verify_numerically(
    f: &Expr,
    g: &Expr,
    z: Option<Vec<Expr>>,
    tol: &Expr,
    region: Region,
) -> Comparison {
    let unordered = z.is_none();
    let z = z.unwrap_or_else(|| {
        let mut z = f.free_symbols();
        for x in g.free_symbols() {
            if !z.contains(&x) {
                z.push(x);
            }
        }
        z
    });
    let points: Vec<Expr> = z.iter().map(|_| random_complex_number(region)).collect();
    let check = |z: Vec<Expr>| {
        let reps: Vec<(Expr, Expr)> = z.into_iter().zip(points.iter().cloned()).collect();
        let at_point = |e: &Expr| n(&subs(e, SubsArgs::Sequence(reps.clone()), false));
        comp(&at_point(f), &at_point(g), Some(tol))
    };
    let answer = check(z.clone());
    if unordered && z.len() > 1 {
        let rotated = |by: usize| [&z[by..], &z[..by]].concat();
        let reversed = z.iter().rev().cloned().collect();
        let others = (1..z.len()).map(rotated).chain([reversed]);
        if others.map(check).any(|other| other != answer) {
            not_ported("verify_numerically: the order of a set of symbols matters");
        }
    }
    answer
}

/// `e.n()`.
fn n(e: &Expr) -> Expr {
    n_with(e, 15, &EvalfOptions::default())
}

/// `d.doit_numerically(z0)` of a Derivative `d` of a function of one
/// variable: its value at `z0`, from values of the function near it.
pub fn doit_numerically(d: &Expr, z0: &Expr) -> Expr {
    let free = d.free_symbols();
    if free.len() != 1 || variables(d).len() != 1 {
        raise(
            ErrorKind::NotImplementedError,
            "partials and higher order derivatives",
        );
    }
    // (which need not be the variable of the Derivative)
    let (f, z) = (&d.args()[0], &free[0]);
    let at = |x: &Value| {
        let prec = mp::prec();
        let point = SubsArgs::Pair(z.clone(), from_mpmath(x, prec));
        let value = evalf(&subs(f, point, false), prec_to_dps(prec));
        Ok(mpmath_value(&value, prec))
    };
    let prec = mp::prec();
    let derivative = rsympy_mpf::calculus::diff(at, &mpmath_value(z0, prec), 1);
    from_mpmath(&derivative.unwrap_or_else(|e| raise_ctx(e)), prec)
}

/// `test_derivative_numerically(f, z, tol, a, b, c, d)`: whether the
/// symbolic derivative of `f` agrees with a numerical one at a random point.
pub fn test_derivative_numerically(f: &Expr, z: &Expr, tol: &Expr, region: Region) -> Comparison {
    let z0 = random_complex_number(region);
    let symbolic = subs(&f.diff(z), SubsArgs::Pair(z.clone(), z0.clone()), false);
    // Derivative(f, z) checks what it is made of
    let unevaluated = derivative(f, std::slice::from_ref(z));
    if !unevaluated.is_cls(C::Derivative) {
        raise(
            ErrorKind::AttributeError,
            format!(
                "'{}' object has no attribute 'doit_numerically'",
                unevaluated.class_name()
            ),
        );
    }
    let numeric = doit_numerically(&unevaluated, &z0);
    comp(&n(&symbolic), &n(&numeric), Some(tol))
}
