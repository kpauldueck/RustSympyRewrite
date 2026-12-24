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
use crate::error::{ErrorKind, catch, not_ported, raise, raise_ctx, reraise};
use crate::evalf::{EvalfOptions, evalf, evalf_with, from_mpmath, n_with, pure_complex};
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

/// The rectangle `a <= re <= c`, `b <= im <= d` of `random_complex_number`,
/// as `[a, b, c, d]`. (A side that is a Python number is a Float or an
/// Integer here, which gives the same sums.)
#[derive(Clone, Debug)]
pub struct Region(pub [Expr; 4]);

impl From<[f64; 4]> for Region {
    fn from(sides: [f64; 4]) -> Region {
        Region(sides.map(float_from_f64))
    }
}

impl Default for Region {
    fn default() -> Region {
        Region::from([2.0, -1.0, 3.0, 1.0])
    }
}

/// The real and imaginary part of a random number in `region`.
fn random_point(Region([a, b, c, d]): &Region) -> (Expr, Expr) {
    // rng.uniform(low, high)
    let uniform = |low: &Expr, high: &Expr| {
        let r = ctx::with_nt(|nt| nt.rng.random());
        low + (high - low) * float_from_f64(r)
    };
    let re = uniform(a, c);
    (re, uniform(b, d))
}

/// `random_complex_number(a, b, c, d)`.
pub fn random_complex_number(region: &Region) -> Expr {
    let (re, im) = random_point(region);
    re + s::imaginary_unit() * im
}

/// `random_complex_number(a, b, c, d, rational=True, tolerance=tolerance)`.
pub fn random_rational_complex_number(region: &Region, tolerance: Option<Tolerance>) -> Expr {
    let (re, im) = random_point(region);
    let options = NsimplifyOptions {
        rational: Some(true),
        tolerance,
        ..NsimplifyOptions::default()
    };
    let rational = |x: &Expr| nsimplify(x, &options);
    rational(&re) + s::imaginary_unit() * rational(&im)
}

/// `verify_numerically(f, g, z, tol, a, b, c, d)`: whether `f` and `g`
/// agree at a random point. `z` are the symbols to replace, by default all.
pub fn verify_numerically(
    f: &Expr,
    g: &Expr,
    z: Option<Vec<Expr>>,
    tol: &Expr,
    region: &Region,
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
    let check = |reps: Vec<(Expr, Expr)>| {
        let at_point = |e: &Expr| n(&subs(e, SubsArgs::Sequence(reps.clone()), false));
        comp(&at_point(f), &at_point(g), Some(tol))
    };
    if unordered {
        at_any_order(&z, &points, check)
    } else {
        check(z.into_iter().zip(points).collect())
    }
}

/// `f` of the pairs of a symbol of the set `z` and one of the `points`. Which
/// symbol gets which point is up to Python's hashes, so this answers only if
/// other orders of `z` give the same.
fn at_any_order<T: PartialEq>(
    z: &[Expr],
    points: &[Expr],
    f: impl Fn(Vec<(Expr, Expr)>) -> T,
) -> T {
    let at = |z: Vec<Expr>| f(z.into_iter().zip(points.iter().cloned()).collect());
    let answer = at(z.to_vec());
    if z.len() > 1 {
        let rotated = |by: usize| [&z[by..], &z[..by]].concat();
        let reversed = z.iter().rev().cloned().collect();
        let others = (1..z.len()).map(rotated).chain([reversed]);
        if others.map(at).any(|other| other != answer) {
            not_ported("a random point whose answer depends on the order of a set of symbols");
        }
    }
    answer
}

/// `e._random(n, re_min, im_min, re_max, im_max)`: the value of `e` at a
/// random point of `region`, to `n` digits (at least 15 by default), if it
/// is a number with more than one significant digit.
pub fn random_value(e: &Expr, n: Option<i64>, region: &Region) -> Option<Expr> {
    let free = e.free_symbols();
    let points: Vec<Expr> = free
        .iter()
        .map(|_| random_rational_complex_number(region, None))
        .collect();
    at_any_order(&free, &points, |reps| {
        let options = EvalfOptions {
            subs: (!reps.is_empty()).then_some(reps),
            ..EvalfOptions::default()
        };
        let value = |digits: i64| evalf_with(e, digits, &options);
        let magnitude = |digits: i64| ops::abs(&value(digits));
        let first = match catch(|| magnitude(2)) {
            Ok(m) => m,
            // an out of range value resulted in evalf problems
            Err(e)
                if !free.is_empty()
                    && (e.kind.is_subclass_of(ErrorKind::ValueError)
                        || e.kind.is_subclass_of(ErrorKind::TypeError)) =>
            {
                return None;
            }
            Err(e) => reraise(e),
        };
        // e.g. exp_polar(2*I*pi) doesn't evaluate but is_number is True
        let mut precision = precision_attribute(&first)?;
        let mut digits = 1;
        if precision == 1 {
            // increase the precision up to the default maximum precision to
            // see if we can get any significance
            for step in rsympy_mpf::giant_steps(2, crate::evalf::DEFAULT_MAXPREC, 2) {
                digits = step;
                let magnitude = magnitude(step);
                let Some(found) = precision_attribute(&magnitude) else {
                    raise(
                        ErrorKind::AttributeError,
                        format!(
                            "'{}' object has no attribute '_prec'",
                            magnitude.class_name()
                        ),
                    );
                };
                precision = found;
                if precision != 1 {
                    break;
                }
            }
        }
        // (otherwise it never got any significance)
        (precision != 1).then(|| value(n.unwrap_or(digits.max(15))))
    })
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
pub fn test_derivative_numerically(f: &Expr, z: &Expr, tol: &Expr, region: &Region) -> Comparison {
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
