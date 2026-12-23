//! `sympy.core.random`: numerical checks at random points, and the
//! comparison of approximate numbers they end with
//! (`sympy.core.numbers.comp`).
//!
//! Ported from SymPy 1.14 (BSD licence, see `oracle/suite/LICENSE-SYMPY`).
//! The random stream is `ctx`'s `rng`. The symbols of an expression are a
//! set in SymPy, so which of them gets which number is not repeatable.

use rsympy_mpf::prec_to_dps;

use crate::basic::Pattern;
use crate::basic::{SubsArgs, atoms, subs};
use crate::ctx;
use crate::error::{ErrorKind, raise};
use crate::evalf::{EvalfOptions, n_with, pure_complex};
use crate::expr::Expr;
use crate::generated::Tag;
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

/// `random_complex_number(a, b, c, d)`.
pub fn random_complex_number(region: Region) -> Expr {
    // rng.uniform(low, high)
    let uniform = |low: f64, high: f64| low + (high - low) * ctx::with_nt(|nt| nt.rng.random());
    let re = uniform(region.a, region.c);
    let im = uniform(region.b, region.d);
    float_from_f64(re) + s::imaginary_unit() * float_from_f64(im)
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
    let z = z.unwrap_or_else(|| {
        let mut z = f.free_symbols();
        for x in g.free_symbols() {
            if !z.contains(&x) {
                z.push(x);
            }
        }
        z
    });
    let reps: Vec<(Expr, Expr)> = z
        .into_iter()
        .map(|x| (x, random_complex_number(region)))
        .collect();
    let at_point = |e: &Expr| {
        n_with(
            &subs(e, SubsArgs::Sequence(reps.clone()), false),
            15,
            &EvalfOptions::default(),
        )
    };
    comp(&at_point(f), &at_point(g), Some(tol))
}
