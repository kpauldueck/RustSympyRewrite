//! Antiderivatives that are tested before they are believed. (SymPy has nothing
//! like it: this runs only with [`rsympy_num::fixes`] on.)
//!
//! The method with Meijer's G-functions takes `x` for a positive number, and
//! glues pieces together at some `Abs(x) > c`. What it finds can be wrong for
//! negative `x`, or everywhere. Its derivative at a few points tells.

use crate::basic::is_illegal;
use crate::error::{ErrorKind, catch, raise};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::functions::piecewise::piecewise;
use crate::functions::{call, log};
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::ops;
use crate::power::pow;
use crate::rounding::py_complex;
use crate::symbol::dummy;

use super::{hooks, meijerint, needs};

/// Where the derivative is compared in any case, each with its negative too.
const POINTS: [(i64, i64); 5] = [(37, 100), (131, 100), (269, 100), (471, 100), (1123, 100)];

/// The value of a number, `None` if it has none.
fn value(e: &Expr) -> Option<(f64, f64)> {
    let z = catch(|| (!is_illegal(e)).then(|| py_complex(e))).ok()??;
    (z.0.is_finite() && z.1.is_finite()).then_some(z)
}

/// The value of `e` where `x` is `at`.
fn value_at(e: &Expr, x: &Expr, at: &Expr) -> Option<(f64, f64)> {
    value(&catch(|| e.subs(x, at)).ok()?)
}

/// The real roots of a polynomial of degree 1 or 2.
fn roots(coeffs: &[f64]) -> Vec<f64> {
    match *coeffs {
        [a, b] if a != 0.0 => vec![-b / a],
        [a, b, c] if a != 0.0 => {
            let d = b * b - 4.0 * a * c;
            if d < 0.0 {
                return Vec::new();
            }
            let q = -0.5 * (b + d.sqrt().copysign(b));
            let small = if q == 0.0 { 0.0 } else { c / q };
            vec![q / a, small]
        }
        _ => Vec::new(),
    }
}

/// The coefficients of a polynomial with real numbers, and nothing for
/// everything else.
fn coeffs(e: &Expr, x: &Expr) -> Vec<f64> {
    let found = catch(|| hooks::all_coeffs(e, x)).ok().flatten();
    let real = |c: &Expr| value(c).filter(|c| c.1 == 0.0).map(|c| c.0);
    found
        .and_then(|c| c.iter().map(real).collect())
        .unwrap_or_default()
}

/// The places where `h` or `g` may go over to another piece or another branch:
/// 0 and where a root, a logarithm or an `Abs` has the argument 0, or the sides
/// of a condition are equal; each with its negative.
fn borders(h: &Expr, g: &Expr, x: &Expr) -> Vec<f64> {
    // where a quotient of polynomials is 0 or has a pole
    let ends = |e: &Expr, x: &Expr| -> Vec<Vec<f64>> {
        let (n, d) = hooks::together(e).as_numer_denom();
        vec![coeffs(&n, x), coeffs(&d, x)]
    };
    let size = dummy(Some("size"), &[(Fact::Positive, true)]);
    let mut found = vec![0.0];
    for e in [h, g] {
        for a in e.atoms_where(|a| a.has(x)) {
            let whole = |e: &Expr| e.is_integer() == Some(true);
            if a.is_a(Tag::Relational) {
                let sides = ops::sub(a.arg(0), a.arg(1));
                let sizes = sides.atoms_where(|a| a.is_cls(C::Abs) && a.has(x));
                if sizes.is_empty() {
                    found.extend(ends(&sides, x).iter().flat_map(|c| roots(c)));
                }
                for abs in sizes {
                    // Abs(line) = at
                    let line = coeffs(abs.arg(0), x);
                    let [a, b] = line[..] else { continue };
                    let sides = sides.subs(&abs, &size);
                    for at in ends(&sides, &size).iter().flat_map(|c| roots(c)) {
                        found.extend(roots(&[a, b - at]));
                        found.extend(roots(&[a, b + at]));
                    }
                }
            } else if matches!(a.cls(), C::Log | C::Abs) || a.is_Pow() && !whole(a.arg(1)) {
                found.extend(ends(a.arg(0), x).iter().flat_map(|c| roots(c)));
            }
        }
    }
    found.retain(|v| v.is_finite() && v.abs() < 1e12);
    let mirrored: Vec<f64> = found.iter().map(|v| -v).collect();
    found.extend(mirrored);
    found.sort_by(f64::total_cmp);
    found.dedup_by(|a, b| (*a - *b).abs() <= 1e-9 * (a.abs() + b.abs()));
    found
}

/// Real numbers on every piece of `h` and `g`, and [`POINTS`].
fn places(h: &Expr, g: &Expr, x: &Expr) -> Vec<Expr> {
    let borders = catch(|| borders(h, g, x)).unwrap_or_default();
    let mut inside: Vec<f64> = borders
        .windows(2)
        .map(|w| w[0] + 0.43 * (w[1] - w[0]))
        .collect();
    if let [low, .., high] = borders[..] {
        inside.extend([1.37 * low, 1.37 * high]);
    }
    let exact = |v: f64| {
        // (five digits of it)
        let scale = 10_i64.pow((4 - v.abs().log10().floor() as i64).clamp(0, 12) as u32);
        Expr::rational((v * scale as f64).round() as i64, scale)
    };
    let fixed = POINTS
        .iter()
        .flat_map(|(p, q)| [1, -1].map(|sign| Expr::rational(sign * p, *q)));
    fixed.chain(inside.into_iter().map(exact)).collect()
}

/// Whether the derivative of `h` is `g` at some real `x`, `None` for each place
/// where `h` has none. Where `g` is real somewhere, only such places count.
/// Empty if they tell nothing, such as with other symbols around.
fn slopes(h: &Expr, g: &Expr, x: &Expr) -> Vec<Option<bool>> {
    let other = |e: &Expr| e.free_symbols().iter().any(|v| v != x);
    if other(h) || other(g) {
        return Vec::new();
    }
    let Ok(slope) = catch(|| h.diff(x)) else {
        return Vec::new();
    };
    let possible = |at: &Expr| {
        if at.is_positive() == Some(true) {
            x.is_extended_negative() != Some(true)
        } else {
            x.is_extended_nonnegative() != Some(true)
        }
    };
    let mut places: Vec<(Expr, (f64, f64))> = places(h, g, x)
        .into_iter()
        .filter(possible)
        .filter_map(|at| value_at(g, x, &at).map(|g| (at, g)))
        .collect();
    let size = |z: (f64, f64)| z.0.hypot(z.1);
    let real = |z: (f64, f64)| z.1.abs() <= 1e-12 * size(z);
    if places.iter().any(|(_, g)| real(*g)) {
        places.retain(|(_, g)| real(*g));
    }
    let same = |g: (f64, f64), found: (f64, f64)| {
        size((found.0 - g.0, found.1 - g.1)) <= 1e-6 * (size(g) + 1e-6)
    };
    places
        .iter()
        .map(|(at, g)| value_at(&slope, x, at).map(|found| same(*g, found)))
        .collect()
}

/// Whether some place shows that `h` is no antiderivative of `g`.
pub fn is_wrong(h: &Expr, g: &Expr, x: &Expr) -> bool {
    slopes(h, g, x).contains(&Some(false))
}

/// Whether `h` is an antiderivative of `g` at every place that was tried.
pub fn is_right(h: &Expr, g: &Expr, x: &Expr) -> bool {
    let slopes = slopes(h, g, x);
    !slopes.is_empty() && slopes.iter().all(|s| *s == Some(true))
}

/// Another antiderivative of `g`, where `h` is right for positive `x` only or
/// nowhere. It has passed the test that `h` has not.
pub fn mended(h: &Expr, g: &Expr, x: &Expr) -> Option<Expr> {
    let ways: [&dyn Fn() -> Option<Expr>; 3] =
        [&|| log_over_line(g, x), &|| by_symmetry(h, g, x), &|| {
            by_halves(h, g, x)
        }];
    ways.iter().find_map(|way| {
        let h = catch(way).ok()??;
        is_right(&h, g, x).then_some(h)
    })
}

/// `k*log(a*x + b)/(c*x + d)`: with `L = a*x + b` the line below is
/// `(c/a)*L + e`, and `log(L)*log(1 + c*L/(a*e)) + polylog(2, -c*L/(a*e))` has
/// the derivative `c*log(L)/(c*x + d)`.
fn log_over_line(g: &Expr, x: &Expr) -> Option<Expr> {
    let logs = g.atoms_where(|e| e.is_cls(C::Log) && e.has(x));
    let [l] = &logs[..] else { return None };
    let line = l.arg(0);
    let below = needs::simplify(&(l / g));
    let constant = |e: &Expr| !e.has(x) && *e != s::zero();
    let (a, c) = (line.diff(x), needs::simplify(&below.diff(x)));
    if !constant(&a) || !constant(&c) {
        return None;
    }
    let rest = needs::simplify(&(&below - &(&c / &a * line)));
    if !constant(&rest) {
        return None;
    }
    let z = needs::simplify(&(&c * line / (&a * &rest)));
    let dilog = call(C::Polylog, vec![Expr::integer(2), ops::neg(&z)]);
    Some((l * log(&(z + 1)) + dilog) / c)
}

/// The value at 0 if it is a finite number.
fn at_zero(e: &Expr, x: &Expr) -> Option<Expr> {
    let v = catch(|| e.subs(x, &s::zero())).ok()?;
    value(&v).map(|_| v)
}

/// The antiderivative minus its value at 0, where the function goes through 0:
/// two halves then meet there. `None` if that can't be said.
fn from_zero(h: &Expr, g: &Expr, x: &Expr) -> Option<Expr> {
    if at_zero(g, x).is_none() {
        return Some(h.clone());
    }
    at_zero(h, x).map(|v| h - v)
}

/// For odd `g`, `h(|x|)`; for even `g`, the same with the sign of `x`. `|x|` is
/// written as `sqrt(x**2)`, which has a derivative, or as two pieces.
fn by_symmetry(h: &Expr, g: &Expr, x: &Expr) -> Option<Expr> {
    let size = pow(&x.powi(2), &s::half());
    let mirrored = g.subs(x, &ops::neg(x));
    if needs::simplify(&(&mirrored + g)) == s::zero() {
        return Some(h.subs(x, &size));
    }
    if needs::simplify(&(&mirrored - g)) == s::zero() {
        if at_zero(g, x).is_none() {
            return Some(&size / x * h.subs(x, &size));
        }
        // (`sqrt(x**2)/x` has no value at 0)
        let h = from_zero(h, g, x)?;
        return Some(two_halves(h.clone(), &h, x));
    }
    None
}

/// One antiderivative for positive and one for negative `x`.
fn by_halves(h: &Expr, g: &Expr, x: &Expr) -> Option<Expr> {
    let p = dummy(Some("p"), &[(Fact::Positive, true)]);
    if !is_right(&h.subs(x, &p), &g.subs(x, &p), &p) {
        return None;
    }
    let mirrored = g.subs(x, &ops::neg(x));
    let other = meijerint::meijerint_indefinite(&mirrored, x)?;
    let right = from_zero(h, g, x)?;
    Some(two_halves(right, &from_zero(&other, &mirrored, x)?, x))
}

/// `right`, and for negative `x` the negative of `mirrored` at `-x`.
fn two_halves(right: Expr, mirrored: &Expr, x: &Expr) -> Expr {
    let left = ops::neg(&mirrored.subs(x, &ops::neg(x)));
    piecewise(vec![(right, ops::ge(x, &s::zero())), (left, s::true_())])
}

/// Whether `e` jumps at `at` or has no bound there, as its values beside it
/// show. (`false` if it has no values there, such as with other symbols.)
fn breaks(e: &Expr, x: &Expr, at: &Expr) -> bool {
    let near = |n: i64| value_at(e, x, &(at + Expr::rational(1, n)));
    let beside = |sign: i64| {
        let places = [1_000_000_000, 1_000_000, 1_000];
        let found: Vec<_> = places.iter().filter_map(|n| near(sign * n)).collect();
        <[(f64, f64); 3]>::try_from(found).ok()
    };
    let (Some(r), Some(l)) = (beside(1), beside(-1)) else {
        return false;
    };
    let off = |a: (f64, f64), b: (f64, f64)| (a.0 - b.0).hypot(a.1 - b.1);
    // (so much is rounding)
    let least = 1e-12 * (r[0].0.hypot(r[0].1) + l[0].0.hypot(l[0].1));
    // a limit: each step nearer changes less than the one before. A logarithm
    // changes as much each time
    let unbounded = |v: [(f64, f64); 3]| off(v[0], v[1]) > least + 0.9 * off(v[1], v[2]);
    off(r[0], l[0]) > least + off(r[0], r[1]) + off(l[0], l[1]) || unbounded(r) || unbounded(l)
}

/// With more poles of a `tan` than this, which all count, an integral stays
/// unevaluated.
const MOST_POLES: i64 = 1_000;

/// Where SymPy's list of singularities between two numbers leaves one out:
/// the poles of every `tan` and `cot` in `e`, as `log(tan(x/2) + 1)` goes from
/// one branch to another there, and 0, as in `asinh(1/x)`; if `e` does break
/// there.
pub fn hidden_jumps(e: &Expr, x: &Expr, lo: &Expr, hi: &Expr) -> Vec<Expr> {
    let mut found: Vec<Expr> = Vec::new();
    let inside = |at: &Expr| {
        ops::lt(lo, at).is_cls(C::BooleanTrue) && ops::lt(at, hi).is_cls(C::BooleanTrue)
    };
    if inside(&s::zero()) && at_zero(e, x).is_none() && breaks(e, x, &s::zero()) {
        found.push(s::zero());
    }
    for t in e.atoms_where(|t| matches!(t.cls(), C::Tan | C::Cot) && t.has(x)) {
        let arg = t.arg(0);
        let slope = arg.diff(x);
        if slope.has(x) || slope == s::zero() {
            continue;
        }
        let shift = arg.subs(x, &s::zero());
        let first = if t.is_cls(C::Tan) {
            s::pi() / 2
        } else {
            s::zero()
        };
        // arg = first + k*pi
        let k = |x: &Expr| value(&((&slope * x + &shift - &first) / s::pi())).map(|k| k.0);
        let (Some(p), Some(q)) = (k(lo), k(hi)) else {
            continue;
        };
        let (p, q) = (p.min(q).floor() as i64, p.max(q).ceil() as i64);
        let pole = |k: i64| (&first + s::pi() * k - &shift) / &slope;
        if q.saturating_sub(p) > MOST_POLES {
            // a few tell for all, as they repeat
            let step = (q - p) / 16;
            if (1..16).any(|i| breaks(e, x, &pole(p + i * step))) {
                raise(ErrorKind::NotImplementedError, "too many poles");
            }
            continue;
        }
        for k in p..=q {
            let at = pole(k);
            if !found.contains(&at) && inside(&at) && breaks(e, x, &at) {
                found.push(at);
            }
        }
    }
    found
}
