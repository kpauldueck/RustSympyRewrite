//! Antiderivatives that are tested before they are believed. (SymPy has nothing
//! like it: this runs only with [`rsympy_num::fixes`] on.)
//!
//! The method with Meijer's G-functions takes `x` for a positive number, and
//! glues pieces together at some `Abs(x) > c`. What it finds can be wrong for
//! negative `x`, or everywhere. Its derivative at a few points tells.

use crate::basic::is_illegal;
use crate::error::catch;
use crate::expr::Expr;
use crate::facts::Fact;
use crate::functions::piecewise::piecewise;
use crate::functions::{call, log};
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::power::pow;
use crate::rounding::py_complex;
use crate::symbol::dummy;

use super::{meijerint, needs};

/// Where the derivative is compared, each with its negative too.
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
    let mut places: Vec<(Expr, (f64, f64))> = Vec::new();
    for (p, q) in POINTS {
        for sign in [1, -1] {
            let possible = match sign {
                1 => x.is_extended_negative() != Some(true),
                _ => x.is_extended_nonnegative() != Some(true),
            };
            let at = Expr::rational(sign * p, q);
            if possible && let Some(g) = value_at(g, x, &at) {
                places.push((at, g));
            }
        }
    }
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
/// written as `sqrt(x**2)`, which has a derivative.
fn by_symmetry(h: &Expr, g: &Expr, x: &Expr) -> Option<Expr> {
    let size = pow(&x.powi(2), &s::half());
    let mirrored = g.subs(x, &ops::neg(x));
    if needs::simplify(&(&mirrored + g)) == s::zero() {
        return Some(h.subs(x, &size));
    }
    if needs::simplify(&(&mirrored - g)) == s::zero() {
        return Some(&size / x * from_zero(h, g, x)?.subs(x, &size));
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
    let left = ops::neg(&from_zero(&other, &mirrored, x)?.subs(x, &ops::neg(x)));
    Some(piecewise(vec![
        (right, ops::ge(x, &s::zero())),
        (left, s::true_()),
    ]))
}

/// Whether `e` jumps at `at` or has no bound there, as its values beside it
/// show. (`false` if it has no values there, such as with other symbols.)
fn breaks(e: &Expr, x: &Expr, at: &Expr) -> bool {
    let near = |n: i64| value_at(e, x, &(at + Expr::rational(1, n)));
    let places = [1_000_000_000, -1_000_000_000, 1_000_000, -1_000_000];
    let found: Vec<_> = places.into_iter().filter_map(near).collect();
    let [r, l, far_r, far_l] = found[..] else {
        return false;
    };
    let off = |a: (f64, f64), b: (f64, f64)| (a.0 - b.0).hypot(a.1 - b.1);
    off(r, l) > 1e-3 || off(r, far_r) > 1.0 || off(l, far_l) > 1.0
}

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
        if q.saturating_sub(p) > 1_000 {
            crate::error::not_ported("an integral over this many poles of a tangent");
        }
        for k in p..=q {
            let at = (&first + s::pi() * k - &shift) / &slope;
            if !found.contains(&at) && inside(&at) && breaks(e, x, &at) {
                found.push(at);
            }
        }
    }
    found
}
