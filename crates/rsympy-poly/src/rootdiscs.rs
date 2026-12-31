//! Discs that are proven to hold exactly one root each: where the roots of
//! a square-free polynomial over ZZ are, to any precision.
//!
//! SymPy counts the roots in a rectangle by isolating the real roots of two
//! polynomials on each edge, for every halving of the rectangle. The answer
//! is only on which side of a line the roots lie. That is decided here with
//! approximations that carry a proof: of the roots of `f`, of degree `n`, at
//! least one is within `n*|f(z)/f'(z)|` of `z`; `n` such discs that do not
//! touch hold one root each. All arithmetic behind the proof is with
//! integers. What cannot be decided this way (a root exactly on the line)
//! is left to Collins and Krandick's algorithm in `rootisolation`.

use std::cell::RefCell;
use std::cmp::Ordering;
use std::ops::Range;

use rsympy_num::{Int, Rational};

use crate::rootisolation::half;

/// `(re, im)`.
type Point = (Rational, Rational);

/// The largest degree that is tried.
const MOST: usize = 60;
/// The binary digits after the point at first, and at most.
const FIRST: u64 = 64;
const LAST: u64 = 4096;
/// How many polynomials are remembered.
const KEPT: usize = 32;

/// The discs of all roots; numbers are integers over `2**bits`.
#[derive(Clone, Debug)]
pub struct Discs {
    f: Vec<Int>,
    bits: u64,
    roots: Vec<Disc>,
}

#[derive(Clone, Debug)]
struct Disc {
    /// The centre, and which of its coordinates are proven to be exactly 0.
    at: [Int; 2],
    zero: [bool; 2],
    radius: Int,
}

thread_local! {
    static KNOWN: RefCell<Vec<(Vec<Int>, Option<Discs>)>> = const { RefCell::new(Vec::new()) };
}

/// Runs `ask` with the discs of the roots of `f` (over ZZ, leading
/// coefficient first), if they were found.
pub fn with_discs<T>(f: &[Int], ask: impl FnOnce(&mut Discs) -> Option<T>) -> Option<T> {
    let found = KNOWN.with_borrow_mut(|known| {
        let i = known.iter().position(|(g, _)| g == f)?;
        Some(known.remove(i).1)
    });
    let mut discs = found.unwrap_or_else(|| Discs::new(f));
    let answer = discs.as_mut().and_then(ask);
    KNOWN.with_borrow_mut(|known| {
        known.insert(0, (f.to_vec(), discs));
        known.truncate(KEPT);
    });
    answer
}

impl Discs {
    fn new(f: &[Int]) -> Option<Discs> {
        let n = f.len().checked_sub(1).filter(|n| (1..=MOST).contains(n))?;
        let start = approximate(f)?;
        let scale = 2f64.powi(FIRST as i32);
        let fixed = |x: f64| Int::from_f64_trunc(x * scale);
        let mut roots = Vec::with_capacity(n);
        for (x, y) in start {
            roots.push(Disc {
                at: [fixed(x)?, fixed(y)?],
                zero: [false; 2],
                radius: Int::ZERO,
            });
        }
        let mut discs = Discs {
            f: f.to_vec(),
            bits: FIRST,
            roots,
        };
        for _ in 0..4 {
            discs.improve()?;
            if discs.prove() {
                return Some(discs);
            }
            if discs.bits < 4 * FIRST {
                discs.more_bits();
            }
        }
        None
    }

    fn more_bits(&mut self) {
        let old = self.bits;
        self.bits *= 2;
        for r in &mut self.roots {
            r.at = [&r.at[0] << old, &r.at[1] << old];
            r.radius = &r.radius << old;
        }
    }

    /// One step of Newton's method for every root, and the radii after it.
    fn improve(&mut self) -> Option<()> {
        for i in 0..self.roots.len() {
            let ((fx, fy), (dx, dy)) = self.values(&self.roots[i].at);
            let size = &dx * &dx + &dy * &dy;
            if size.is_zero() {
                return None;
            }
            // f/f' = f*conj(f')/|f'|**2, over 2**bits already
            let step = [&fx * &dx + &fy * &dy, &fy * &dx - &fx * &dy];
            for (k, step) in step.iter().enumerate() {
                let r = &mut self.roots[i];
                if !r.zero[k] {
                    r.at[k] = &r.at[k] - &step.floor_div(&size).expect("not 0");
                }
            }
            let ((fx, fy), (dx, dy)) = self.values(&self.roots[i].at);
            let above = (&fx * &fx + &fy * &fy).isqrt()? + 1;
            let below = (&dx * &dx + &dy * &dy).isqrt()?;
            if below.is_zero() {
                return None;
            }
            let n = Int::from(self.f.len() - 1);
            self.roots[i].radius = (above * n).floor_div(&below).expect("not 0") + 1;
        }
        Some(())
    }

    /// `f` and `f'` at a point over `2**bits`, exactly: over `2**(n*bits)`
    /// and `2**((n - 1)*bits)`.
    fn values(&self, [x, y]: &[Int; 2]) -> ((Int, Int), (Int, Int)) {
        let times = |(a, b): &(Int, Int)| {
            if y.is_zero() {
                (a * x, b * x)
            } else {
                (a * x - b * y, a * y + b * x)
            }
        };
        let mut value = (self.f[0].clone(), Int::ZERO);
        let mut slope = (Int::ZERO, Int::ZERO);
        for (i, c) in self.f.iter().enumerate().skip(1) {
            let s = times(&slope);
            slope = (s.0 + &value.0, s.1 + &value.1);
            let v = times(&value);
            value = (v.0 + (c << (i as u64 * self.bits)), v.1);
        }
        (value, slope)
    }

    /// Whether no two discs touch; finds the coordinates that are 0 then.
    fn prove(&mut self) -> bool {
        let apart = |a: &[Int; 2], r: &Int, b: &Disc| {
            let (x, y) = (&a[0] - &b.at[0], &a[1] - &b.at[1]);
            let r = r + &b.radius;
            &x * &x + &y * &y > &r * &r
        };
        let n = self.roots.len();
        self.roots.iter_mut().for_each(|r| r.zero = [false; 2]);
        for i in 0..n {
            for j in i + 1..n {
                if !apart(&self.roots[i].at, &self.roots[i].radius, &self.roots[j]) {
                    return false;
                }
            }
        }
        // The mirror image of a root on the real axis is a root as well, and
        // for an even or odd polynomial the one on the imaginary axis too. If
        // its disc touches that of no other root, the root is its own image.
        let odd = |k: usize| self.f.iter().rev().skip(k).step_by(2).all(Int::is_zero);
        let symmetric = [odd(0) || odd(1), true];
        for i in 0..n {
            for k in 0..2 {
                let r = &self.roots[i];
                if !symmetric[k] || r.zero[k] || r.at[k].abs() > r.radius {
                    continue;
                }
                let mut image = r.at.clone();
                image[k] = -&image[k];
                let radius = &r.radius;
                let own = |(j, other): (usize, &Disc)| j == i || apart(&image, radius, other);
                if self.roots.iter().enumerate().all(own) {
                    let r = &mut self.roots[i];
                    // (the disc stays around the root when its centre moves)
                    r.radius = &r.radius + &r.at[k].abs();
                    r.at[k] = Int::ZERO;
                    r.zero[k] = true;
                }
            }
        }
        true
    }

    /// On which side of `m` the coordinate `k` (0 the real, 1 the imaginary
    /// part) of each root is; `size` tells how far from it they can be
    /// expected to be. `None` if that stays open.
    fn sides(&mut self, k: usize, m: &Rational, size: &Rational) -> Option<Vec<Ordering>> {
        self.sides_among(0..self.roots.len(), k, m, size)
    }

    /// [`Discs::sides`] of the roots with the numbers `which`.
    fn sides_among(
        &mut self,
        which: Range<usize>,
        k: usize,
        m: &Rational,
        size: &Rational,
    ) -> Option<Vec<Ordering>> {
        loop {
            // (compared over the denominator of m)
            let line = m.numer() << self.bits;
            let side = |r: &Disc| {
                if r.zero[k] {
                    return Some(Int::ZERO.cmp(m.numer()));
                }
                let own = &r.at[k] * m.denom() - &line;
                (own.abs() > &r.radius * m.denom()).then(|| own.cmp(&Int::ZERO))
            };
            let sides: Option<Vec<Ordering>> = self.roots[which.clone()].iter().map(side).collect();
            if sides.is_some() {
                return sides;
            }
            // Far more digits than the question has: it is on the line.
            let radius = self.roots.iter().map(|r| &r.radius).max()?;
            let small = &(radius * size.denom()) << 48 < size.numer() << self.bits;
            if small || self.bits >= LAST {
                let sides = self.sides_of_symmetry(k, m)?;
                return Some(sides[which].to_vec());
            }
            self.more_bits();
            self.improve()?;
            if !self.prove() {
                return None;
            }
        }
    }

    /// [`Discs::sides`] where a root seems to be on the line itself: proven if
    /// the polynomial is symmetric about a vertical line, for a root whose
    /// mirror image can be no other root.
    fn sides_of_symmetry(&self, k: usize, m: &Rational) -> Option<Vec<Ordering>> {
        if k != 0 || !self.symmetric_about(m) {
            return None;
        }
        // (over the denominator of m, all of it)
        let den = m.denom();
        let line = m.numer() << self.bits;
        let side = |(i, r): (usize, &Disc)| {
            let own = &r.at[0] * den - &line;
            if own.abs() > &r.radius * den {
                return Some(own.cmp(&Int::ZERO));
            }
            let image = &line - &own;
            let apart = |o: &Disc| {
                let (x, y) = (&image - &o.at[0] * den, (&r.at[1] - &o.at[1]) * den);
                let sum = (&r.radius + &o.radius) * den;
                &x * &x + &y * &y > &sum * &sum
            };
            let mut others = self.roots.iter().enumerate();
            (others.all(|(j, o)| j == i || apart(o))).then_some(Ordering::Equal)
        };
        self.roots.iter().enumerate().map(side).collect()
    }

    /// Whether `f(m + x)` is an even or an odd polynomial in `x`.
    fn symmetric_about(&self, m: &Rational) -> bool {
        // q**n*f((x + p)/q), by Horner's scheme
        let (p, q) = (m.numer(), m.denom());
        let mut power = Int::ONE;
        let mut g: Vec<Int> = Vec::with_capacity(self.f.len());
        for c in &self.f {
            // g = g*(x + p) + c*q**i
            let mut last = Int::ZERO;
            for a in g.iter_mut() {
                let own = &*a + &(&last * p);
                last = std::mem::replace(a, own);
            }
            g.push(&last * p + c * &power);
            power = &power * q;
        }
        let zero = |skip: usize| g.iter().rev().skip(skip).step_by(2).all(Int::is_zero);
        zero(0) || zero(1)
    }

    /// Halves the rectangle from `a` to `b`, which holds one root (its lower
    /// and its right edge do not belong to it), across its longer side until
    /// its width is below `dx` and its height below `dy`: the last one that
    /// holds the root. It is larger than wanted if a step stays undecided.
    pub fn narrow(
        &mut self,
        a: &Point,
        b: &Point,
        dx: &Rational,
        dy: &Rational,
    ) -> Option<(Point, Point)> {
        let ((mut u, mut v), (mut s, mut t)) = (a.clone(), b.clone());
        let (mut width, mut height) = (&s - &u, &t - &v);
        let size = (&width).min(&height).clone();
        let left = self.sides(0, &u, &size)?;
        let right = self.sides(0, &s, &size)?;
        let low = self.sides(1, &v, &size)?;
        let high = self.sides(1, &t, &size)?;
        let holds = |i: &usize| {
            left[*i].is_ge() && right[*i].is_lt() && low[*i].is_gt() && high[*i].is_le()
        };
        let mut inside = (0..self.roots.len()).filter(holds);
        let (Some(i), None) = (inside.next(), inside.next()) else {
            return None;
        };
        while width >= *dx || height >= *dy {
            let across = width > height;
            let (from, to, k) = if across { (&u, &s, 0) } else { (&v, &t, 1) };
            let m = half(&(from + to));
            let long = if across { &width } else { &height };
            let Some(side) = self.sides_among(i..i + 1, k, &m, long) else {
                break;
            };
            match (across, side[0]) {
                (true, Ordering::Less) => s = m,
                (true, _) => u = m,
                (false, Ordering::Greater) => v = m,
                (false, _) => t = m,
            }
            if across {
                width = half(&width);
            } else {
                height = half(&height);
            }
        }
        Some(((u, v), (s, t)))
    }

    /// The number of roots in the rectangle from `a` to `b`: without its
    /// lower and its right edge (`exclude=True`), or with all of them.
    /// `None` also where `closed` and a root is on an edge, unless
    /// `on_axis` allows that on the real axis.
    pub fn count(&mut self, a: &Point, b: &Point, closed: bool, on_axis: bool) -> Option<i64> {
        let size = (&b.0 - &a.0).min(&b.1 - &a.1);
        if size.signum() <= 0 {
            return None;
        }
        let left = self.sides(0, &a.0, &size)?;
        let right = self.sides(0, &b.0, &size)?;
        let low = self.sides(1, &a.1, &size)?;
        let high = self.sides(1, &b.1, &size)?;
        let mut n = 0;
        for i in 0..self.roots.len() {
            if left[i].is_lt() || right[i].is_gt() || low[i].is_lt() || high[i].is_gt() {
                continue;
            }
            if closed {
                let upright = left[i].is_eq() || right[i].is_eq() || high[i].is_eq();
                if upright || low[i].is_eq() && !(on_axis && a.1.is_zero()) {
                    return None;
                }
                n += 1;
            } else if right[i].is_lt() && low[i].is_gt() {
                n += 1;
            }
        }
        Some(n)
    }
}

/// All roots in floating point, by Aberth's method: only a start, nothing is
/// claimed about them.
fn approximate(f: &[Int]) -> Option<Vec<(f64, f64)>> {
    let n = f.len() - 1;
    // (scaled by a power of two, so that the coefficients fit)
    let top = f.iter().map(Int::bit_length).max()?;
    let shift = top.saturating_sub(900);
    let f: Vec<f64> = f
        .iter()
        .map(|c| (c >> shift).to_f64())
        .collect::<Option<_>>()?;
    if f[0] == 0.0 {
        return None;
    }
    let f: Vec<f64> = f.iter().map(|c| c / f[0]).collect();
    if f.iter().any(|c| !c.is_finite()) {
        return None;
    }
    let mut z = starts(&f);
    let mul = |a: (f64, f64), b: (f64, f64)| (a.0 * b.0 - a.1 * b.1, a.0 * b.1 + a.1 * b.0);
    let div = |a: (f64, f64), b: (f64, f64)| {
        let d = b.0 * b.0 + b.1 * b.1;
        ((a.0 * b.0 + a.1 * b.1) / d, (a.1 * b.0 - a.0 * b.1) / d)
    };
    for _ in 0..200 {
        let mut moved = false;
        for i in 0..n {
            let own = z[i];
            // far out by the reversed polynomial, whose values stay small
            let far = own.0.hypot(own.1) > 1.0;
            let at = if far { div((1.0, 0.0), own) } else { own };
            let (mut v, mut d) = ((0.0, 0.0), (0.0, 0.0));
            for j in 0..=n {
                let c = if far { f[n - j] } else { f[j] };
                let e = mul(d, at);
                d = (e.0 + v.0, e.1 + v.1);
                let w = mul(v, at);
                v = (w.0 + c, w.1);
            }
            if v == (0.0, 0.0) {
                continue;
            }
            // f'/f, for f(z) = z**n*g(1/z): n/z - g'/(z**2*g)
            let mut newton = div(d, v);
            if far {
                let g = mul(newton, mul(at, at));
                newton = (n as f64 * at.0 - g.0, n as f64 * at.1 - g.1);
            }
            let mut sum = (0.0, 0.0);
            for (j, other) in z.iter().enumerate() {
                if j != i {
                    let t = div((1.0, 0.0), (own.0 - other.0, own.1 - other.1));
                    sum = (sum.0 + t.0, sum.1 + t.1);
                }
            }
            let step = div((1.0, 0.0), (newton.0 - sum.0, newton.1 - sum.1));
            if !step.0.is_finite() || !step.1.is_finite() {
                return None;
            }
            z[i] = (own.0 - step.0, own.1 - step.1);
            moved |= step.0.hypot(step.1) > 1e-14 * own.0.hypot(own.1);
        }
        if !moved {
            break;
        }
    }
    let limit = 2f64.powi(900);
    z.iter()
        .all(|(x, y)| x.abs() < limit && y.abs() < limit)
        .then_some(z)
}

/// Bini's starting points: on circles whose radii are the slopes of the
/// upper convex hull of the logarithms of the coefficients.
fn starts(f: &[f64]) -> Vec<(f64, f64)> {
    let n = f.len() - 1;
    // (by ascending powers)
    let logs: Vec<(usize, f64)> = (0..=n)
        .filter(|i| f[n - i] != 0.0)
        .map(|i| (i, f[n - i].abs().ln()))
        .collect();
    let mut hull: Vec<(usize, f64)> = Vec::new();
    for p in logs {
        while let [.., a, b] = &hull[..] {
            let slope = |s: &(usize, f64), t: &(usize, f64)| (t.1 - s.1) / (t.0 - s.0) as f64;
            if slope(a, b) > slope(b, &p) {
                break;
            }
            hull.pop();
        }
        hull.push(p);
    }
    // (roots at 0)
    let mut z = vec![(1e-30, 1e-30); hull[0].0];
    for (k, w) in hull.windows(2).enumerate() {
        let count = w[1].0 - w[0].0;
        let radius = ((w[0].1 - w[1].1) / count as f64).exp();
        for j in 0..count {
            let angle = std::f64::consts::TAU * j as f64 / count as f64 + 0.7 + k as f64;
            z.push((radius * angle.cos(), radius * angle.sin()));
        }
    }
    z
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::domain::Dom;
    use crate::el::El;
    use crate::rootisolation::{self as iso, Exclude, keeping_edges};
    use crate::sqfreetools::dup_sqf_part;

    fn random(state: &mut u64, n: i64) -> i64 {
        *state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (*state >> 33) as i64 % (2 * n + 1) - n
    }

    /// Square-free polynomials, some with roots on the axes.
    fn polynomials() -> Vec<Vec<El>> {
        let mut state = 5;
        let mut all: Vec<Vec<i64>> = vec![
            vec![1, 0, 1],
            vec![1, 1, 1],
            vec![1, -3, 5],
            vec![1, 2, 6, 5, 4],
            vec![1, 0, 0, 0, 1],
            vec![1, 0, 0, 0, 0, 0, -1],
            vec![1, 0, 5, 0, 4],
            vec![1, 0, 5, 0, 4, 0],
            vec![1, -1, 1, -1, 1],
            vec![1, 0, 0, 0, -1, 1],
            vec![1, 2, 3, 4, 5, 6, 7, 8],
            vec![1, 0, -2, 0, 0, 0, 1],
        ];
        for i in 0..60 {
            let n = 3 + i % 6;
            let mut f: Vec<i64> = (0..n).map(|_| random(&mut state, 9)).collect();
            if i % 4 == 0 {
                f.iter_mut().skip(1).step_by(2).for_each(|c| *c = 0);
            }
            f[0] = f[0].max(1);
            all.push(f);
        }
        let int = |c: &i64| El::Int(Int::from(*c));
        all.iter()
            .map(|f| dup_sqf_part(&f.iter().map(int).collect::<Vec<_>>(), &Dom::ZZ))
            .collect()
    }

    #[test]
    fn same_rectangles_as_the_exact_count() {
        let mut found = 0;
        for f in polynomials() {
            let isolate = || iso::dup_isolate_complex_roots_sqf(&f, &Dom::ZZ, None, None, None);
            let (own, theirs) = (isolate(), keeping_edges(isolate));
            let tuples =
                |v: &[iso::ComplexInterval]| -> Vec<_> { v.iter().map(|c| c.as_tuple()).collect() };
            assert_eq!(tuples(&own), tuples(&theirs), "{f:?}");
            let size = Rational::new(Int::ONE, Int::from(1000)).unwrap();
            let less = Rational::new(Int::ONE, Int::from(30)).unwrap();
            for (a, b) in own.iter().zip(&theirs).step_by(2) {
                let refine = |c: &iso::ComplexInterval| c.refine_size(&size, &size).as_tuple();
                assert_eq!(refine(a), keeping_edges(|| refine(b)), "{f:?}");
                let flat = |c: &iso::ComplexInterval| c.refine_size(&less, &size).as_tuple();
                assert_eq!(flat(a), keeping_edges(|| flat(b)), "{f:?}");
                // what is known of the edges is the same as well, when asked
                let edges = |c: &iso::ComplexInterval| {
                    let c = c.refine_size(&size, &size);
                    let r = c.r.with_edges(&c.f1, &c.f2);
                    (r.a, r.b, r.i, r.q, r.f1, r.f2)
                };
                assert_eq!(edges(a), keeping_edges(|| edges(b)), "{f:?}");
                found += 1;
            }
        }
        assert!(found > 80);
    }

    #[test]
    fn same_count_in_a_rectangle() {
        let mut state = 11;
        for f in polynomials() {
            for _ in 0..6 {
                let mut q = || {
                    let n = Int::from(random(&mut state, 8));
                    Rational::new(n, Int::from(2)).unwrap()
                };
                let (a, b, w, h) = (q(), q(), q().abs(), q().abs());
                if w.is_zero() || h.is_zero() {
                    continue;
                }
                let (a, b) = ((a.clone(), b.clone()), (&a + &w, &b + &h));
                let count = || {
                    let (a, b) = (Some(&a), Some(&b));
                    iso::dup_count_complex_roots(&f, &Dom::ZZ, a, b, &Exclude::Nothing)
                };
                let own = std::panic::catch_unwind(std::panic::AssertUnwindSafe(count)).ok();
                let theirs = || std::panic::catch_unwind(std::panic::AssertUnwindSafe(count)).ok();
                assert_eq!(own, keeping_edges(theirs), "{f:?} in {a:?}, {b:?}");
            }
        }
    }
}
