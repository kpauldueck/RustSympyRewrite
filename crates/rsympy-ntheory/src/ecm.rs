//! Port of `sympy.ntheory.ecm._ecm_one_factor`: Lenstra's elliptic curve
//! method on Montgomery curves, with SymPy's seeded curve choice.

use rsympy_num::Int;

use crate::external::{invert, isqrt, md};
use crate::factor::{NtCtx, log_base};
use crate::generate::primerange;

/// The integers modulo `m`.
trait Residues {
    type E: Clone;
    fn read(&self, a: &Int) -> Self::E;
    fn write(&self, a: &Self::E) -> Int;
    fn add(&self, a: &Self::E, b: &Self::E) -> Self::E;
    fn sub(&self, a: &Self::E, b: &Self::E) -> Self::E;
    fn mul(&self, a: &Self::E, b: &Self::E) -> Self::E;
}

struct Big<'a>(&'a Int);

impl Residues for Big<'_> {
    type E = Int;
    fn read(&self, a: &Int) -> Int {
        md(a, self.0)
    }
    fn write(&self, a: &Int) -> Int {
        a.clone()
    }
    fn add(&self, a: &Int, b: &Int) -> Int {
        md(&(a + b), self.0)
    }
    fn sub(&self, a: &Int, b: &Int) -> Int {
        md(&(a - b), self.0)
    }
    fn mul(&self, a: &Int, b: &Int) -> Int {
        md(&(a * b), self.0)
    }
}

/// An odd modulus below `2**126`: the residue `a` is kept as
/// `a*2**128 mod m` (Montgomery's form).
pub(crate) struct Small {
    m: u128,
    /// `-1/m mod 2**64`.
    inverse: u64,
    /// `2**256 mod m`.
    square: u128,
}

fn low(a: u128) -> u64 {
    (a & u128::from(u64::MAX)) as u64
}

impl Small {
    pub(crate) fn new(m: &Int) -> Option<Small> {
        if m.is_even() || m.bit_length() > 126 || !m.is_positive() {
            return None;
        }
        let square = md(&(&Int::ONE << 256), m);
        let m = to_u128(m);
        let mut inverse = 1u64;
        for _ in 0..6 {
            inverse = inverse.wrapping_mul(2u64.wrapping_sub(low(m).wrapping_mul(inverse)));
        }
        let (inverse, square) = (inverse.wrapping_neg(), to_u128(&square));
        Some(Small { m, inverse, square })
    }

    /// The first divisor above 1 that `pollard_rho` meets from `v` with the
    /// polynomial `x**2 + a`, within so many steps.
    pub(crate) fn rho(&self, v: &Int, a: &Int, mut steps: Option<Int>) -> Option<Int> {
        /// The steps whose differences are looked at together.
        const TOGETHER: i64 = 128;
        let n = from_u128(self.m);
        let a = self.read(a);
        let next = |x: &u128| self.add(&self.mul(x, x), &a);
        let divisor = |x: &u128| from_u128(*x).gcd(&n);
        let start = self.read(v);
        // (the factor `2**128` of the residues changes no divisor)
        let (mut u, mut v) = (start, start);
        loop {
            let now = match &steps {
                None => TOGETHER,
                Some(left) => left.as_i64().map_or(TOGETHER, |l| l.min(TOGETHER)),
            };
            if now <= 0 {
                return None;
            }
            steps = steps.map(|left| left - now);
            let before = (u, v);
            let mut product = self.read(&Int::ONE);
            for _ in 0..now {
                u = next(&u);
                v = next(&next(&v));
                product = self.mul(&product, &self.sub(&u, &v));
            }
            if divisor(&product).is_one() {
                continue;
            }
            // one of these: which is seen one by one
            (u, v) = before;
            for _ in 0..now {
                u = next(&u);
                v = next(&next(&v));
                let g = divisor(&self.sub(&u, &v));
                if !g.is_one() {
                    return Some(g);
                }
            }
        }
    }

    /// `a**e` for all `e` in turn, modulo `m`.
    pub(crate) fn pows(&self, a: &Int, exponents: impl Iterator<Item = u64>) -> Int {
        let mut a = self.read(a);
        for e in exponents {
            let base = a;
            for bit in (0..e.max(1).ilog2()).rev() {
                a = self.mul(&a, &a);
                if e >> bit & 1 == 1 {
                    a = self.mul(&a, &base);
                }
            }
        }
        self.write(&a)
    }
}

fn to_u128(a: &Int) -> u128 {
    let word = |k: u64| {
        let part = md(&(a >> k), &(&Int::ONE << 32));
        part.as_u64().expect("32 bits")
    };
    (0..4).fold(0, |s, i| s | u128::from(word(32 * i)) << (32 * i))
}

impl Residues for Small {
    type E = u128;
    fn read(&self, a: &Int) -> u128 {
        let m = from_u128(self.m);
        self.mul(&to_u128(&md(a, &m)), &self.square)
    }
    fn write(&self, a: &u128) -> Int {
        from_u128(self.mul(a, &1))
    }
    fn add(&self, a: &u128, b: &u128) -> u128 {
        let s = a + b;
        if s >= self.m { s - self.m } else { s }
    }
    fn sub(&self, a: &u128, b: &u128) -> u128 {
        if a >= b { a - b } else { a + self.m - b }
    }
    /// `a*b/2**128`, a word of `b` at a time.
    fn mul(&self, a: &u128, b: &u128) -> u128 {
        let (a0, a1) = (low(*a), low(a >> 64));
        let (m0, m1) = (low(self.m), low(self.m >> 64));
        let wide = |x: u64, y: u64| u128::from(x) * u128::from(y);
        // t = t0 + t1*2**64, below 2*m (< 2**127) after each step
        let mut t = 0u128;
        for word in [low(*b), low(b >> 64)] {
            let p0 = wide(a0, word) + u128::from(low(t));
            let p1 = wide(a1, word) + (t >> 64) + (p0 >> 64);
            let q = low(p0).wrapping_mul(self.inverse);
            let r0 = wide(m0, q) + u128::from(low(p0));
            let r1 = wide(m1, q) + u128::from(low(p1)) + (r0 >> 64);
            t = (r1 >> 64) + (p1 >> 64);
            t = (t << 64) + u128::from(low(r1));
        }
        if t >= self.m { t - self.m } else { t }
    }
}

fn from_u128(a: u128) -> Int {
    (0..4).fold(Int::ZERO, |s, i| {
        let word = i64::try_from(low(a >> (96 - 32 * i)) & 0xffff_ffff).expect("32 bits");
        &(&s << 32) + &Int::from(word)
    })
}

/// A point of a curve with the parameter `a24`.
#[derive(Clone)]
struct Xz<E> {
    x: E,
    z: E,
}

fn add<F: Residues>(f: &F, p: &Xz<F::E>, q: &Xz<F::E>, diff: &Xz<F::E>) -> Xz<F::E> {
    let u = f.mul(&f.sub(&p.x, &p.z), &f.add(&q.x, &q.z));
    let v = f.mul(&f.add(&p.x, &p.z), &f.sub(&q.x, &q.z));
    let (add, subt) = (f.add(&u, &v), f.sub(&u, &v));
    Xz {
        x: f.mul(&f.mul(&diff.z, &add), &add),
        z: f.mul(&f.mul(&diff.x, &subt), &subt),
    }
}

fn double<F: Residues>(f: &F, a24: &F::E, p: &Xz<F::E>) -> Xz<F::E> {
    let (u, v) = (f.add(&p.x, &p.z), f.sub(&p.x, &p.z));
    let (u, v) = (f.mul(&u, &u), f.mul(&v, &v));
    let diff = f.sub(&u, &v);
    Xz {
        x: f.mul(&u, &v),
        z: f.mul(&diff, &f.add(&v, &f.mul(a24, &diff))),
    }
}

fn ladder<F: Residues>(f: &F, a24: &F::E, p: &Xz<F::E>, k: &Int) -> Xz<F::E> {
    let mut q = p.clone();
    let mut r = double(f, a24, p);
    for i in (0..k.bit_length().saturating_sub(1)).rev() {
        if k.bit(i) {
            q = add(f, &r, &q, p);
            r = double(f, a24, &r);
        } else {
            r = add(f, &q, &r, p);
            q = double(f, a24, &q);
        }
    }
    q
}

/// A point `(x : z)` of a Montgomery curve modulo `m`.
#[derive(Clone)]
pub struct Point<'a> {
    pub x: Int,
    pub z: Int,
    pub a24: &'a Int,
    pub m: &'a Int,
}

impl<'a> Point<'a> {
    fn pair(&self) -> Xz<Int> {
        let (x, z) = (self.x.clone(), self.z.clone());
        Xz { x, z }
    }

    fn with(&self, p: Xz<Int>) -> Point<'a> {
        Point {
            x: p.x,
            z: p.z,
            ..*self
        }
    }

    pub fn add(&self, q: &Point<'a>, diff: &Point<'a>) -> Point<'a> {
        self.with(add(&Big(self.m), &self.pair(), &q.pair(), &diff.pair()))
    }

    pub fn double(&self) -> Point<'a> {
        self.with(double(&Big(self.m), self.a24, &self.pair()))
    }

    pub fn mont_ladder(&self, k: &Int) -> Point<'a> {
        self.with(ladder(&Big(self.m), self.a24, &self.pair(), k))
    }
}

/// What the curves have in common.
struct Plan {
    b1: Int,
    two_d: Int,
    d: usize,
    k: Int,
    deltas: Vec<Vec<usize>>,
}

/// One curve, from its point `(x : z)`: a factor, or `None`.
fn one_curve<F: Residues>(f: &F, plan: &Plan, n: &Int, a24: &Int, x: &Int, z: &Int) -> Option<Int> {
    let a24 = &f.read(a24);
    let start = Xz {
        x: f.read(x),
        z: f.read(z),
    };
    let q = ladder(f, a24, &start, &plan.k);
    let g = f.write(&q.z).gcd(n);
    if g == *n {
        return None;
    }
    if !g.is_one() {
        return Some(g);
    }
    let q2 = double(f, a24, &q);
    let mut s = vec![q.clone(), add(f, &q2, &q, &q)];
    for i in 2..plan.d {
        s.push(add(f, &s[i - 1], &q2, &s[i - 2]));
    }
    let beta: Vec<F::E> = s.iter().map(|p| f.mul(&p.x, &p.z)).collect();
    let mut g = f.read(&Int::ONE);
    let w = ladder(f, a24, &q, &(&plan.two_d * 2));
    let mut t = ladder(f, a24, &q, &(&plan.b1 - &plan.two_d));
    let mut rr = ladder(f, a24, &q, &(&plan.b1 + &plan.two_d));
    for deltas in &plan.deltas {
        let alpha = f.mul(&rr.x, &rr.z);
        for &i in deltas {
            let u = f.mul(&f.sub(&rr.x, &s[i].x), &f.add(&rr.z, &s[i].z));
            g = f.mul(&g, &f.add(&f.sub(&u, &alpha), &beta[i]));
        }
        let next = add(f, &rr, &w, &t);
        t = std::mem::replace(&mut rr, next);
    }
    let g = n.gcd(&f.write(&g));
    (!g.is_one() && g != *n).then_some(g)
}

/// `_ecm_one_factor(n, B1, B2, max_curve, seed)`: a nontrivial factor of
/// `n`, or `None` if no curve finds one.
pub fn ecm_one_factor(
    nt: &mut NtCtx,
    n: &Int,
    b1: &Int,
    b2: &Int,
    max_curve: &Int,
    seed: &Int,
) -> Option<Int> {
    nt.rng.seed(seed);
    let d_big = isqrt(b2).min(&b1.floor_div(&Int::from(2)).expect("2 != 0") - 1);
    let d = d_big.as_usize().expect("D is small");
    let mut k = Int::ONE;
    for p in primerange(&Int::from(2), &(b1 + 1)) {
        k = &k * &p.pow(log_base(b1, &p) as u64);
    }
    let two_d = &d_big * 2;
    let four_d = &d_big * 4;
    let mut deltas_list: Vec<Vec<usize>> = Vec::new();
    let mut r = b1 + &two_d;
    let r_end = b2 + &two_d;
    while r < r_end {
        let mut deltas: Vec<usize> = primerange(&(&r - &two_d), &(&r + &two_d))
            .iter()
            .map(|q| ((q - &r).abs() >> 1).as_usize().expect("small"))
            .collect();
        // A Python set: the product below doesn't depend on its order.
        deltas.sort_unstable();
        deltas.dedup();
        deltas_list.push(deltas);
        r = &r + &four_d;
    }

    let plan = Plan {
        b1: b1.clone(),
        two_d,
        d,
        k,
        deltas: deltas_list,
    };
    let small = Small::new(n);
    let curves = max_curve.as_u64().expect("small");
    for _ in 0..curves {
        let sigma = nt.rng.randint(&Int::from(6), &(n - 1)).expect("n > 6");
        let u = md(&(&(&sigma * &sigma) - 5), n);
        let v = md(&(&sigma * 4), n);
        let three = Int::from(3);
        let u_3 = u.pow_mod(&three, n).expect("n > 0");
        let inv = invert(&(&(&u_3 * &v) * 16), n);
        let a24 = match inv {
            Ok(inv) => md(
                &(&(&(&v - &u).pow_mod(&three, n).expect("n > 0") * &(&(&u * 3) + &v)) * &inv),
                n,
            ),
            Err(_) => {
                let g = (&(&u_3 * &v) * 2).gcd(n);
                if g == *n {
                    continue;
                }
                return Some(g);
            }
        };
        let z = v.pow_mod(&three, n).expect("n > 0");
        let found = match &small {
            Some(f) => one_curve(f, &plan, n, &a24, &u_3, &z),
            None => one_curve(&Big(n), &plan, n, &a24, &u_3, &z),
        };
        if found.is_some() {
            return found;
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    /// One round of `pollard_rho`, and its first divisor above 1.
    fn rho(n: &Int, v: &Int, a: &Int, steps: i64) -> Option<Int> {
        let next = |x: &Int| md(&(&(x * x) + a), n);
        let (mut u, mut v) = (v.clone(), v.clone());
        for _ in 0..steps {
            u = next(&u);
            v = next(&next(&v));
            let g = (&u - &v).gcd(n);
            if !g.is_one() {
                return Some(g);
            }
        }
        None
    }

    #[test]
    fn same_steps_as_with_int() {
        for i in 0..400 {
            // (odd, with small and large factors)
            let n = &(&Int::from(2 * i + 5) * &Int::from(1_000_003 + 2 * (i % 7)))
                * &Int::from(if i % 3 == 0 { 1i64 } else { 4_294_967_291 });
            let small = Small::new(&n).expect("odd and small");
            let (v, a) = (Int::from(i % 11), Int::from(1 + i % 5));
            for steps in [1, 100, 128, 700] {
                let own = small.rho(&v, &a, Some(Int::from(steps)));
                assert_eq!(own, rho(&n, &v, &a, steps), "{n} {steps}");
            }
            let powers = [2, 9, 625, 1];
            let mut slow = Int::from(i + 2);
            for e in powers {
                slow = slow.pow_mod(&Int::from(e), &n).expect("n > 0");
            }
            assert_eq!(
                small.pows(&Int::from(i + 2), powers.map(|e| e as u64).into_iter()),
                slow
            );
        }
    }
}
