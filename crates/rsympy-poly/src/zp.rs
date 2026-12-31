//! Polynomials in one variable over GF(p) in machine words, for the
//! functions of `galoistools`: coefficients from the leading one down,
//! from 0 to p - 1, without leading zeros.
//!
//! Sums of products are reduced once at the end where they fit a word.

use rsympy_ntheory::with_nt;
use rsympy_num::Int;

use crate::domain::zz_invert;
use crate::kernels::add_product;

pub type Zpoly = Vec<u64>;

/// Larger moduli are left to `galoistools`.
const MAX_BITS: u32 = 55;

/// Arithmetic modulo p.
#[derive(Clone, Copy)]
pub struct Zp {
    pub p: u64,
    /// `2**64 // p`, to divide by p with a multiplication.
    m: u64,
    bits: u32,
}

pub fn strip(mut f: Zpoly) -> Zpoly {
    let zeros = f.iter().take_while(|&&c| c == 0).count();
    f.drain(..zeros);
    f
}

fn is_one(f: &[u64]) -> bool {
    f == [1]
}

pub fn ints(f: &[u64]) -> Vec<Int> {
    f.iter().map(|&c| Int::from(c)).collect()
}

fn sorted(mut factors: Vec<Zpoly>) -> Vec<Zpoly> {
    factors.sort_by(|a, b| a.len().cmp(&b.len()).then_with(|| a.cmp(b)));
    factors
}

impl Zp {
    pub fn new(p: &Int) -> Option<Zp> {
        let p = p.as_u64().filter(|p| (2..1 << MAX_BITS).contains(p))?;
        Some(Zp {
            p,
            m: (u128::MAX >> 64).wrapping_div(u128::from(p)) as u64,
            bits: u64::BITS - p.leading_zeros(),
        })
    }

    /// `f` in words, if it is one that `galoistools` makes itself.
    pub fn words(&self, f: &[Int]) -> Option<Zpoly> {
        let word = |c: &Int| c.as_u64().filter(|&c| c < self.p);
        if f.first().is_some_and(Int::is_zero) {
            return None;
        }
        f.iter().map(word).collect()
    }

    /// Any integers modulo p.
    pub fn trunc(&self, f: &[Int]) -> Zpoly {
        let p = Int::from(self.p);
        let word = |c: &Int| match c.as_i64() {
            Some(c) => c.rem_euclid(self.p as i64) as u64,
            None => c.py_mod(&p).expect("p > 1").as_u64().expect("less than p"),
        };
        strip(f.iter().map(word).collect())
    }

    #[inline]
    fn reduce(&self, x: u64) -> u64 {
        let q = ((u128::from(x) * u128::from(self.m)) >> 64) as u64;
        let r = x - q * self.p;
        if r >= self.p { r - self.p } else { r }
    }

    #[inline]
    pub fn times(&self, a: u64, b: u64) -> u64 {
        if self.bits <= 32 {
            self.reduce(a * b)
        } else {
            (u128::from(a) * u128::from(b) % u128::from(self.p)) as u64
        }
    }

    #[inline]
    fn minus(&self, a: u64, b: u64) -> u64 {
        if a >= b { a - b } else { a + self.p - b }
    }

    #[inline]
    fn plus(&self, a: u64, b: u64) -> u64 {
        let c = a + b;
        if c >= self.p { c - self.p } else { c }
    }

    /// Whether sums of `n` products fit a word of `width` bits.
    fn fits(&self, n: usize, width: u32) -> bool {
        2 * self.bits + (usize::BITS - n.leading_zeros()) <= width
    }

    pub fn inv(&self, a: u64) -> u64 {
        crate::divide::invert(a, self.p).unwrap_or_else(|| {
            // (raises the error of a composite p)
            zz_invert(&Int::from(a), &Int::from(self.p))
                .as_u64()
                .expect("less than p")
        })
    }

    pub fn mul_ground(&self, f: &[u64], a: u64) -> Zpoly {
        if a == 0 {
            return vec![];
        }
        f.iter().map(|&c| self.times(c, a)).collect()
    }

    pub fn monic(&self, f: Zpoly) -> Zpoly {
        match f.first() {
            None | Some(1) => f,
            Some(&lc) => self.mul_ground(&f, self.inv(lc)),
        }
    }

    /// `f + g` or `f - g`.
    fn join(&self, f: &[u64], g: &[u64], op: impl Fn(u64, u64) -> u64) -> Zpoly {
        let n = f.len().max(g.len());
        let (a, b) = (n - f.len(), n - g.len());
        let at = |f: &[u64], d: usize, i: usize| if i < d { 0 } else { f[i - d] };
        strip((0..n).map(|i| op(at(f, a, i), at(g, b, i))).collect())
    }

    pub fn add(&self, f: &[u64], g: &[u64]) -> Zpoly {
        self.join(f, g, |a, b| self.plus(a, b))
    }

    pub fn sub(&self, f: &[u64], g: &[u64]) -> Zpoly {
        self.join(f, g, |a, b| self.minus(a, b))
    }

    /// The product as sums that are not reduced, if a word holds them, and
    /// else reduced.
    fn sums(&self, f: &[u64], g: &[u64]) -> Vec<u64> {
        if f.is_empty() || g.is_empty() {
            return vec![];
        }
        let len = f.len() + g.len() - 1;
        if self.fits(f.len().min(g.len()), 63) {
            let [a, b] = [f, g].map(|f| f.iter().map(|&c| c as i64).collect::<Vec<_>>());
            let mut out = vec![0i64; len];
            add_product(&a, &b, &mut out);
            return out.into_iter().map(|c| c as u64).collect();
        }
        let [a, b] = [f, g].map(|f| f.iter().map(|&c| i128::from(c)).collect::<Vec<_>>());
        let mut out = vec![0i128; len];
        add_product(&a, &b, &mut out);
        let p = i128::from(self.p);
        out.into_iter().map(|c| (c % p) as u64).collect()
    }

    pub fn mul(&self, f: &[u64], g: &[u64]) -> Zpoly {
        rsympy_num::limit::tick();
        let mut h = self.sums(f, g);
        h.iter_mut().for_each(|c| *c = self.reduce(*c));
        // (nothing cancels in the leading term but for a composite p)
        strip(h)
    }

    /// Divides sums by `g`: the quotient takes the first places of `r`, and
    /// the remainder is reduced.
    fn divide(&self, r: &mut [u64], g: &[u64]) {
        let (inv, dg) = (self.inv(g[0]), g.len() - 1);
        let end = r.len() - dg;
        if self.fits(dg.min(end) + 1, 63) {
            for i in 0..end {
                let c = self.times(self.reduce(r[i]), inv);
                r[i] = c;
                if c != 0 {
                    let minus = self.p - c;
                    for (o, &b) in r[i + 1..].iter_mut().zip(&g[1..]) {
                        *o += minus * b;
                    }
                }
            }
            r[end..].iter_mut().for_each(|c| *c = self.reduce(*c));
            return;
        }
        let p = u128::from(self.p);
        let mut w: Vec<u128> = r.iter().map(|&c| u128::from(c)).collect();
        for i in 0..end {
            let c = (w[i] % p) as u64;
            let c = self.times(c, inv);
            w[i] = u128::from(c);
            if c != 0 {
                let minus = u128::from(self.p - c);
                for (o, &b) in w[i + 1..].iter_mut().zip(&g[1..]) {
                    // (110 bits each: room for 2**17 of them)
                    *o += minus * u128::from(b);
                }
                if i & 0xffff == 0xffff {
                    w[i + 1..].iter_mut().for_each(|c| *c %= p);
                }
            }
        }
        for (o, c) in r.iter_mut().zip(w) {
            *o = (c % p) as u64;
        }
    }

    /// The remainder of sums, which may be large, or of a polynomial.
    fn rest(&self, mut r: Vec<u64>, g: &[u64]) -> Zpoly {
        if r.len() < g.len() {
            r.iter_mut().for_each(|c| *c = self.reduce(*c));
            return strip(r);
        }
        // the products already added leave less room: they count as one
        // more row each, which `fits` does not know
        if !self.fits(r.len() + g.len(), 63) {
            r.iter_mut().for_each(|c| *c = self.reduce(*c));
        }
        self.divide(&mut r, g);
        let end = r.len() + 1 - g.len();
        r.drain(..end);
        strip(r)
    }

    pub fn div(&self, f: &[u64], g: &[u64]) -> (Zpoly, Zpoly) {
        if f.len() < g.len() {
            return (vec![], f.to_vec());
        }
        let mut q = f.to_vec();
        self.divide(&mut q, g);
        let r = q.split_off(f.len() + 1 - g.len());
        (q, strip(r))
    }

    pub fn rem(&self, f: &[u64], g: &[u64]) -> Zpoly {
        self.rest(f.to_vec(), g)
    }

    fn quo(&self, f: &[u64], g: &[u64]) -> Zpoly {
        self.div(f, g).0
    }

    /// `f*g` modulo `m`.
    fn mul_mod(&self, f: &[u64], g: &[u64], m: &[u64]) -> Zpoly {
        self.rest(self.sums(f, g), m)
    }

    pub fn gcd(&self, f: &[u64], g: &[u64]) -> Zpoly {
        let (mut f, mut g) = (f.to_vec(), g.to_vec());
        while !g.is_empty() {
            let r = self.rest(f, &g);
            (f, g) = (g, r);
        }
        self.monic(f)
    }

    /// `(s, t, h)` with `s*f + t*g = h`; neither is 0.
    pub fn gcdex(&self, f: &[u64], g: &[u64]) -> (Zpoly, Zpoly, Zpoly) {
        let (i0, i1) = (self.inv(f[0]), self.inv(g[0]));
        let (mut r0, mut r1) = (self.mul_ground(f, i0), self.mul_ground(g, i1));
        let (mut s0, mut s1) = (vec![i0], vec![]);
        let (mut t0, mut t1) = (vec![], vec![i1]);
        loop {
            let (q, r) = self.div(&r0, &r1);
            if r.is_empty() {
                return (s1, t1, r1);
            }
            let inv = self.inv(r[0]);
            (r0, r1) = (r1, self.mul_ground(&r, inv));
            let next = |a: &[u64], b: &[u64]| self.mul_ground(&self.sub(a, &self.mul(b, &q)), inv);
            let (s, t) = (next(&s0, &s1), next(&t0, &t1));
            (s0, s1) = (s1, s);
            (t0, t1) = (t1, t);
        }
    }

    /// `f**n` modulo g.
    pub fn pow_mod(&self, f: &[u64], n: &Int, g: &[u64]) -> Zpoly {
        let bits = n.bit_length();
        if bits == 0 {
            return vec![1];
        }
        let f = self.rem(f, g);
        let mut h = f.clone();
        for i in (0..bits - 1).rev() {
            h = self.mul_mod(&h, &h, g);
            if n.bit(i) {
                h = if f == [1, 0] {
                    h.push(0);
                    self.rest(h, g)
                } else {
                    self.mul_mod(&h, &f, g)
                };
            }
        }
        h
    }

    pub fn diff(&self, f: &[u64]) -> Zpoly {
        let n = f.len().saturating_sub(1);
        let c = |i: usize| self.times(f[i], (n - i) as u64 % self.p);
        strip((0..n).map(c).collect())
    }

    /// `x**(i*p)` modulo g, for i below its degree.
    pub fn frobenius_base(&self, g: &[u64]) -> Vec<Zpoly> {
        let n = g.len() - 1;
        if n == 0 {
            return vec![];
        }
        let mut b = vec![vec![1]];
        if self.p < n as u64 {
            for i in 1..n {
                let mut f = b[i - 1].clone();
                if !f.is_empty() {
                    f.resize(f.len() + self.p as usize, 0);
                }
                b.push(self.rest(f, g));
            }
        } else if n > 1 {
            b.push(self.pow_mod(&[1, 0], &Int::from(self.p), g));
            for i in 2..n {
                b.push(self.mul_mod(&b[i - 1], &b[1], g));
            }
        }
        b
    }

    /// The same for a divisor of `g`.
    fn smaller_base(&self, mut b: Vec<Zpoly>, g: &[u64]) -> Vec<Zpoly> {
        b.truncate(g.len() - 1);
        b.iter_mut().for_each(|b| *b = self.rem(b, g));
        b
    }

    /// `f**p` modulo g.
    pub fn frobenius_map(&self, f: &[u64], g: &[u64], b: &[Zpoly]) -> Zpoly {
        let f = &if f.len() >= g.len() {
            self.rem(f, g)
        } else {
            f.to_vec()
        };
        let n = b.iter().take(f.len()).map(Vec::len).max().unwrap_or(0);
        let rows = f.iter().rev().zip(b).filter(|(c, _)| **c != 0);
        if self.fits(f.len(), 63) {
            let mut h = vec![0u64; n];
            for (&c, b) in rows {
                for (o, &b) in h[n - b.len()..].iter_mut().zip(b) {
                    *o += c * b;
                }
            }
            h.iter_mut().for_each(|c| *c = self.reduce(*c));
            return strip(h);
        }
        let mut h = vec![0u128; n];
        for (&c, b) in rows {
            for (o, &b) in h[n - b.len()..].iter_mut().zip(b) {
                *o += u128::from(c) * u128::from(b);
            }
        }
        let p = u128::from(self.p);
        strip(h.into_iter().map(|c| (c % p) as u64).collect())
    }

    fn pow_pnm1d2(&self, f: &[u64], n: i64, g: &[u64], b: &[Zpoly]) -> Zpoly {
        let f = self.rem(f, g);
        let (mut h, mut r) = (f.clone(), f);
        for _ in 1..n {
            h = self.frobenius_map(&h, g, b);
            r = self.mul_mod(&r, &h, g);
        }
        self.pow_mod(&r, &Int::from((self.p - 1) / 2), g)
    }

    fn sub_x(&self, f: &[u64]) -> Zpoly {
        self.sub(f, &[1, 0])
    }

    /// `gf_ddf_zassenhaus`: the products of the factors of each degree.
    pub fn ddf_zassenhaus(&self, f: &[u64]) -> Vec<(Zpoly, i64)> {
        let (mut i, mut g, mut f) = (1, vec![1, 0], f.to_vec());
        let mut factors = vec![];
        let mut b = self.frobenius_base(&f);
        while 2 * i < f.len() {
            g = self.frobenius_map(&g, &f, &b);
            let h = self.gcd(&f, &self.sub_x(&g));
            if !is_one(&h) {
                f = self.quo(&f, &h);
                g = self.rem(&g, &f);
                b = self.smaller_base(b, &f);
                factors.push((h, i as i64));
            }
            i += 1;
        }
        if !is_one(&f) {
            let d = f.len() as i64 - 1;
            factors.push((f, d));
        }
        factors
    }

    /// `gf_random(n, p, K)`.
    fn random(&self, n: i64) -> Zpoly {
        let width = self.p as f64;
        let mut f = vec![1];
        with_nt(|nt| {
            f.extend((0..n).map(|_| (0.0 + width * nt.rng.random()) as u64));
        });
        f
    }

    /// `gf_edf_zassenhaus`: the factors of `f`, all of degree `n`, which is
    /// not 0. `b` is the Frobenius base of `f`, if it is known.
    pub fn edf_zassenhaus(&self, f: &[u64], n: i64, b: Option<Vec<Zpoly>>) -> Vec<Zpoly> {
        let mut factors = vec![f.to_vec()];
        let degree = f.len() as i64 - 1;
        if degree <= n {
            return factors;
        }
        let count = (degree / n) as usize;
        let two = self.p == 2;
        let b = match b {
            _ if two => vec![],
            Some(b) => b,
            None => self.frobenius_base(f),
        };
        let mut t = vec![1, 0];
        while factors.len() < count {
            let g = if two {
                let (mut h, mut r) = (t.clone(), t.clone());
                for _ in 0..n - 1 {
                    r = self.mul_mod(&r, &r, f);
                    h = self.add(&h, &r);
                }
                t.extend([0, 0]);
                self.gcd(f, &h)
            } else {
                let mut r = self.random(2 * n - 1);
                // (a random number may round up to p)
                if r.iter().any(|&c| c >= self.p) {
                    r.iter_mut().for_each(|c| *c %= self.p);
                }
                let h = self.pow_pnm1d2(&r, n, f, &b);
                self.gcd(f, &self.sub(&h, &[1]))
            };
            if !is_one(&g) && g != f {
                let h = self.quo(f, &g);
                let base = |g: &[u64]| (!two).then(|| self.smaller_base(b.clone(), g));
                let (bg, bh) = (base(&g), base(&h));
                factors = self.edf_zassenhaus(&g, n, bg);
                factors.extend(self.edf_zassenhaus(&h, n, bh));
            }
        }
        sorted(factors)
    }

    pub fn zassenhaus(&self, f: &[u64]) -> Vec<Zpoly> {
        let parts = self.ddf_zassenhaus(f);
        let split = |(f, n): &(Zpoly, i64)| self.edf_zassenhaus(f, *n, None);
        sorted(parts.iter().flat_map(split).collect())
    }

    /// Whether a polynomial has no factor twice.
    pub fn sqf_p(&self, f: &[u64]) -> bool {
        f.is_empty() || self.gcd(f, &self.diff(f)).len() == 1
    }

    /// `gf_sqf_list` of a monic polynomial.
    pub fn sqf_list(&self, f: &[u64]) -> Vec<(Zpoly, i64)> {
        let mut factors = vec![];
        let (mut f, mut n) = (f.to_vec(), 1);
        if f.len() < 2 {
            return factors;
        }
        loop {
            let df = self.diff(&f);
            if !df.is_empty() {
                let mut g = self.gcd(&f, &df);
                let mut h = self.quo(&f, &g);
                let mut i = 1;
                while !is_one(&h) {
                    let gg = self.gcd(&g, &h);
                    let hh = self.quo(&h, &gg);
                    if hh.len() > 1 {
                        factors.push((hh, i * n));
                    }
                    g = self.quo(&g, &gg);
                    h = gg;
                    i += 1;
                }
                if is_one(&g) {
                    return factors;
                }
                f = g;
            }
            // f is a polynomial in x**p
            f = f.iter().step_by(self.p as usize).copied().collect();
            n *= self.p as i64;
        }
    }
}
