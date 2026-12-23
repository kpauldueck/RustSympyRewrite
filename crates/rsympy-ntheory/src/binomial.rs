//! `binomial_mod` of `sympy.ntheory.residue_ntheory`.

use rsympy_num::Int;

use crate::external::{NtError, NtResult, invert};
use crate::factor::{FactorOpts, NtCtx, factorint};

fn modulo(a: &Int, m: &Int) -> Int {
    a.py_mod(m).expect("a positive modulus")
}

/// Python's `pow(b, e, m)` for `m > 0`, with a negative `e` allowed.
fn py_pow(b: &Int, e: &Int, m: &Int) -> NtResult<Int> {
    let value = |_| NtError::Value("base is not invertible for the given modulus".into());
    if e.is_negative() {
        let b = invert(b, m).map_err(value)?;
        return Ok(b.pow_mod(&-e, m).expect("a positive modulus"));
    }
    Ok(b.pow_mod(e, m).expect("a positive modulus"))
}

fn product(it: impl Iterator<Item = Int>, start: Int) -> Int {
    it.fold(start, |a, b| &a * &b)
}

/// `a // b` over all of `ds` in turn.
fn divide(a: Int, ds: impl Iterator<Item = Int>) -> Int {
    ds.fold(a, |a, d| a.floor_div(&d).expect("a nonzero divisor"))
}

struct PrimePower {
    p: i64,
    q: i64,
    modulo: Int,
}

impl PrimePower {
    fn up_factorial(&self, u: &Int) -> NtResult<Int> {
        let (p, q) = (self.p, self.q);
        let mut r = q / 2;
        let power = |e: i64| Int::from(p).pow(e as u64);
        let (m, div);
        if r == 1 && p == 2 || 2 * r + 1 == p || Some(2 * r + 1) == p.checked_mul(p) {
            if q % 2 == 1 {
                r += 1;
            }
            (m, div) = (power(2 * r), power(2 * r - q));
        } else {
            (m, div) = (power(2 * r + 1), power(2 * r + 1 - q));
        }
        let bj = |j: i64| {
            let sq = |i: i64| Int::from(i * i);
            let u2 = u * u;
            let others = || (1..=r).filter(move |i| *i != j);
            let prod = product(others().map(|i| &u2 - &sq(i)), u.clone());
            divide(
                prod,
                others()
                    .map(|i| &sq(j) - &sq(i))
                    .chain(std::iter::once(Int::from(j))),
            )
        };
        let (mut fac, mut prod) = (Int::ONE, Int::ONE);
        for j in 1..=r {
            for mul in (j - 1) * p + 1..j * p {
                // ignore jp itself
                fac = modulo(&(&fac * &Int::from(mul)), &m);
            }
            prod = modulo(&(&prod * &py_pow(&fac, &bj(j), &m)?), &m);
        }
        if p == 2 {
            let mut sm = u.floor_div(&Int::from(2)).expect("2 != 0");
            for j in 1..=r {
                sm = &sm + &(&Int::from(j / 2) * &bj(j));
            }
            if sm.is_odd() {
                prod = -prod;
            }
        }
        Ok(modulo(&prod, &m.floor_div(&div).expect("a power of p")))
    }

    fn up_plus_v_binom(&self, u: &Int, v: i64) -> NtResult<Int> {
        let q = self.q;
        let mut prod = Int::ONE;
        let div = invert(&self.factorial(v), &self.modulo)?;
        for j in 1..q {
            let mut b = div.clone();
            for w in j * self.p + 1..=j * self.p + v {
                b = modulo(&(&b * &Int::from(w)), &self.modulo);
            }
            let others = || (1..q).filter(move |i| *i != j);
            let aj = product(others().map(|i| u - &Int::from(i)), u.clone());
            let aj = divide(
                aj,
                others()
                    .map(|i| Int::from(j - i))
                    .chain(std::iter::once(Int::from(j))),
            );
            prod = modulo(&(&prod * &py_pow(&b, &aj, &self.modulo)?), &self.modulo);
        }
        Ok(prod)
    }

    /// `v! mod p**q` (`1` for 0, unreduced as in SymPy).
    fn factorial(&self, v: i64) -> Int {
        (1..=v).fold(Int::ONE, |a, k| {
            modulo(&(&a * &Int::from(k)), &self.modulo)
        })
    }

    /// `factorial_p(n)`: `n!_p mod p**q`.
    fn factorial_p(&self, n: &Int) -> NtResult<Int> {
        let (u, v) = n.div_mod(&Int::from(self.p)).expect("p > 0");
        let v = v.as_i64().expect("v < p");
        let a = &self.factorial(v) * &self.up_factorial(&u)?;
        Ok(modulo(&(&a * &self.up_plus_v_binom(&u, v)?), &self.modulo))
    }

    /// `_binomial_mod_prime_power(n, m, p, q)`.
    fn binomial(&self, n: &Int, m: &Int) -> NtResult<Int> {
        let modm = |x: &Int| modulo(x, &self.modulo);
        let p = Int::from(self.p);
        let mut prod = Int::ONE;
        let (mut nj, mut mj, mut rj) = (n.clone(), m.clone(), n - m);
        // e0 will be the p-adic valuation of binomial(n, m) at p
        let (mut e0, mut carry, mut eq_1, mut j) = (0, 0, 0, 0);
        while !nj.is_zero() {
            let numerator = self.factorial_p(&modm(&nj))?;
            let denominator = &self.factorial_p(&modm(&mj))? * &self.factorial_p(&modm(&rj))?;
            let denominator = modm(&denominator);
            let digit = |x: &Int| {
                let (d, r) = x.div_mod(&p).expect("p > 0");
                (d, r.as_i64().expect("r < p"))
            };
            nj = digit(&nj).0;
            let ((m1, mr), (r1, rr)) = (digit(&mj), digit(&rj));
            (mj, rj) = (m1, r1);
            carry = i64::from(mr + rr + carry >= self.p);
            e0 += carry;
            if j >= self.q - 1 {
                eq_1 += carry;
            }
            let t = &numerator * &invert(&denominator, &self.modulo)?;
            prod = modm(&(&prod * &t));
            j += 1;
        }
        let base = if self.p == 2 && self.q >= 3 { 1 } else { -1 };
        let mul = py_pow(&Int::from(base), &Int::from(eq_1), &self.modulo)?;
        let pe = py_pow(&p, &Int::from(e0), &self.modulo)?;
        Ok(modm(&(&(&pe * &mul) * &prod)))
    }
}

/// `binomial_mod(n, m, k)`: `binomial(n, m) % k`. `None` if `k`
/// has a prime factor over 64 bits (SymPy would never finish).
pub fn binomial_mod(nt: &mut NtCtx, n: &Int, m: &Int, k: &Int) -> NtResult<Option<Int>> {
    if *k < 1 {
        return Err(NtError::Value("k is required to be positive".into()));
    }
    if n.is_negative() || m.is_negative() || m > n {
        return Ok(Some(Int::ZERO));
    }
    // the Chinese remainder theorem over the prime powers
    let mut total = Int::ZERO;
    for (p, e) in factorint(nt, k, &FactorOpts::default()).iter() {
        let Some(small) = p.as_i64() else {
            return Ok(None);
        };
        let pp = PrimePower {
            p: small,
            q: e as i64,
            modulo: p.pow(e),
        };
        let v = pp.binomial(n, m)?;
        let rest = k.floor_div(&pp.modulo).expect("a prime power");
        let inv = invert(&rest, &pp.modulo)?;
        total = &total + &(&(&v * &rest) * &inv);
    }
    Ok(Some(modulo(&total, k)))
}
