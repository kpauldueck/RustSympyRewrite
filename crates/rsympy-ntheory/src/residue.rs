//! Primitive roots, from `sympy.ntheory.residue_ntheory`.

use rsympy_num::Int;

use crate::external::{NtError, NtResult};
use crate::factor::{FactorOpts, NtCtx, factorint, perfect_power_raw};
use crate::primetest::isprime;

fn md(a: &Int, m: &Int) -> Int {
    a.py_mod(m).expect("the modulus is not 0")
}

fn quo(a: &Int, b: &Int) -> Int {
    a.floor_div(b).expect("the divisor is not 0")
}

fn pow_mod(b: &Int, e: &Int, m: &Int) -> Int {
    b.pow_mod(e, m).expect("the modulus is not 0")
}

fn above_one(p: &Int) -> NtResult<()> {
    if *p <= 1 {
        return Err(NtError::Value(
            "p should be an integer greater than 1".into(),
        ));
    }
    Ok(())
}

/// The odd part `q` of `p` where `p = q` or `p = 2*q`; `None` for a
/// multiple of 4.
fn odd_part(p: &Int) -> Option<Int> {
    if p.is_odd() {
        Some(p.clone())
    } else if !md(p, &Int::from(4)).is_zero() {
        Some(quo(p, &Int::from(2)))
    } else {
        None
    }
}

/// `(prime, e)` with `q == prime**e`, for an odd `q`.
fn prime_power(nt: &mut NtCtx, q: Int) -> Option<(Int, u64)> {
    if isprime(&q) {
        return Some((q, 1));
    }
    perfect_power_raw(nt, &q, 3).filter(|(b, _)| isprime(b))
}

/// `next(_primitive_root_prime_iter(p))`: the smallest primitive root of
/// the odd prime `p`.
fn smallest_of_prime(nt: &mut NtCtx, p: &Int) -> Int {
    if *p == 3 {
        return Int::from(2);
    }
    let r = md(p, &Int::from(8));
    let g_min = Int::from(if r == 1 || r == 7 { 3 } else { 2 });
    if *p < 41 {
        return if *p == 23 { Int::from(5) } else { g_min };
    }
    let order = p - 1;
    let v: Vec<Int> = factorint(nt, &order, &FactorOpts::default())
        .keys()
        .map(|i| quo(&order, i))
        .collect();
    let mut g = g_min;
    while v.iter().any(|pw| pow_mod(&g, pw, p).is_one()) {
        g = &g + 1;
    }
    g
}

/// `next(_primitive_root_prime_power_iter(p, e))`.
fn first_of_prime_power(nt: &mut NtCtx, p: &Int, e: u64) -> Int {
    let g = smallest_of_prime(nt, p);
    if e == 1 {
        return g;
    }
    // t = (g - pow(g, 2 - p, p2)) % p2, then the first of g, g + p, ...
    // that is not g + t
    let p2 = p * p;
    let inverse = crate::external::invert(&pow_mod(&g, &(p - 2), &p2), &p2)
        .expect("g is not a multiple of p");
    if md(&(&g - &inverse), &p2).is_zero() {
        &g + p
    } else {
        g
    }
}

/// The first primitive root of `p` in `range(start, p, step)`.
fn search(nt: &mut NtCtx, start: Int, step: i64, q: &Int, p: &Int) -> NtResult<Option<Int>> {
    let mut i = start;
    while i < *p {
        if !md(&i, q).is_zero() && is_primitive_root(nt, &i, p)? {
            return Ok(Some(i));
        }
        i = &i + step;
    }
    Ok(None)
}

/// `primitive_root(p, smallest)`.
pub fn primitive_root(nt: &mut NtCtx, p: &Int, smallest: bool) -> NtResult<Option<Int>> {
    above_one(p)?;
    if *p <= 4 {
        return Ok(Some(p - 1));
    }
    let p_even = p.is_even();
    let Some((q, e)) = odd_part(p).and_then(|q| prime_power(nt, q)) else {
        return Ok(None);
    };
    if !smallest {
        let g = first_of_prime_power(nt, &q, e);
        // _primitive_root_prime_power2_iter
        return Ok(Some(if p_even && g.is_even() {
            &g + &q.pow(e)
        } else {
            g
        }));
    }
    if p_even {
        return search(nt, Int::from(3), 2, &q, p);
    }
    let g = smallest_of_prime(nt, &q);
    if e == 1 || !pow_mod(&g, &(&q - 1), &(&q * &q)).is_one() {
        return Ok(Some(g));
    }
    search(nt, &g + 1, 1, &q, p)
}

/// `is_primitive_root(a, p)`.
pub fn is_primitive_root(nt: &mut NtCtx, a: &Int, p: &Int) -> NtResult<bool> {
    above_one(p)?;
    let a = md(a, p);
    if !a.gcd(p).is_one() {
        return Err(NtError::Value(
            "The two numbers should be relatively prime".into(),
        ));
    }
    if *p <= 4 {
        return Ok(a == p - 1);
    }
    let Some((q, e)) = odd_part(p).and_then(|q| prime_power(nt, q)) else {
        return Ok(false);
    };
    let order = &q - 1;
    let mut factors: Vec<Int> = factorint(nt, &order, &FactorOpts::default())
        .keys()
        .cloned()
        .collect();
    let group_order = &q.pow(e - 1) * &order;
    if e > 1 {
        factors.push(q);
    }
    Ok(factors
        .iter()
        .all(|prime| !pow_mod(&a, &quo(&group_order, prime), p).is_one()))
}
