//! `sympy.discrete.convolutions`. (`convolution` itself, which picks one of
//! these by its keywords and by the Python types of the items, is in
//! `parsing::routes_discrete`.)

use rsympy_num::Int;

use super::transforms::{
    fft, fwht, ifft, ifwht, inverse_mobius_transform, mobius_transform, number_theoretic_transform,
};
use super::{pad, power_of_two};
use crate::Expr;
use crate::error::{ErrorKind, raise};
use crate::expand::expand_mul;
use crate::ops;

/// `[expand_mul(x*y) for x, y in zip(a, b)]`.
fn products(a: &[Expr], b: &[Expr]) -> Vec<Expr> {
    a.iter()
        .zip(b)
        .map(|(x, y)| expand_mul(&ops::mul(x, y), true))
        .collect()
}

/// Both sequences, padded with zeros to the same power of 2.
fn padded(a: &[Expr], b: &[Expr]) -> (Vec<Expr>, Vec<Expr>) {
    let n = power_of_two(a.len().max(b.len()));
    let (mut a, mut b) = (a.to_vec(), b.to_vec());
    pad(&mut a, n);
    pad(&mut b, n);
    (a, b)
}

/// `convolution_fft(a, b, dps)`.
pub fn convolution_fft(a: &[Expr], b: &[Expr], dps: Option<i64>) -> Vec<Expr> {
    // (-1 for two empty sequences, which give an empty one all the same)
    let m = (a.len() + b.len()).saturating_sub(1);
    let n = power_of_two(m);
    let (mut a, mut b) = (a.to_vec(), b.to_vec());
    pad(&mut a, n);
    pad(&mut b, n);
    let (a, b) = (fft(&a, dps), fft(&b, dps));
    let mut a = ifft(&products(&a, &b), dps);
    a.truncate(m);
    a
}

/// `convolution_ntt(a, b, prime)`; the closures give the items as `as_int`
/// converts them, which SymPy does after it tested the modulus.
pub fn convolution_ntt(
    (a, a_len): (impl FnOnce() -> Vec<Int>, usize),
    (b, b_len): (impl FnOnce() -> Vec<Int>, usize),
    p: &Int,
) -> Vec<Int> {
    let m = (a_len + b_len).saturating_sub(1);
    let n = power_of_two(m);
    let transform = |mut a: Vec<Int>| {
        if a.len() < n {
            a.resize(n, Int::ZERO);
        }
        a
    };
    let a = number_theoretic_transform(|| transform(a()), p, false);
    let b = number_theoretic_transform(|| transform(b()), p, false);
    let c = a
        .iter()
        .zip(&b)
        .map(|(x, y)| (x * y).py_mod(p).expect("a prime is not 0"))
        .collect();
    let mut a = number_theoretic_transform(|| c, p, true);
    a.truncate(m);
    a
}

/// `convolution_fwht(a, b)`.
pub fn convolution_fwht(a: &[Expr], b: &[Expr]) -> Vec<Expr> {
    if a.is_empty() || b.is_empty() {
        return vec![];
    }
    let (a, b) = padded(a, b);
    ifwht(&products(&fwht(&a), &fwht(&b)))
}

/// `convolution_subset(a, b)`.
pub fn convolution_subset(a: &[Expr], b: &[Expr]) -> Vec<Expr> {
    if a.is_empty() || b.is_empty() {
        return vec![];
    }
    let (a, b) = padded(a, b);
    (0..a.len())
        .map(|mask| {
            let mut c = crate::numbers::s::zero();
            let mut smask = mask;
            loop {
                let term = expand_mul(&ops::mul(&a[smask], &b[mask ^ smask]), true);
                c = ops::add(&c, &term);
                if smask == 0 {
                    return c;
                }
                smask = (smask - 1) & mask;
            }
        })
        .collect()
}

/// `covering_product(a, b)`.
pub fn covering_product(a: &[Expr], b: &[Expr]) -> Vec<Expr> {
    lattice_product(a, b, true)
}

/// `intersecting_product(a, b)`.
pub fn intersecting_product(a: &[Expr], b: &[Expr]) -> Vec<Expr> {
    lattice_product(a, b, false)
}

fn lattice_product(a: &[Expr], b: &[Expr], subset: bool) -> Vec<Expr> {
    if a.is_empty() || b.is_empty() {
        return vec![];
    }
    let (a, b) = padded(a, b);
    let (a, b) = (mobius_transform(&a, subset), mobius_transform(&b, subset));
    inverse_mobius_transform(&products(&a, &b), subset)
}

/// `convolution_int(a, b)`.
pub fn convolution_int(a: &[Int], b: &[Int]) -> Vec<Int> {
    let largest = |v: &[Int]| match v.iter().map(Int::abs).max() {
        Some(m) => m,
        None => raise(ErrorKind::ValueError, "max() iterable argument is empty"),
    };
    let bound = &(&largest(a) * &largest(b)) * &Int::from(a.len().min(b.len()));
    // the first power of 2 above 2*B
    let power = (&bound * 2).bit_length();
    let x = &Int::ONE << power;

    let to_integer = |poly: &[Int]| {
        let (mut n, mut negative) = (Int::ZERO, None);
        for c in poly.iter().rev() {
            if !c.is_zero() && negative.is_none() {
                negative = Some(c.is_negative());
            }
            n = &n << power;
            n = match negative {
                Some(true) => &n - c,
                _ => &n + c,
            };
        }
        (negative == Some(true), n)
    };
    let ((a_neg, a_packed), (b_neg, b_packed)) = (to_integer(a), to_integer(b));
    let mut result = &a_packed * &b_packed;

    let negate = a_neg != b_neg;
    let (half, mut borrow, mut poly) = (&x >> 1, false, vec![]);
    while !result.is_zero() || borrow {
        let (rest, low) = result.div_mod(&x).expect("x is not 0");
        let coeff = &low + i64::from(borrow);
        result = rest;
        borrow = coeff >= half;
        let c = if borrow { &coeff - &x } else { coeff };
        poly.push(if negate { -c } else { c });
    }
    if poly.is_empty() {
        poly.push(Int::ZERO);
    }
    poly
}
