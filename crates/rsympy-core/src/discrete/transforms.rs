//! `sympy.discrete.transforms`: the discrete Fourier, number theoretic,
//! Walsh-Hadamard and Möbius transforms.

use rsympy_ntheory::{FactorOpts, factorint, isprime};
use rsympy_num::Int;

use super::padded_len;
use crate::basic::{Pattern, has};
use crate::ctx;
use crate::error::{ErrorKind, raise};
use crate::evalf::evalf;
use crate::expand::expand_mul;
use crate::expr::Expr;
use crate::functions::call;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::ops;

/// Pads `a` with `zero` to a power of 2.
fn pad<T: Clone>(a: &mut Vec<T>, zero: T) {
    a.resize(padded_len(a.len()), zero);
}

/// Puts each item where the reversed bits of its index say, for the
/// butterflies of the Fourier transforms. `a.len()` is a power of 2.
fn bit_reverse<T>(a: &mut [T]) {
    let b = a.len().trailing_zeros();
    for i in 1..a.len() {
        let j = i.reverse_bits() >> (usize::BITS - b);
        if i < j {
            a.swap(i, j);
        }
    }
}

/// `_fourier_transform(seq, dps, inverse)`.
fn fourier_transform(seq: &[Expr], dps: Option<i64>, inverse: bool) -> Vec<Expr> {
    let mut a = seq.to_vec();
    if a.iter().any(|x| has(x, &[Pattern::Tag(Tag::Symbol)])) {
        raise(ErrorKind::ValueError, "Expected non-symbolic coefficients");
    }
    if a.len() < 2 {
        return a;
    }
    pad(&mut a, s::zero());
    let n = a.len();
    bit_reverse(&mut a);

    let size = Expr::integer(n as i64);
    let two_pi = ops::mul(&Expr::integer(if inverse { -2 } else { 2 }), &s::pi());
    let mut ang = ops::div(&two_pi, &size);
    if let Some(dps) = dps {
        ang = evalf(&ang, dps + 2);
    }
    let w: Vec<Expr> = (0..n / 2)
        .map(|i| {
            let x = ops::mul(&ang, &Expr::integer(i as i64));
            let (cos, sin) = (call(C::Cos, vec![x.clone()]), call(C::Sin, vec![x]));
            ops::add(&cos, &ops::mul(&s::imaginary_unit(), &sin))
        })
        .collect();

    let mut h = 2;
    while h <= n {
        let (hf, ut) = (h / 2, n / h);
        for i in (0..n).step_by(h) {
            for j in 0..hf {
                let u = a[i + j].clone();
                let v = expand_mul(&ops::mul(&a[i + j + hf], &w[ut * j]), true);
                a[i + j] = ops::add(&u, &v);
                a[i + j + hf] = ops::sub(&u, &v);
            }
        }
        h *= 2;
    }

    if inverse {
        for x in &mut a {
            *x = ops::div(x, &size);
            if let Some(dps) = dps {
                *x = evalf(x, dps);
            }
        }
    }
    a
}

/// `fft(seq, dps)`.
pub fn fft(seq: &[Expr], dps: Option<i64>) -> Vec<Expr> {
    fourier_transform(seq, dps, false)
}

/// `ifft(seq, dps)`.
pub fn ifft(seq: &[Expr], dps: Option<i64>) -> Vec<Expr> {
    fourier_transform(seq, dps, true)
}

/// `primitive_root(p)` for a prime `p`: `next(_primitive_root_prime_iter(p))`.
fn primitive_root_of_prime(p: &Int) -> Int {
    if *p <= Int::from(4) {
        return p - &Int::ONE;
    }
    let small = |i: i64| Int::from(i);
    let rem8 = p.py_mod(&small(8)).expect("not zero");
    let g_min = if rem8 == small(1) || rem8 == small(7) {
        small(3)
    } else {
        small(2)
    };
    if *p < small(41) {
        return if *p == small(23) { small(5) } else { g_min };
    }
    let order = p - &Int::ONE;
    let factors = ctx::with_nt(|nt| factorint(nt, &order, &FactorOpts::default()));
    let v: Vec<Int> = factors.iter().map(|(q, _)| order.div_exact(q)).collect();
    let mut g = g_min;
    while v
        .iter()
        .any(|pw| g.pow_mod(pw, p).expect("not zero").is_one())
    {
        g = &g + &Int::ONE;
    }
    g
}

/// `_number_theoretic_transform(seq, prime, inverse)`.
fn number_theoretic_transform(seq: &[Int], p: &Int, inverse: bool) -> Vec<Int> {
    if !isprime(p) {
        raise(
            ErrorKind::ValueError,
            "Expected prime modulus for Number Theoretic Transform",
        );
    }
    let modulo = |x: &Int| x.py_mod(p).expect("p is a prime");
    let power = |b: &Int, e: &Int| b.pow_mod(e, p).expect("p is a prime");
    let mut a: Vec<Int> = seq.iter().map(modulo).collect();
    if a.is_empty() {
        return a;
    }
    pad(&mut a, Int::ZERO);
    let n = a.len();
    let size = Int::from(n as i64);
    let (order, rest) = (p - &Int::ONE).div_mod(&size).expect("not zero");
    if !rest.is_zero() {
        raise(
            ErrorKind::ValueError,
            "Expected prime modulus of the form (m*2**k + 1)",
        );
    }
    bit_reverse(&mut a);

    let exponent = p - &Int::from(2);
    let mut rt = power(&primitive_root_of_prime(p), &order);
    if inverse {
        rt = power(&rt, &exponent);
    }
    let mut w = vec![Int::ONE; n / 2];
    for i in 1..n / 2 {
        w[i] = modulo(&(&w[i - 1] * &rt));
    }

    let mut h = 2;
    while h <= n {
        let (hf, ut) = (h / 2, n / h);
        for i in (0..n).step_by(h) {
            for j in 0..hf {
                let u = a[i + j].clone();
                let v = &a[i + j + hf] * &w[ut * j];
                a[i + j] = modulo(&(&u + &v));
                a[i + j + hf] = modulo(&(&u - &v));
            }
        }
        h *= 2;
    }

    if inverse {
        let rv = power(&size, &exponent);
        for x in &mut a {
            *x = modulo(&(&*x * &rv));
        }
    }
    a
}

/// `ntt(seq, prime)`.
pub fn ntt(seq: &[Int], prime: &Int) -> Vec<Int> {
    number_theoretic_transform(seq, prime, false)
}

/// `intt(seq, prime)`.
pub fn intt(seq: &[Int], prime: &Int) -> Vec<Int> {
    number_theoretic_transform(seq, prime, true)
}

/// `_walsh_hadamard_transform(seq, inverse)`.
fn walsh_hadamard_transform(seq: &[Expr], inverse: bool) -> Vec<Expr> {
    let mut a = seq.to_vec();
    if a.len() < 2 {
        return a;
    }
    pad(&mut a, s::zero());
    let n = a.len();
    let mut h = 2;
    while h <= n {
        let hf = h / 2;
        for i in (0..n).step_by(h) {
            for j in 0..hf {
                let (u, v) = (a[i + j].clone(), a[i + j + hf].clone());
                a[i + j] = ops::add(&u, &v);
                a[i + j + hf] = ops::sub(&u, &v);
            }
        }
        h *= 2;
    }
    if inverse {
        let size = Expr::integer(n as i64);
        for x in &mut a {
            *x = ops::div(x, &size);
        }
    }
    a
}

/// `fwht(seq)`.
pub fn fwht(seq: &[Expr]) -> Vec<Expr> {
    walsh_hadamard_transform(seq, false)
}

/// `ifwht(seq)`.
pub fn ifwht(seq: &[Expr]) -> Vec<Expr> {
    walsh_hadamard_transform(seq, true)
}

/// `_mobius_transform(seq, sgn, subset)`.
fn transform_over_subsets(seq: &[Expr], sgn: i64, subset: bool) -> Vec<Expr> {
    let mut a = seq.to_vec();
    if a.len() < 2 {
        return a;
    }
    pad(&mut a, s::zero());
    let n = a.len();
    let sgn = Expr::integer(sgn);
    let mut i = 1;
    while i < n {
        for j in 0..n {
            if (j & i != 0) == subset {
                let term = ops::reflected::mul(&sgn, &a[j ^ i]);
                a[j] = ops::add(&a[j], &term);
            }
        }
        i *= 2;
    }
    a
}

/// `mobius_transform(seq, subset)`.
pub fn mobius_transform(seq: &[Expr], subset: bool) -> Vec<Expr> {
    transform_over_subsets(seq, 1, subset)
}

/// `inverse_mobius_transform(seq, subset)`.
pub fn inverse_mobius_transform(seq: &[Expr], subset: bool) -> Vec<Expr> {
    transform_over_subsets(seq, -1, subset)
}
