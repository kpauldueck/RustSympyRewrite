//! `sympy.discrete.transforms`. Each function takes the sequence with its
//! items sympified (or, for the number theoretic transform, converted by
//! `as_int`).

use rsympy_num::Int;

use super::{check_prime, pad, power_of_two};
use crate::Expr;
use crate::ctx;
use crate::error::{ErrorKind, not_ported, raise};
use crate::evalf::evalf;
use crate::expand::expand_mul;
use crate::functions::{cos, sin};
use crate::generated::Tag;
use crate::numbers::s;
use crate::ops;

/// Swaps the items of `a` (`2**b` of them) into bit-reversed order.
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
pub fn fourier_transform(seq: &[Expr], dps: Option<i64>, inverse: bool) -> Vec<Expr> {
    let mut a = seq.to_vec();
    if a.iter().any(|x| x.has_a(Tag::Symbol)) {
        raise(ErrorKind::ValueError, "Expected non-symbolic coefficients");
    }
    if a.len() < 2 {
        return a;
    }
    let n = power_of_two(a.len());
    pad(&mut a, n);
    bit_reverse(&mut a);

    let n_expr = Expr::integer(n);
    let two_pi = Expr::integer(if inverse { -2 } else { 2 }) * s::pi();
    let mut ang = ops::div(&two_pi, &n_expr);
    if let Some(dps) = dps {
        ang = evalf(&ang, dps + 2);
    }
    let w: Vec<Expr> = (0..n / 2)
        .map(|i| {
            let t = ops::mul(&ang, &Expr::integer(i));
            cos(&t) + ops::mul(&s::imaginary_unit(), &sin(&t))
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
            *x = ops::div(x, &n_expr);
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

/// `_number_theoretic_transform(seq, prime, inverse)`. `seq` gives the
/// items after the modulus was tested, because SymPy converts them there.
pub fn number_theoretic_transform(
    seq: impl FnOnce() -> Vec<Int>,
    p: &Int,
    inverse: bool,
) -> Vec<Int> {
    check_prime(p);
    let md = |x: &Int| x.py_mod(p).expect("a prime is not 0");
    let mut a: Vec<Int> = seq().iter().map(md).collect();
    if a.is_empty() {
        return a;
    }
    let n = power_of_two(a.len());
    let order = p - 1;
    let (exponent, rest) = order.div_mod(&Int::from(n)).expect("n is not 0");
    if !rest.is_zero() {
        raise(
            ErrorKind::ValueError,
            "Expected prime modulus of the form (m*2**k + 1)",
        );
    }
    a.resize(n, Int::ZERO);
    if n > 1 {
        bit_reverse(&mut a);
    }

    let pow = |b: &Int, e: &Int| b.pow_mod(e, p).expect("a prime is not 0");
    let pr = match ctx::with_nt(|nt| rsympy_ntheory::residue::primitive_root(nt, p, true)) {
        Ok(Some(g)) => g,
        _ => not_ported("ntt: a prime without a primitive root"),
    };
    let mut rt = pow(&pr, &exponent);
    if inverse {
        rt = pow(&rt, &(p - 2));
    }
    let mut w = vec![Int::ONE; n / 2];
    for i in 1..n / 2 {
        w[i] = md(&(&w[i - 1] * &rt));
    }

    let mut h = 2;
    while h <= n {
        let (hf, ut) = (h / 2, n / h);
        for i in (0..n).step_by(h) {
            for j in 0..hf {
                let u = a[i + j].clone();
                let v = &a[i + j + hf] * &w[ut * j];
                a[i + j] = md(&(&u + &v));
                a[i + j + hf] = md(&(&u - &v));
            }
        }
        h *= 2;
    }

    if inverse {
        let rv = pow(&Int::from(n), &(p - 2));
        for x in &mut a {
            *x = md(&(&*x * &rv));
        }
    }
    a
}

/// `_walsh_hadamard_transform(seq, inverse)`.
pub fn walsh_hadamard_transform(seq: &[Expr], inverse: bool) -> Vec<Expr> {
    let mut a = seq.to_vec();
    if a.len() < 2 {
        return a;
    }
    let n = power_of_two(a.len());
    pad(&mut a, n);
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
        let n = Expr::integer(n);
        for x in &mut a {
            *x = ops::div(x, &n);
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

/// `_mobius_transform(seq, sgn, subset)`, with `sgn` -1 for `inverse`.
fn mobius(seq: &[Expr], inverse: bool, subset: bool) -> Vec<Expr> {
    let mut a = seq.to_vec();
    if a.len() < 2 {
        return a;
    }
    let sgn = Expr::integer(if inverse { -1 } else { 1 });
    let n = power_of_two(a.len());
    pad(&mut a, n);
    let mut i = 1;
    while i < n {
        for j in 0..n {
            if (j & i != 0) == subset {
                // a[j] += sgn*a[j ^ i]
                a[j] = ops::add(&a[j], &ops::reflected::mul(&sgn, &a[j ^ i]));
            }
        }
        i *= 2;
    }
    a
}

/// `mobius_transform(seq, subset)`.
pub fn mobius_transform(seq: &[Expr], subset: bool) -> Vec<Expr> {
    mobius(seq, false, subset)
}

/// `inverse_mobius_transform(seq, subset)`.
pub fn inverse_mobius_transform(seq: &[Expr], subset: bool) -> Vec<Expr> {
    mobius(seq, true, subset)
}
