//! `sympy.discrete.convolutions`: linear, cyclic, dyadic and subset
//! convolutions of coefficient lists.

use rsympy_num::Int;

use super::transforms::{
    fft, fwht, ifft, ifwht, intt, inverse_mobius_transform, mobius_transform, ntt,
};
use super::{Number, padded_len};
use crate::error::{ErrorKind, raise};
use crate::expand::expand_mul;
use crate::expr::Expr;
use crate::numbers::s;
use crate::ops;

/// The keyword arguments of [`convolution`].
#[derive(Clone, Debug, Default)]
pub struct Options {
    /// The length of a cyclic convolution; 0 for a linear one.
    pub cycle: Int,
    /// Decimal digits for a floating-point FFT.
    pub dps: Option<i64>,
    /// The modulus of a number theoretic transform.
    pub prime: Option<Int>,
    pub dyadic: bool,
    pub subset: bool,
}

/// `convolution(a, b, cycle, dps, prime, dyadic, subset)`.
pub fn convolution(a: &[Number], b: &[Number], options: &Options) -> Vec<Number> {
    let c = &options.cycle;
    if c.is_negative() {
        raise(
            ErrorKind::ValueError,
            "The length for cyclic convolution must be non-negative",
        );
    }
    let kinds = [
        options.prime.is_some(),
        options.dps.is_some(),
        options.dyadic,
        options.subset,
    ];
    if kinds.iter().filter(|k| **k).count() > 1 {
        raise(
            ErrorKind::TypeError,
            "Ambiguity in determining the type of convolution",
        );
    }

    if let Some(p) = &options.prime {
        let ls = convolution_ntt(&as_ints(a), &as_ints(b), p);
        let ls = ls.into_iter().map(Number::Int).collect();
        let modulo = |x: Number| match x {
            Number::Int(i) => Number::Int(i.py_mod(p).expect("p is a prime")),
            _ => unreachable!("a sum of ints"),
        };
        return if c.is_zero() {
            ls
        } else {
            wrap(&ls, c).into_iter().map(modulo).collect()
        };
    }
    let exprs = |v: &[Number]| v.iter().map(Number::to_expr).collect::<Vec<_>>();
    let numbers = |v: Vec<Expr>| v.into_iter().map(Number::Expr).collect::<Vec<_>>();
    let ls = if options.dyadic {
        numbers(convolution_fwht(&exprs(a), &exprs(b)))
    } else if options.subset {
        numbers(convolution_subset(&exprs(a), &exprs(b)))
    } else if let Some(((ia, ma), (ib, mb))) = clear_denominators(a).zip(clear_denominators(b)) {
        let den = &ma * &mb;
        let ls = convolution_int(&ia, &ib);
        if den.is_one() {
            ls.into_iter().map(Number::Int).collect()
        } else {
            numbers(
                ls.into_iter()
                    .map(|i| Expr::rational(i, den.clone()))
                    .collect(),
            )
        }
    } else {
        numbers(convolution_fft(&exprs(a), &exprs(b), options.dps))
    };
    if c.is_zero() { ls } else { wrap(&ls, c) }
}

/// `[sum(ls[i::c]) for i in range(c)]`.
fn wrap(ls: &[Number], c: &Int) -> Vec<Number> {
    let Some(c) = c.as_usize() else {
        raise(ErrorKind::MemoryError, "the cycle is too long")
    };
    (0..c)
        .map(|i| {
            ls.iter()
                .skip(i)
                .step_by(c)
                .fold(Number::int(0), |sum, x| sum.add(x))
        })
        .collect()
}

/// `as_int` of each item.
fn as_ints(v: &[Number]) -> Vec<Int> {
    v.iter()
        .map(|x| match x {
            Number::Int(i) => i.clone(),
            Number::Expr(e) if e.is_Integer() => e.p(),
            _ => raise(ErrorKind::ValueError, "an item is not an integer"),
        })
        .collect()
}

/// `loop(a)` in `convolution`: the items over their common denominator, if
/// they are all ints and non-integer Rationals.
fn clear_denominators(a: &[Number]) -> Option<(Vec<Int>, Int)> {
    let mut l = Int::ONE;
    for i in a {
        match i {
            Number::Int(_) => {}
            Number::Expr(e) if e.is_Rational() && !e.is_Integer() => l = l.lcm(&e.q()),
            _ => return None,
        }
    }
    let items = a
        .iter()
        .map(|i| match i {
            Number::Int(i) => i * &l,
            Number::Expr(e) => &e.p() * &l.div_exact(&e.q()),
            Number::Float(_) => unreachable!("not a rational"),
        })
        .collect();
    Some((items, l))
}

/// The items padded with zeros to length `n`.
fn padded<T: Clone>(a: &[T], n: usize, zero: T) -> Vec<T> {
    let mut a = a.to_vec();
    a.resize(n, zero);
    a
}

/// `[expand_mul(x*y) for x, y in zip(a, b)]`.
fn pointwise(a: &[Expr], b: &[Expr]) -> Vec<Expr> {
    a.iter()
        .zip(b)
        .map(|(x, y)| expand_mul(&ops::mul(x, y), true))
        .collect()
}

/// `(m, n)`: the length of the linear convolution of lists of these lengths,
/// and that of the transforms that compute it.
fn linear_lengths(a: usize, b: usize) -> (usize, usize) {
    // (of two empty lists it is -1, which selects `[][:-1]`)
    let m = (a + b).saturating_sub(1);
    (m, padded_len(m))
}

/// `convolution_fft(a, b, dps)`.
pub fn convolution_fft(a: &[Expr], b: &[Expr], dps: Option<i64>) -> Vec<Expr> {
    let (m, n) = linear_lengths(a.len(), b.len());
    // (one list is longer than the convolution when the other is empty)
    let (a, b) = (
        padded(a, n.max(a.len()), s::zero()),
        padded(b, n.max(b.len()), s::zero()),
    );
    let mut out = ifft(&pointwise(&fft(&a, dps), &fft(&b, dps)), dps);
    out.truncate(m);
    out
}

/// `convolution_ntt(a, b, prime)`.
pub fn convolution_ntt(a: &[Int], b: &[Int], prime: &Int) -> Vec<Int> {
    let (m, n) = linear_lengths(a.len(), b.len());
    let (a, b) = (
        padded(a, n.max(a.len()), Int::ZERO),
        padded(b, n.max(b.len()), Int::ZERO),
    );
    let (a, b) = (ntt(&a, prime), ntt(&b, prime));
    let product: Vec<Int> = a
        .iter()
        .zip(&b)
        .map(|(x, y)| (x * y).py_mod(prime).expect("a prime"))
        .collect();
    let mut out = intt(&product, prime);
    out.truncate(m);
    out
}

/// `a` and `b` padded to the power of 2 that holds both; `None` if one is
/// empty.
fn padded_pair(a: &[Expr], b: &[Expr]) -> Option<(Vec<Expr>, Vec<Expr>)> {
    if a.is_empty() || b.is_empty() {
        return None;
    }
    let n = padded_len(a.len().max(b.len()));
    Some((padded(a, n, s::zero()), padded(b, n, s::zero())))
}

/// `convolution_fwht(a, b)`.
pub fn convolution_fwht(a: &[Expr], b: &[Expr]) -> Vec<Expr> {
    let Some((a, b)) = padded_pair(a, b) else {
        return vec![];
    };
    ifwht(&pointwise(&fwht(&a), &fwht(&b)))
}

/// `convolution_subset(a, b)`.
pub fn convolution_subset(a: &[Expr], b: &[Expr]) -> Vec<Expr> {
    let Some((a, b)) = padded_pair(a, b) else {
        return vec![];
    };
    (0..a.len())
        .map(|mask| {
            let term = |smask: usize| expand_mul(&ops::mul(&a[smask], &b[mask ^ smask]), true);
            let mut sum = s::zero();
            let mut smask = mask;
            while smask > 0 {
                sum = ops::add(&sum, &term(smask));
                smask = (smask - 1) & mask;
            }
            ops::add(&sum, &term(0))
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
    let Some((a, b)) = padded_pair(a, b) else {
        return vec![];
    };
    let product = pointwise(&mobius_transform(&a, subset), &mobius_transform(&b, subset));
    inverse_mobius_transform(&product, subset)
}

/// `convolution_int(a, b)`: packs each list into one integer and unpacks
/// their product.
pub fn convolution_int(a: &[Int], b: &[Int]) -> Vec<Int> {
    let largest = |v: &[Int]| {
        v.iter()
            .map(Int::abs)
            .max()
            .unwrap_or_else(|| raise(ErrorKind::ValueError, "max() arg is an empty sequence"))
    };
    // a bound on the largest coefficient of the product
    let shorter = Int::from(a.len().min(b.len()) as i64);
    let bound = &(&largest(a) * &largest(b)) * &shorter;
    // the first power of 2 above twice that, for the negative coefficients
    let power = (&bound * &Int::from(2)).bit_length();

    let pack = |poly: &[Int]| {
        // the sign of the leading coefficient, so that the number is
        // positive
        let negative = poly
            .iter()
            .rev()
            .find(|c| !c.is_zero())
            .is_some_and(Int::is_negative);
        let n = poly.iter().rev().fold(Int::ZERO, |n, c| {
            let n = &n << power;
            if negative { &n - c } else { &n + c }
        });
        (negative, n)
    };
    let ((a_negative, a_packed), (b_negative, b_packed)) = (pack(a), pack(b));
    let mut result = &a_packed * &b_packed;

    let negative = a_negative != b_negative;
    let x = &Int::ONE << power;
    let half = &x >> 1;
    let mut borrow = false;
    let mut poly = Vec::new();
    while !result.is_zero() || borrow {
        let (quotient, low) = result.div_mod(&x).expect("not zero");
        result = quotient;
        let mut coeff = low;
        if borrow {
            coeff = &coeff + &Int::ONE;
        }
        borrow = coeff >= half;
        if borrow {
            coeff = &coeff - &x;
        }
        poly.push(if negative { -coeff } else { coeff });
    }
    if poly.is_empty() {
        poly.push(Int::ZERO);
    }
    poly
}
