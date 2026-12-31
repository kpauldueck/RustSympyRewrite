//! `sympy.discrete.recurrences`.

use rsympy_num::Int;

use super::pad;
use crate::Expr;
use crate::error::{ErrorKind, not_ported, raise};
use crate::numbers::s;
use crate::ops;

/// `linrec(coeffs, init, n)` for sympified `coeffs` and
/// `init`.
pub fn linrec(c: &[Expr], init: &[Expr], n: &Int) -> Expr {
    if c.is_empty() {
        return s::zero();
    }
    if n.is_negative() {
        raise(
            ErrorKind::ValueError,
            "Point of evaluation of recurrence must be a non-negative integer",
        );
    }
    let k = c.len();
    let mut b = init.to_vec();
    if b.len() > k {
        raise(
            ErrorKind::TypeError,
            "Count of initial values should not exceed the order of the recurrence",
        );
    }
    pad(&mut b, k);
    if let Some(i) = n.as_usize().filter(|i| *i < k) {
        return b[i].clone();
    }
    let mut terms: Vec<Expr> = linrec_coeffs(c, n)
        .iter()
        .zip(&b)
        .map(|(u, v)| ops::mul(u, v))
        .collect();
    // sum(terms[:-1], terms[-1])
    let last = terms.pop().expect("k > 0");
    terms.iter().fold(last, |a, t| ops::add(&a, t))
}

/// `linrec_coeffs(c, n)`.
pub fn linrec_coeffs(c: &[Expr], n: &Int) -> Vec<Expr> {
    let k = c.len();
    // _final_coeffs(n)
    if n.is_negative() {
        // [S.Zero]*n + [S.One] + [S.Zero]*(k - n - 1)
        let zeros = (Int::from(k) - n - 1).as_usize().filter(|z| *z < 1 << 24);
        let zeros = zeros.unwrap_or_else(|| not_ported("linrec_coeffs for this n"));
        let mut v = vec![s::one()];
        v.resize(1 + zeros, s::zero());
        return v;
    }
    if k == 0 {
        not_ported("linrec_coeffs without coefficients");
    }
    if let Some(i) = n.as_usize().filter(|i| *i < k) {
        let mut v = vec![s::zero(); k];
        v[i] = s::one();
        return v;
    }
    let offset = usize::from(n.is_odd());
    square_and_reduce(&linrec_coeffs(c, &(n >> 1)), offset, c)
}

/// `_square_and_reduce(u, offset)`.
fn square_and_reduce(u: &[Expr], offset: usize, c: &[Expr]) -> Vec<Expr> {
    let k = c.len();
    let mut w = vec![s::zero(); 2 * u.len() - 1 + offset];
    for (i, p) in u.iter().enumerate() {
        for (j, q) in u.iter().enumerate() {
            let at = offset + i + j;
            w[at] = ops::add(&w[at], &ops::mul(p, q));
        }
    }
    for j in (k..w.len()).rev() {
        for (i, c) in c.iter().enumerate() {
            let at = j - i - 1;
            w[at] = ops::add(&w[at], &ops::mul(&w[j], c));
        }
    }
    // (k = 1 and an even n: w has one item)
    w.truncate(k);
    w
}
