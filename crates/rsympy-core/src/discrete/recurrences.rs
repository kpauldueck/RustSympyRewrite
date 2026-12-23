//! `sympy.discrete.recurrences`: terms of linear recurrences.

use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::numbers::s;
use crate::ops;

/// `linrec(coeffs, init, n)`: `y(n)` where
/// `y(n) = coeffs[0]*y(n - 1) + coeffs[1]*y(n - 2) + ...` starts from
/// `init`.
pub fn linrec(coeffs: &[Expr], init: &[Expr], n: u64) -> Expr {
    if coeffs.is_empty() {
        return s::zero();
    }
    let k = coeffs.len();
    if init.len() > k {
        raise(
            ErrorKind::TypeError,
            "Count of initial values should not exceed the order of the recurrence",
        );
    }
    // remaining initial values default to zero
    let mut b = init.to_vec();
    b.resize(k, s::zero());
    if n < k as u64 {
        return b.swap_remove(n as usize);
    }
    let mut terms: Vec<Expr> = linrec_coeffs(coeffs, n)
        .iter()
        .zip(&b)
        .map(|(u, v)| ops::mul(u, v))
        .collect();
    let last = terms.pop().expect("k > 0 terms");
    terms.iter().fold(last, |sum, t| ops::add(&sum, t))
}

/// `linrec_coeffs(c, n)`: the coefficients of `y(0)`, ..., `y(k - 1)` in
/// `y(n)`.
pub fn linrec_coeffs(c: &[Expr], n: u64) -> Vec<Expr> {
    let k = c.len();
    if n < k as u64 {
        let mut out = vec![s::zero(); k];
        out[n as usize] = s::one();
        return out;
    }
    square_and_reduce(c, &linrec_coeffs(c, n / 2), (n % 2) as usize)
}

/// `_square_and_reduce(u, offset)`: squares the polynomial `u` (times `x`
/// when `offset` is 1) modulo the characteristic polynomial of `c`.
fn square_and_reduce(c: &[Expr], u: &[Expr], offset: usize) -> Vec<Expr> {
    let k = c.len();
    let mut w = vec![s::zero(); 2 * u.len() - 1 + offset];
    for (i, p) in u.iter().enumerate() {
        for (j, q) in u.iter().enumerate() {
            let at = offset + i + j;
            w[at] = ops::add(&w[at], &ops::mul(p, q));
        }
    }
    for j in (k..w.len()).rev() {
        for (i, ci) in c.iter().enumerate() {
            let at = j - i - 1;
            w[at] = ops::add(&w[at], &ops::mul(&w[j], ci));
        }
    }
    w.truncate(k);
    w
}
