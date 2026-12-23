//! Linear feedback shift registers. SymPy works on elements of `FF(p)`;
//! here they are the ints that `int()` makes of those.

use rsympy_num::Int;

use crate::Expr;
use crate::error::{ErrorKind, not_ported, raise};
use crate::numbers::s;
use crate::ops;

fn md(a: &Int, p: &Int) -> Int {
    a.py_mod(p).expect("the modulus is not 0")
}

/// `lfsr_sequence(key, fill, n)` over `FF(p)`.
pub fn lfsr_sequence(key: &[Int], fill: &[Int], n: usize, p: &Int) -> Vec<Int> {
    if n > 0 && (fill.is_empty() || key.len() < fill.len()) {
        raise(ErrorKind::IndexError, "list index out of range");
    }
    // (every state is a window on one long sequence)
    let k = fill.len();
    let mut seq = fill.to_vec();
    for i in 0..n {
        let x = key.iter().zip(&seq[i..i + k]).map(|(a, b)| a * b).sum();
        seq.push(md(&x, p));
    }
    seq.truncate(n);
    seq
}

/// `lfsr_autocorrelation(L, P, k)`.
pub fn lfsr_autocorrelation(l: &[Int], p: &Int, k: &Int) -> Expr {
    let (Some(p), Some(k)) = (p.as_usize().filter(|p| *p > 0), k.as_usize()) else {
        not_ported("lfsr_autocorrelation with these numbers");
    };
    let l0 = &l[..p.min(l.len())];
    let l1: Vec<&Int> = l0.iter().chain(&l0[..k.min(l0.len())]).collect();
    if p + k > l1.len() {
        raise(ErrorKind::IndexError, "list index out of range");
    }
    let tot: i64 = (0..p)
        .map(|i| {
            let e = l1[i] + l1[i + k];
            if e.is_negative() {
                not_ported("lfsr_autocorrelation of negative numbers");
            }
            if e.is_even() { 1 } else { -1 }
        })
        .sum();
    Expr::rational(tot, Int::from(p))
}

/// `lfsr_connection_polynomial(s)` over `FF(p)`, by its coefficients.
pub fn lfsr_connection_polynomial(seq: &[Int], p: &Int) -> Expr {
    let mut c = vec![Int::ONE];
    let mut b_poly = vec![Int::ONE];
    let (mut m, mut b, mut l) = (1, Int::ONE, 0);
    for n in 0..seq.len() {
        let d = if l > 0 {
            // (C.degree() raises GeneratorsNeeded for a constant)
            let dc = degree(&c);
            let r = (l + 1).min(dc + 1);
            if r > n + 1 {
                not_ported("lfsr_connection_polynomial that wraps around");
            }
            let sum: Int = (1..r).map(|i| &c[i] * &seq[n - i]).sum();
            md(&(&seq[n] + &sum), p)
        } else {
            seq[n].clone()
        };
        if d.is_zero() {
            m += 1;
            continue;
        }
        if d.is_negative() {
            not_ported("lfsr_connection_polynomial with this element (it never ends)");
        }
        // C - d*((b**(p - 2)) % p)*x**m*B
        let factor = &d * &b.pow_mod(&(p - 2), p).expect("p is not 0");
        let t = c.clone();
        if c.len() < b_poly.len() + m {
            c.resize(b_poly.len() + m, Int::ZERO);
        }
        for (i, x) in b_poly.iter().enumerate() {
            c[i + m] = &c[i + m] - &(&factor * x);
        }
        if 2 * l > n {
            m += 1;
        } else {
            l = n + 1 - l;
            m = 1;
            b = d;
            b_poly = t;
        }
    }
    let dc = degree(&c);
    let x = crate::symbol::symbol("x");
    c[..=dc].iter().enumerate().fold(s::zero(), |sum, (i, a)| {
        let term = ops::mul(&Expr::integer(md(a, p)), &ops::pow(&x, &Expr::integer(i)));
        ops::add(&sum, &term)
    })
}

/// `Poly(C).degree()`.
fn degree(c: &[Int]) -> usize {
    match c.iter().rposition(|a| !a.is_zero()) {
        Some(d) if d > 0 => d,
        _ => not_ported("lfsr_connection_polynomial of a constant (GeneratorsNeeded)"),
    }
}
