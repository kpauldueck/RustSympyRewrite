//! `sympy.discrete`: transforms, convolutions and linear recurrences of
//! finite sequences.

pub mod convolutions;
pub mod recurrences;
pub mod transforms;

use crate::Expr;
use crate::error::{ErrorKind, raise};
use crate::numbers::s;
use rsympy_num::Int;

/// `as_int(prime)` that has to be a prime for the transform.
fn check_prime(p: &Int) {
    if !rsympy_ntheory::isprime(p) {
        raise(
            ErrorKind::ValueError,
            "Expected prime modulus for Number Theoretic Transform",
        );
    }
}

/// `a += [S.Zero]*(n - len(a))`.
fn pad(a: &mut Vec<Expr>, n: usize) {
    if a.len() < n {
        a.resize(n, s::zero());
    }
}

/// `if n&(n - 1): n = 2**n.bit_length()`.
fn power_of_two(n: usize) -> usize {
    if n == 0 { 0 } else { n.next_power_of_two() }
}
