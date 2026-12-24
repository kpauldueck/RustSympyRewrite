//! `sympy.discrete`: transforms of coefficient lists, the convolutions built
//! on them, and linear recurrences.
//!
//! SymPy's lists mix Python ints with SymPy numbers and give back one or the
//! other depending on the algorithm, so items are [`Number`]s wherever that
//! shows.

pub mod convolutions;
pub mod recurrences;
pub mod transforms;

/// An item of a coefficient list: a Python int or a SymPy object.
pub use crate::exprtools::Exponent as Number;

/// The length `n` rounded up to a power of 2, the way SymPy's transforms and
/// convolutions do it (`2**n.bit_length()` unless `n` is one already).
fn padded_len(n: usize) -> usize {
    if n > 0 && n & (n - 1) != 0 {
        1 << (usize::BITS - n.leading_zeros())
    } else {
        n
    }
}
