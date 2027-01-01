//! Exact numbers for rsympy.
//!
//! - [`Int`]: arbitrary-precision integers with an inline `i64` fast path and
//!   a `dashu` fallback, using Python's floor-division and modulo semantics.
//! - [`Rational`]: reduced fractions with a positive denominator.
//! - [`PyRandom`]: CPython's MT19937 `random.Random`, so seeded SymPy code
//!   replays the same random sequences.
//! - [`PyDict`]: a dict, which iterates in insertion order.
//! - [`limit`]: a time limit for the work of a thread.
//! - [`InOrder`]: sorting with little code.
//! - [`HashMap`] and [`HashSet`]: std's, with a fast hash.
//!
//! Modular integers live in `rsympy-poly`, floats in `rsympy-mpf`.

pub mod clock;
pub mod fixes;
pub mod floats;
mod fx;
mod int;
pub mod limbs;
pub mod limit;
mod order;
mod pydict;
mod random;
mod rational;

pub use fx::{FxHasher, HashMap, HashSet};
pub use int::{Int, ZeroDivision};
pub use order::InOrder;
pub use pydict::PyDict;
pub use random::{EmptyRange, PyRandom};
pub use rational::Rational;

/// `text.rjust(width, fill)`. Rust's own `{text:>width$}` panics for a width
/// above 65,535.
pub fn rjust(text: &str, width: usize, fill: char) -> String {
    let missing = width.saturating_sub(text.chars().count());
    let mut out = String::with_capacity(missing * fill.len_utf8() + text.len());
    out.extend(std::iter::repeat_n(fill, missing));
    out + text
}

#[cfg(test)]
mod tests {
    /// Rust's own `{:>w$}` panics above 65,535.
    #[test]
    fn rjust_of_any_width() {
        assert_eq!(super::rjust("é", 3, '0'), "00é");
        assert_eq!(super::rjust("abc", 2, ' '), "abc");
        assert_eq!(super::rjust("1", 100_000, ' ').len(), 100_000);
    }
}
