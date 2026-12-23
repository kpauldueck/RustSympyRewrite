//! Exact numbers for rsympy.
//!
//! - [`Int`]: arbitrary-precision integers with an inline `i64` fast path and
//!   a `dashu` fallback, using Python's floor-division and modulo semantics.
//! - [`Rational`]: reduced fractions with a positive denominator.
//! - [`PyRandom`]: CPython's MT19937 `random.Random`, so seeded SymPy code
//!   replays the same random sequences.
//! - [`PyDict`]: a dict, which iterates in insertion order.
//!
//! Modular integers live in `rsympy-poly`, floats in `rsympy-mpf`.

mod int;
mod multinomial;
mod pydict;
mod random;
mod rational;

pub use int::{Int, ZeroDivision};
pub use multinomial::{binomial_coefficients, multinomial_coefficients};
pub use pydict::PyDict;
pub use random::{EmptyRange, PyRandom};
pub use rational::Rational;
