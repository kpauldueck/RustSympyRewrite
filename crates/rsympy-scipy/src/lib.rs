//! The parts of SciPy 1.18 that SymPy calls, in Rust.
//!
//! `special` follows the algorithms that scipy has them from (Cephes and
//! specfun), step by step, so that the last digits agree as well. Where scipy
//! uses AMOS or Boost, the values come from arbitrary precision instead, and
//! are the nearest double: see [`special::exact`].

pub mod integrate;
pub mod optimize;
pub mod special;
