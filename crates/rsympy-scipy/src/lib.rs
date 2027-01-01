//! The parts of SciPy 1.18 that SymPy calls, and the compiled parts of its
//! common solvers, in Rust.
//!
//! `special` follows the algorithms that scipy has them from (Cephes and
//! specfun), step by step, so that the last digits agree as well. Where scipy
//! uses AMOS or Boost, the values come from arbitrary precision instead, and
//! are the nearest double: see [`special::exact`].
//!
//! The solvers ([`lsoda`], [`minpack`], [`lbfgsb`], [`slsqp`], [`optimize`])
//! take the same steps as SciPy's. Only sums can differ in the last digit, as
//! SciPy leaves them to BLAS, whose order depends on the processor.

pub mod integrate;
pub mod lbfgsb;
pub mod linalg;
pub mod lsoda;
pub mod minpack;
pub mod optimize;
pub mod slsqp;
pub mod special;
