//! `sympy.series`, and the series methods of `Expr` and its core classes.
//!
//! [`protocol`] is what the rest of the crate calls (`nseries`,
//! `as_leading_term`, ...). A function class provides its part through the
//! `Head` hooks `eval_nseries`, `eval_as_leading_term`, `eval_aseries` and
//! `taylor_term` (see `functions`).

pub mod gruntz;
pub mod hooks;
pub mod meromorphic;
pub mod protocol;
