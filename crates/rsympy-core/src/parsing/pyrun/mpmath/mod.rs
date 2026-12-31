//! The parts of mpmath that are plain Python (root finding, derivatives, sums,
//! differential equations, linear algebra), copied by
//! `oracle/gen_tables_mpmath.py`. `core/mpctx.rs` runs them.

mod generated;

pub(in crate::parsing) use generated::SOURCES;
