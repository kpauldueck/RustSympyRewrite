//! `sympy.utilities`: iterables on odd inputs, partitions of multisets,
//! misc and source (`oracle/gen_diff_iterables.py`).

mod common;
#[path = "common/python.rs"]
mod python;

use common::run_partial;

#[test]
fn iterables_match_sympy() {
    let area = std::env::var("ITERABLES_AREA").unwrap_or_else(|_| "iterables".to_string());
    run_partial(&area, 0, python::eval);
}
