//! `continued_fraction_reduce` where it calls `solve`
//! (`oracle/gen_diff_iterables.py`).

#[path = "../../rsympy-core/tests/common/mod.rs"]
mod common;
#[path = "../../rsympy-core/tests/common/python.rs"]
mod python;

#[test]
fn continued_fractions_match_sympy() {
    rsympy_solvers::install();
    let area = std::env::var("ITERABLES_AREA").unwrap_or_else(|_| "iterables".to_string());
    common::run_partial(&format!("{area}_continued"), 0, python::eval);
}
