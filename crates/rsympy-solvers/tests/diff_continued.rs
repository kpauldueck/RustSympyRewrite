//! `continued_fraction_reduce` where it calls `solve`
//! (`oracle/gen_diff_iterables.py`).

#[test]
fn continued_fractions_match_sympy() {
    rsympy_solvers::install();
    let area = std::env::var("ITERABLES_AREA").unwrap_or_else(|_| "iterables".to_string());
    crate::common::run_partial(&format!("{area}_continued"), 0, crate::python::eval);
}
