//! Differential tests against SymPy: replays
//! `oracle/diff/core_stats_c.json` (stochastic processes, joint and matrix
//! distributions, random matrices and symbolic expectations of
//! `sympy.stats`; see `oracle/gen_diff_stats_c.py`).

#[test]
fn stats_c_matches_sympy() {
    crate::programs::run("stats_c", 129);
}
