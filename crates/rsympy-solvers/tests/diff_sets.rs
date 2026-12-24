//! `oracle/diff/core_sets.json` once more, with the solvers installed that
//! `rsympy-core` asks by name (see its own `tests/diff_sets.rs`).

#[path = "../../rsympy-core/tests/diff_sets.rs"]
mod sets;

#[test]
fn sets_with_solvers_match_sympy() {
    // (the solvers call each other more deeply than a test's thread allows)
    let big = std::thread::Builder::new().stack_size(256 << 20);
    let run = big.spawn(|| {
        rsympy_solvers::install();
        sets::replay(129);
    });
    if let Err(e) = run.expect("a thread").join() {
        std::panic::resume_unwind(e);
    }
}
