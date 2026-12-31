//! Differential tests against SymPy: replays `oracle/diff/core_args.json`
//! (the classes that `core/tests/test_args.py` makes and hardly another
//! test; see `oracle/gen_diff_args.py`).

#[test]
fn args_match_sympy() {
    crate::programs::run("args", 4);
}
