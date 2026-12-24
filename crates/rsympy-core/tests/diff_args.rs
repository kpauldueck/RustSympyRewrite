//! Differential tests against SymPy: replays `oracle/diff/core_args.json`
//! (the classes that `core/tests/test_args.py` makes and hardly another
//! test; see `oracle/gen_diff_args.py`).

mod common;

#[path = "common/programs.rs"]
mod programs;

#[test]
fn args_match_sympy() {
    programs::run("args", 4);
}
