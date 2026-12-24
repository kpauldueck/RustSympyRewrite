//! Differential tests against SymPy: replays `oracle/diff/core_student.json`,
//! lines of code such as `limit(sin(3*x)/x, x, 0)` made from the patterns of
//! high-school and early-college exercises (`oracle/gen_diff_student.py`).

mod common;

use common::{Value, run_partial};
use rsympy_core::sympify::sympify_str;

#[test]
fn student_matches_sympy() {
    run_partial("student", 0, |v| {
        Value::Expr(sympify_str(v.str(0), true))
    });
}
