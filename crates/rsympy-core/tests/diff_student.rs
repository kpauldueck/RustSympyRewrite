//! Differential tests against SymPy: replays `oracle/diff/core_student.json`,
//! lines of code such as `limit(sin(3*x)/x, x, 0)` made from the patterns of
//! high-school and early-college exercises (`oracle/gen_diff_student.py`).

mod common;

use common::{Value, run_partial};
use rsympy_core::parsing::Obj;
use rsympy_core::sympify::{SympifyOptions, sympify_str_with};

#[test]
fn student_matches_sympy() {
    run_partial("student", 47, |v| {
        match sympify_str_with(v.str(0), SympifyOptions::default()) {
            Obj::Expr(e) => Value::Expr(e),
            Obj::None => Value::None,
            other => panic!("{} gave {other:?}", v.str(0)),
        }
    });
}
