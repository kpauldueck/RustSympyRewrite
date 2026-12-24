//! Differential tests against SymPy: replays
//! `oracle/diff/core_latex_special.json`, the LaTeX of the special functions
//! (`oracle/gen_diff_latex_special.py`).

mod common;

use common::{Value, run_partial};
use rsympy_core::printing::latex::latex;
use rsympy_core::sympify::sympify_str;

#[test]
fn latex_special_matches_sympy() {
    run_partial("latex_special", 0, |v| {
        let e = match v.op.as_str() {
            "latex" => v.expr(0),
            "latex_str" => sympify_str(v.str(0), true),
            _ => return v.unknown_op(),
        };
        Value::Str(latex(&e))
    });
}
