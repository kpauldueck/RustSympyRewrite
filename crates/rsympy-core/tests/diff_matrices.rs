//! Differential tests against SymPy: replays
//! `oracle/diff/core_matrices.json` (explicit matrices and matrix
//! expressions; see `oracle/gen_diff_matrices.py`).

mod common;
#[path = "common/matrices.rs"]
mod source;

use common::{Value, run_partial};
use rsympy_core::printing::latex::{LatexSettings, latex_obj};
use rsympy_core::printing::obj_from_py;
use rsympy_core::printing::repr::{ReprSettings, srepr_obj};
use rsympy_core::printing::str::{StrSettings, sstr_obj};
use source::{eval, text};

#[test]
fn matrices_match_sympy() {
    run_partial("matrices", 152, |v| {
        let o = eval(v, &[]);
        let printed = || obj_from_py(&o);
        match v.op.as_str() {
            "eval" => text(&o),
            "print" => Value::List(vec![
                Value::Str(sstr_obj(&printed(), StrSettings::default())),
                Value::Str(srepr_obj(&printed(), ReprSettings::default())),
                Value::Str(latex_obj(&printed(), LatexSettings::default())),
            ]),
            _ => v.unknown_op(),
        }
    });
}
