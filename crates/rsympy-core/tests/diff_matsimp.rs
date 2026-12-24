//! Differential tests against SymPy: replays `oracle/diff/core_matsimp.json`
//! (`cse`, `_cse_diff`, `nc_simplify`, `simplify`, ... of matrices; see
//! `oracle/gen_diff_matsimp.py`).

mod common;
#[path = "common/matrices.rs"]
mod source;

use common::run_partial;
use rsympy_core::parsing::{Obj, dispatch};
use source::{eval, text};

/// `FUNCTIONS` in the generator.
const FUNCTIONS: [&str; 7] = [
    "sympy.simplify._cse_diff._forward_jacobian",
    "sympy.simplify._cse_diff._forward_jacobian_cse",
    "sympy.simplify._cse_diff._forward_jacobian_norm_in_cse_out",
    "sympy.simplify._cse_diff._remove_cse_from_derivative",
    "sympy.simplify.simplify.nc_simplify",
    "sympy.simplify.simplify.dotprodsimp",
    "sympy.calculus.util.is_convex",
];

#[test]
fn matsimp_matches_sympy() {
    let function = |path: &'static str| {
        let name = path.rsplit('.').next().expect("a name");
        (name, dispatch::object(path, false))
    };
    run_partial("matsimp", 13, |v| {
        let mut names: Vec<(&str, Obj)> = FUNCTIONS.into_iter().map(function).collect();
        let f = "Function('f')";
        names.push((
            "f",
            rsympy_core::parsing::parse_expr_with(f, None, &[], None, true),
        ));
        text(&eval(v, &names))
    });
}
