//! `oracle/gen_diff_ode_single.py`: what each solver class of
//! `sympy.solvers.ode.single` matches, and its unsimplified solutions.

#[path = "../../rsympy-core/tests/common/mod.rs"]
mod common;

use std::rc::Rc;

use common::Value;
use rsympy_core::parsing::{Obj, dispatch};
use rsympy_core::testing;
use rsympy_solvers::ode::single::{SingleODEProblem, solver_map, solver_obj};

const KEY: &str = "dummy_index=";

/// Dummies numbered in the order they appear.
fn numbered(text: &str) -> String {
    let mut parts = text.split(KEY);
    let mut out = parts.next().unwrap_or("").to_string();
    let mut seen: Vec<&str> = Vec::new();
    for part in parts {
        let end = part.find(|c: char| !c.is_ascii_digit());
        let (index, rest) = part.split_at(end.unwrap_or(part.len()));
        let at = seen.iter().position(|i| *i == index).unwrap_or_else(|| {
            seen.push(index);
            seen.len() - 1
        });
        out.push_str(&format!("{KEY}{at}{rest}"));
    }
    out
}

#[test]
fn matches_and_solutions() {
    let not_ported =
        std::env::var("RSYMPY_ODE_UNPORTED").map_or(0, |n| n.parse().expect("a count"));
    rsympy_solvers::install();
    common::run_partial("ode_single", not_ported, |v| {
        if v.op == "besselsimp" {
            let f = dispatch::object("sympy.simplify.simplify.besselsimp", false);
            let Obj::Expr(e) = dispatch::call(&f, vec![Obj::Expr(v.expr(0))], vec![]) else {
                unreachable!("an expression")
            };
            return Value::Str(numbered(&testing::encode(&e)));
        }
        let (eq, func) = (v.expr(0), v.expr(1));
        let problem = SingleODEProblem::new(&eq, &func, func.arg(0), true, None, None);
        let (_, class) = solver_map()
            .into_iter()
            .find(|(hint, _)| *hint == v.str(2))
            .expect("a hint");
        let solver = class(Rc::new(problem));
        if v.op == "matches" {
            solver.borrow_mut().matches();
            let Obj::Py(o) = solver_obj(&solver) else {
                unreachable!("an object")
            };
            return Value::Str(numbered(&o.text()));
        }
        let sols = solver.borrow_mut().get_general_solution(false);
        let texts: Vec<String> = sols.iter().map(testing::encode).collect();
        Value::Str(numbered(&texts.join("; ")))
    });
}
