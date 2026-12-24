//! `sympy.solvers.pde`, the parts of `sympy.solvers.ode.systems` that need
//! no matrices, and `collect` on functions, against
//! `oracle/diff/core_pde.json`.

#![allow(clippy::mutable_key_type)]

#[path = "../../rsympy-core/tests/common/mod.rs"]
mod common;

use common::{Value, Vector};
use rsympy_core::Expr;
use rsympy_core::functions::application::FunctionClass;
use rsympy_core::parsing::eval::Args;
use rsympy_core::parsing::{Obj, ext};
use rsympy_core::simptools::collect;
use rsympy_solvers::deutils::{HintMatch, Hints, Key};
use rsympy_solvers::ode::systems::_component_division;
use rsympy_solvers::pde::{
    CheckResult, PdsolveResult, checkpdesol, classify_pde, classify_pde_dict, pde_separate, pdsolve,
};

fn text(t: &str) -> Value {
    Value::Str(t.to_string())
}

fn texts(v: &[String]) -> Value {
    Value::Tuple(v.iter().map(|t| text(t)).collect())
}

fn exprs(v: &Value) -> Vec<Expr> {
    let Value::List(v) = v else {
        panic!("no list: {v:?}")
    };
    v.iter()
        .map(|e| match e {
            Value::Expr(e) => e.clone(),
            e => panic!("no expression: {e:?}"),
        })
        .collect()
}

fn list(v: Vec<Expr>) -> Value {
    Value::List(v.into_iter().map(Value::Expr).collect())
}

/// `{'order': ..., hint: {...}, ..., 'default': ..., 'ordered_hints': ...}`
fn hints(h: &Hints) -> Value {
    let mut d = vec![(text("order"), Value::Int(h.order.into()))];
    for (hint, m) in h.matches.iter() {
        let HintMatch::Dict(m) = m else {
            panic!("a PDE hint with a solver")
        };
        let items = m.iter().map(|(k, v)| {
            let k = match k {
                Key::Str(k) => text(k),
                Key::Expr(k) => Value::Expr(k.clone()),
            };
            (k, Value::Expr(v.clone()))
        });
        d.push((text(hint), Value::Dict(items.collect())));
    }
    let default = h.default.as_deref().map_or(Value::None, text);
    d.push((text("default"), default));
    if h.order != 0 {
        d.push((text("ordered_hints"), texts(&h.ordered_hints)));
    }
    Value::Dict(d)
}

fn solved(r: PdsolveResult) -> Value {
    match r {
        PdsolveResult::Sol(e) => Value::Expr(e),
        PdsolveResult::All {
            order,
            default,
            sols,
        } => {
            let mut d = vec![
                (text("order"), Value::Int(order.into())),
                (
                    text("default"),
                    default.as_deref().map_or(Value::None, text),
                ),
            ];
            d.extend(sols.into_iter().map(|(h, e)| (text(&h), Value::Expr(e))));
            Value::Dict(d)
        }
    }
}

/// `{f: [g, ...]}` and `{f: equation}`, through the route.
fn eqs2dict(v: &Vector) -> Value {
    let arg = |i: usize| Obj::list(exprs(&v.args[i]).into_iter().map(Obj::Expr).collect());
    let args = Args {
        name: "_eqs2dict".to_string(),
        pos: vec![arg(0), arg(1)],
        kw: vec![],
    };
    rsympy_solvers::install();
    let Ok(Obj::Tuple(t)) = ext::call("sympy.solvers.ode.systems._eqs2dict", args) else {
        panic!("_eqs2dict gives a tuple")
    };
    Value::Tuple(t.iter().map(value).collect())
}

fn value(o: &Obj) -> Value {
    match o {
        Obj::Expr(e) => Value::Expr(e.clone()),
        Obj::Set(v) => Value::List(v.iter().map(value).collect()),
        Obj::Dict(d) => Value::Dict(
            d.borrow()
                .iter()
                .map(|(k, v)| (value(k), value(v)))
                .collect(),
        ),
        o => panic!("unexpected {o:?}"),
    }
}

fn run(v: &Vector) -> Value {
    match v.op.as_str() {
        "classify" => match classify_pde_dict(&v.expr(0), None, true) {
            Ok(h) => hints(&h),
            Err(t) => texts(&t),
        },
        "classify_eq" => texts(&classify_pde(&v.expr(0), None, true)),
        "classify_func" => texts(&classify_pde(&v.expr(0), Some(&v.expr(1)), true)),
        "pdsolve" => solved(pdsolve(&v.expr(0), None, v.str(1), None)),
        "pdsolve_func" => {
            let solvefun = FunctionClass::of(&v.expr(2));
            solved(pdsolve(
                &v.expr(0),
                Some(&v.expr(1)),
                "default",
                solvefun.as_ref(),
            ))
        }
        "checkpdesol" => match checkpdesol(&v.expr(0), &v.expr(1), None, false) {
            CheckResult::One(ok, _) => Value::Bool(ok),
            CheckResult::Many(_) => panic!("solve_for_func is false"),
        },
        "separate" => {
            let seps = exprs(&v.args[2]);
            match pde_separate(&v.expr(0), &v.expr(1), &seps, v.str(3)) {
                Some(parts) => list(parts.to_vec()),
                None => Value::None,
            }
        }
        "collect" => {
            let exact = v.params["exact"].as_bool().expect("exact");
            Value::Expr(collect(&v.expr(0), &exprs(&v.args[1]), None, exact))
        }
        "eqs2dict" => eqs2dict(v),
        "component_division" => {
            let parts = _component_division(&exprs(&v.args[0]), &exprs(&v.args[1]));
            Value::List(
                parts
                    .into_iter()
                    .map(|wcc| Value::List(wcc.into_iter().map(list).collect()))
                    .collect(),
            )
        }
        _ => v.unknown_op(),
    }
}

/// The vectors that do not pass yet wait for `simplify` and the ODE solvers.
#[test]
fn pde() {
    rsympy_solvers::install();
    common::run_partial("pde", 0, run);
}
