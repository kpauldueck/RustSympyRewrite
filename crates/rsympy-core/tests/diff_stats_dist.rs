//! Differential tests against SymPy: replays
//! `oracle/diff/core_stats_dist.json` (the distributions of
//! `sympy.stats.crv_types` and `drv_types`; see
//! `oracle/gen_diff_stats_dist.py`).
//!
//! The calls go through the evaluator's names, as SymPy's own tests do.

mod common;

use common::{Value, Vector, run_partial};
use rsympy_core::parsing::dispatch;
use rsympy_core::parsing::pyobj::Obj;
use rsympy_core::py::PyDict;
use rsympy_core::{Expr, basic, symbol};

fn object(v: &Value) -> Obj {
    match v {
        Value::Expr(e) => Obj::Expr(e.clone()),
        Value::Int(i) => Obj::Int(i.clone()),
        Value::Float(f) => Obj::Float(f.parse().expect("a float")),
        Value::Str(s) => Obj::str(s),
        other => panic!("not an argument: {other:?}"),
    }
}

fn exprs(o: Obj) -> Expr {
    match o {
        Obj::Expr(e) => e,
        o => panic!("no SymPy object: {o:?}"),
    }
}

/// `plain(e)` in the generator, as a value.
fn plain(o: Obj) -> Value {
    match o {
        Obj::None => Value::None,
        Obj::Int(i) => Value::Int(i),
        Obj::Bool(b) => Value::Bool(b),
        Obj::Float(f) => Value::Float(format!("{f:?}")),
        Obj::Expr(e) => {
            let mut rule = PyDict::new();
            for d in e.atoms_where(Expr::is_Dummy) {
                let name = format!("{}_dummy", d.name().expect("a Dummy has a name"));
                rule.insert(d, symbol::symbol(&name));
            }
            Value::Expr(basic::xreplace(&e, &rule))
        }
        o => panic!("no value: {o:?}"),
    }
}

fn answer(v: &Vector) -> Value {
    let mut args: Vec<Obj> = v.args.iter().map(object).collect();
    let target = v.param_str("name");
    if v.op == "make" {
        args.insert(0, Obj::str("X"));
        let rv = exprs(dispatch::call(
            &dispatch::object(target, false),
            args,
            vec![],
        ));
        let dist = rv.arg(1).arg(1);
        return Value::List(dist.args().iter().cloned().map(Value::Expr).collect());
    }
    let x = (!matches!(v.op.as_str(), "set" | "integral")).then(|| args.pop().expect("a point"));
    let dist = dispatch::call(&dispatch::object(target, true), args, vec![]);
    plain(match (v.op.as_str(), x) {
        ("set", _) => dispatch::attribute(&dist, "set"),
        ("integral", _) => {
            let x = symbol::symbol("x");
            let args = vec![Obj::Expr(x.powi(2)), Obj::Expr(x)];
            let evaluate = vec![("evaluate".to_string(), Obj::Bool(false))];
            dispatch::method(&dist, "expectation", args, evaluate)
        }
        ("pdf", Some(x)) => dispatch::call(&dist, vec![x], vec![]),
        (name, Some(x)) => dispatch::method(&dist, name, vec![x], vec![]),
        _ => return v.unknown_op(),
    })
}

#[test]
fn stats_dist() {
    run_partial("stats_dist", 368, answer);
}
