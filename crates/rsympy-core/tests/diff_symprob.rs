//! Differential tests against SymPy: replays `oracle/diff/core_symprob.json`
//! (symbolic probabilities and `variance_prop`; see
//! `oracle/gen_diff_symprob.py`).

mod common;

use common::{Value, Vector, run_partial};
use rsympy_core::parsing::{Obj, dispatch};

fn dispatch_vector(v: &Vector) -> Value {
    let exprs =
        |from: usize| -> Vec<Obj> { (from..v.args.len()).map(|i| Obj::Expr(v.expr(i))).collect() };
    let class = |name: &str| {
        let path = format!("sympy.stats.symbolic_probability.{name}");
        dispatch::object(&path, true)
    };
    let out = match v.op.as_str() {
        "expand" => dispatch::method(&Obj::Expr(v.expr(0)), "expand", vec![], vec![]),
        "variance_prop" => {
            let covar = v.args[1] == Value::Bool(true);
            let args = vec![Obj::Expr(v.expr(0)), Obj::list(exprs(2)), Obj::Bool(covar)];
            let f = dispatch::object("sympy.stats.error_prop.variance_prop", false);
            dispatch::call(&f, args, vec![])
        }
        op => match op.strip_prefix("rewrite ") {
            Some(to) => {
                let e = Obj::Expr(v.expr(0));
                dispatch::method(&e, "rewrite", vec![class(to)], vec![])
            }
            None => dispatch::call(&class(op), exprs(0), vec![]),
        },
    };
    match out {
        Obj::Expr(e) => Value::Expr(e),
        o => panic!("{o:?}"),
    }
}

#[test]
fn symbolic_probabilities_match_sympy() {
    run_partial("symprob", 52, dispatch_vector);
}
