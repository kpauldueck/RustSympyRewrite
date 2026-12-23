//! Differential tests against SymPy: replays `oracle/diff/core_util.json`
//! (utilities, logic, assumptions, tensor, calculus, unify and codegen; see
//! `oracle/gen_diff_util.py`).

mod common;
#[path = "common/route.rs"]
mod route;

use common::{Value, Vector, run_partial};
use route::{to_obj, to_value};
use rsympy_core::parsing::{Obj, dispatch};

fn replay(v: &Vector) -> Value {
    let names: Vec<String> = match v.params["kw"].as_array() {
        Some(names) => names
            .iter()
            .map(|n| n.as_str().expect("a name").to_string())
            .collect(),
        None => Vec::new(),
    };
    let mut args: Vec<Obj> = v.args.iter().map(to_obj).collect();
    let kw = args.split_off(args.len() - names.len());
    let f = dispatch::object(&v.op, false);
    let out = dispatch::call(&f, args, names.into_iter().zip(kw).collect());
    match v.params["post"].as_str() {
        None => to_value(&out),
        Some("bool") => Value::Bool(out.truthy()),
        Some("list") => {
            let Obj::Iter(it) = &out else {
                return to_value(&Obj::list(dispatch::iterate(&out)));
            };
            Value::List(
                (0..400)
                    .map_while(|_| it.next())
                    .map(|o| to_value(&o))
                    .collect(),
            )
        }
        Some("indices") => {
            let Obj::Tuple(t) = &out else {
                panic!("not (indices, symmetries)")
            };
            to_value(&t[0])
        }
        Some(post) => panic!("post {post}"),
    }
}

#[test]
fn util_matches_sympy() {
    run_partial("util", 0, replay);
}
