//! Differential tests against SymPy: replays `oracle/diff/core_indexed.json`
//! (`IndexedBase`, `Indexed`, `Idx`, `sympy.tensor.index_methods`, simple
//! %-formatting, and code printers as objects; see
//! `oracle/gen_diff_indexed.py`).

mod common;
#[path = "common/route.rs"]
mod route;

use common::{Value, Vector, run_partial};
use route::{to_obj, to_value};
use rsympy_core::parsing::{self, Obj, dispatch};
use rsympy_core::testing;

fn sorted(mut v: Vec<String>) -> String {
    v.sort();
    v.join(", ")
}

/// Sets, dicts and tuples in the order of the texts of their items.
fn text(o: &Obj) -> String {
    let all = |v: &[Obj]| v.iter().map(text).collect::<Vec<_>>();
    match o {
        Obj::None => "None".to_string(),
        Obj::Expr(e) => testing::encode(e),
        Obj::List(v) => format!("list({})", all(&v.borrow()).join(", ")),
        Obj::Set(v) => format!("set({})", sorted(all(&v.to_vec()))),
        Obj::Tuple(v) => format!("tuple({})", sorted(all(v))),
        Obj::Dict(d) => {
            let d = d.borrow();
            let pairs = d.iter().map(|(k, v)| format!("{}: {}", text(k), text(v)));
            format!("{{{}}}", sorted(pairs.collect()))
        }
        o => panic!("{o:?} in an answer"),
    }
}

fn call(target: &str, o: Obj) -> Obj {
    dispatch::call(&dispatch::object(target, false), vec![o], vec![])
}

fn replay(v: &Vector) -> Value {
    let args: Vec<Obj> = v.args.iter().map(to_obj).collect();
    match &*v.op {
        "eval" => to_value(&parsing::parse_expr_with(v.str(0), None, &[], None, true)),
        "indices" => {
            let Obj::Tuple(t) = call("sympy.tensor.index_methods.get_indices", args[0].clone())
            else {
                panic!("a tuple")
            };
            Value::Str(text(&t[0]))
        }
        "structure" => Value::Str(text(&call(
            "sympy.tensor.index_methods.get_contraction_structure",
            args[0].clone(),
        ))),
        op @ ("printer" | "_print") => {
            let class = dispatch::object(&format!("sympy.printing.{}", v.str(0)), true);
            let printer = dispatch::call(&class, vec![args[1].clone()], vec![]);
            let method = if op == "printer" { "doprint" } else { op };
            // (no name to assign to: some of the methods have no such argument)
            let given = match &args[2..] {
                [e, Obj::None] if op == "printer" => vec![e.clone()],
                all => all.to_vec(),
            };
            to_value(&dispatch::method(&printer, method, given, vec![]))
        }
        _ => v.unknown_op(),
    }
}

#[test]
fn indexed_matches_sympy() {
    run_partial("indexed", 0, replay);
}
