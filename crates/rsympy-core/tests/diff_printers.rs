//! Differential tests against SymPy: replays `oracle/diff/core_printers.json`
//! (`mathml`, `python`, `dotprint`, `tree`, `smtlib_code`, `torch_code`; see
//! `oracle/gen_diff_printers.py`).

mod common;
#[path = "common/route.rs"]
mod route;

use common::{Value, Vector, run_partial};
use route::{to_obj, to_value};
use rsympy_core::error::{ErrorKind, catch, reraise};
use rsympy_core::parsing::{Obj, dispatch};

fn call(name: &str, o: Obj, kwargs: Vec<(String, Obj)>) -> Value {
    let module = match name {
        "dotprint" | "dotnode" | "dotedges" | "purestr" => "dot",
        "smtlib_code" => "smtlib",
        "torch_code" => "pytorch",
        name => name,
    };
    let f = dispatch::object(&format!("sympy.printing.{module}.{name}"), false);
    to_value(&dispatch::call(&f, vec![o], kwargs))
}

fn replay(v: &Vector) -> Value {
    let o = to_obj(&v.args[0]);
    if v.op != "mathml2" {
        let Value::Dict(kwargs) = &v.args[1] else {
            panic!("the keyword arguments are a dict")
        };
        let kwargs = kwargs.iter().map(|(k, x)| match k {
            Value::Str(k) => (k.clone(), to_obj(x)),
            k => panic!("{k:?} as a keyword"),
        });
        return call(&v.op, o, kwargs.collect());
    }
    let printer = |name: &str| {
        let kwargs = vec![("printer".to_string(), Obj::str(name))];
        match catch(|| call("mathml", o.clone(), kwargs)) {
            Ok(v) => v,
            Err(e) if e.kind == ErrorKind::NotPortedYet => reraise(e),
            Err(e) => Value::Str(format!("!{}", e.kind.python_name())),
        }
    };
    Value::Tuple(vec![printer("content"), printer("presentation")])
}

#[test]
fn printers_match_sympy() {
    run_partial("printers", 13, replay);
}
