//! Differential tests against SymPy: replays
//! `oracle/diff/core_codeprinters.json` (`sympy.ccode`, `pycode`, `fcode`
//! and the other printers of program code; see
//! `oracle/gen_diff_codeprinters.py`).

use crate::common::{Value, Vector, run_partial};
use rsympy_core::parsing::{Obj, dispatch};
use rsympy_core::printing::obj_from_py;

/// The modules of the functions.
fn target(name: &str) -> String {
    let module = match name {
        "ccode" | "cxxcode" | "fcode" | "rust_code" => "codeprinter",
        _ => name.strip_suffix("_code").unwrap_or(name),
    };
    format!("sympy.printing.{module}.{name}")
}

/// The answer with `human=False` has sets; the vectors sort them by `str`.
fn sorted(o: Obj) -> Value {
    let Obj::Tuple(v) = &o else {
        return crate::route::to_value(&o);
    };
    let sort = |o: &Obj| {
        let Obj::Set(v) = o else { panic!("no set") };
        let mut v: Vec<Obj> = v.to_vec();
        let key = |o: &Obj| match o {
            Obj::Tuple(v) => obj_from_py(&v[0]).to_string(),
            o => obj_from_py(o).to_string(),
        };
        v.sort_by_cached_key(key);
        Value::List(v.iter().map(crate::route::to_value).collect())
    };
    Value::Tuple(vec![
        sort(&v[0]),
        sort(&v[1]),
        crate::route::to_value(&v[2]),
    ])
}

fn replay(v: &Vector) -> Value {
    let Value::Dict(settings) = &v.args[1] else {
        panic!("settings are a dict")
    };
    let mut settings: Vec<(String, Obj)> = settings
        .iter()
        .map(|(k, x)| match k {
            Value::Str(k) => (k.clone(), crate::route::to_obj(x)),
            k => panic!("{k:?} as a setting"),
        })
        .collect();
    let (e, to) = (
        crate::route::to_obj(&v.args[0]),
        crate::route::to_obj(&v.args[2]),
    );
    sorted(if v.op.ends_with("Printer") {
        rsympy_core::parsing::doprint(&v.op, &e, &to, settings)
    } else {
        if !matches!(to, Obj::None) {
            settings.push(("assign_to".to_string(), to));
        }
        dispatch::call(&dispatch::object(&target(&v.op), false), vec![e], settings)
    })
}

#[test]
fn codeprinters_match_sympy() {
    run_partial("codeprinters", 23, replay);
}
