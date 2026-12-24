//! Differential tests against SymPy: replays
//! `oracle/diff/core_polydocs.json` (sympy.polys as its docstrings use it,
//! in all four printers; see `oracle/gen_diff_polydocs.py`).

mod common;

use common::{Value, run_partial};
use rsympy_core::parsing::{Obj, dispatch, instance};
use rsympy_core::printing::latex::{LatexSettings, latex_obj};
use rsympy_core::printing::obj_from_py;
use rsympy_core::printing::pretty::{PrettySettings, pretty};
use rsympy_core::printing::repr::{ReprSettings, srepr_obj};
use rsympy_core::printing::str::{StrSettings, sstr_obj};
use rsympy_core::sympify::{SympifyOptions, sympify_str_with};
use rsympy_core::{ErrorKind, catch, testing};

/// `f()`, or the class of the exception behind a `!`.
fn text(f: impl FnOnce() -> String) -> Value {
    Value::Str(match catch(f) {
        Ok(s) => testing::number_objects(&s),
        Err(e) if e.kind == ErrorKind::NotPortedYet => format!("not ported: {}", e.message),
        Err(e) => format!("!{}", e.kind.python_name()),
    })
}

/// The object that the last line gives; the ones before say what its names
/// are (`class sympy.core.mul.Mul as Mul`, `function ...`, `int 3 as int_3`).
fn evaluate(code: &str) -> Obj {
    let mut lines: Vec<&str> = code.split('\n').collect();
    let code = lines.pop().expect("one line");
    let mut options = SympifyOptions::default();
    for line in lines {
        let [kind, path, _, name] = line.split(' ').collect::<Vec<_>>()[..] else {
            panic!("`{line}` imports nothing");
        };
        let object = match kind {
            "int" => Obj::Int(path.parse().expect("an int")),
            "float" => Obj::Float(path.parse().expect("a float")),
            kind => dispatch::object(path, kind == "class"),
        };
        let locals = options.locals.get_or_insert_default();
        locals.insert(name.to_string(), object);
    }
    sympify_str_with(code, options)
}

fn replay() {
    run_partial("polydocs", 0, |v| {
        let ("code", [Value::Str(code)]) = (v.op.as_str(), v.args.as_slice()) else {
            return v.unknown_op();
        };
        instance::forget();
        let o = obj_from_py(&evaluate(code));
        let repr = ReprSettings {
            order: Some("none".into()),
            ..ReprSettings::default()
        };
        Value::Tuple(vec![
            text(|| srepr_obj(&o, repr)),
            text(|| sstr_obj(&o, StrSettings::default())),
            text(|| latex_obj(&o, LatexSettings::default())),
            text(|| pretty(&o, PrettySettings::default())),
        ])
    });
}

#[test]
fn polydocs_match_sympy() {
    // (the evaluator nests deeper than a test thread's stack in debug builds)
    let thread = std::thread::Builder::new().stack_size(256 << 20);
    let done = thread.spawn(replay).expect("a thread").join();
    if let Err(e) = done {
        std::panic::resume_unwind(e);
    }
}
