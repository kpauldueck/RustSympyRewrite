//! Differential tests against SymPy: replays `oracle/diff/core_physprint.json`
//! (objects of `sympy.physics` and `sympy.printing`, and the functions that
//! print; see `oracle/gen_diff_physprint.py`). The code runs as in
//! `examples/ask.rs` of the crate `rsympy`.

mod common;

use std::cell::RefCell;

use common::{Value, run};
use rsympy_core::ErrorKind;
use rsympy_core::ctx::with_adjoint_is_dagger;
use rsympy_core::error::{catch, reraise};
use rsympy_core::parsing::{Obj, dispatch, pyrun};
use rsympy_core::printing::latex::{LatexSettings, latex_obj};
use rsympy_core::printing::obj_from_py;
use rsympy_core::printing::pretty::{PrettySettings, pretty};
use rsympy_core::printing::repr::{ReprSettings, srepr_obj};
use rsympy_core::printing::str::{StrSettings, sstr_obj};
use rsympy_core::sympify::{SympifyOptions, sympify_str_with};
use rsympy_core::testing::number_objects;
use serde_json::{Value as Json, json};

thread_local!(static PRINTED: RefCell<String> = const { RefCell::new(String::new()) });

/// The text, or the error that SymPy raises there.
fn text(f: impl FnOnce() -> String) -> Json {
    match catch(f) {
        Ok(s) => json!(number_objects(&s)),
        Err(e) if e.kind == ErrorKind::NotPortedYet => reraise(e),
        Err(e) => json!({"error": e.kind.python_name()}),
    }
}

fn answer(code: &str) -> Json {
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
    let o = match catch(|| sympify_str_with(code, options)) {
        Ok(o) => obj_from_py(&o),
        Err(e) if e.kind == ErrorKind::NotPortedYet => reraise(e),
        Err(e) => return json!({"error": e.kind.python_name()}),
    };
    let repr = ReprSettings {
        order: Some("none".into()),
        ..ReprSettings::default()
    };
    json!({
        "repr": text(|| srepr_obj(&o, repr)),
        "str": text(|| sstr_obj(&o, StrSettings::default())),
        "latex": text(|| latex_obj(&o, LatexSettings::default())),
        "pretty": text(|| pretty(&o, PrettySettings::default())),
    })
}

#[test]
fn physics_and_printing_match_sympy() {
    pyrun::set_terminal(|text| PRINTED.with_borrow_mut(|p| p.push_str(text)));
    run("physprint", |v| {
        PRINTED.take();
        let mut out = with_adjoint_is_dagger(false, || answer(v.str(0)));
        out["printed"] = json!(PRINTED.take());
        // (as a string, so that a difference shows)
        let Value::Str(want) = v.expected() else {
            return Value::Str(out.to_string());
        };
        let same = serde_json::from_str::<Json>(&want).expect("JSON") == out;
        Value::Str(if same { want } else { out.to_string() })
    });
}
