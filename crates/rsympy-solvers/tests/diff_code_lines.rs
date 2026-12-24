//! Replays oracle/diff/core_code_lines.json (oracle/gen_diff_code_lines.py):
//! everyday lines of code, read by `sympify`, in SymPy's four texts.

#[path = "../../rsympy-core/tests/common/mod.rs"]
mod common;

use common::Value;
use rsympy_core::error::not_ported;
use rsympy_core::parsing::{Obj, dispatch, instance};
use rsympy_core::printing::latex::{LatexSettings, latex_obj};
use rsympy_core::printing::obj_from_py;
use rsympy_core::printing::pretty::{PrettySettings, pretty};
use rsympy_core::printing::repr::{ReprSettings, srepr_obj};
use rsympy_core::printing::str::{StrSettings, sstr_obj};
use rsympy_core::sympify::{SympifyOptions, sympify_str_with};
use rsympy_core::{ErrorKind, catch, polys, testing};

/// `fuzz.dummies`: Dummy symbols numbered in the order they appear.
fn dummies(text: &str) -> String {
    const MARK: &str = "dummy_index=";
    let mut seen: Vec<&str> = Vec::new();
    let mut parts = text.split(MARK);
    let mut out = parts.next().unwrap_or_default().to_string();
    for part in parts {
        let end = part.find(|c: char| !c.is_ascii_digit());
        let (n, rest) = part.split_at(end.unwrap_or(part.len()));
        let i = seen.iter().position(|m| *m == n).unwrap_or_else(|| {
            seen.push(n);
            seen.len() - 1
        });
        out.push_str(&format!("{MARK}{i}{rest}"));
    }
    out
}

/// One text, or the exception that printing raised.
fn text(f: impl FnOnce() -> String) -> Value {
    match catch(f) {
        Ok(s) => Value::Str(dummies(&testing::number_objects(&s))),
        Err(e) if e.kind == ErrorKind::NotPortedYet => not_ported(e.message),
        Err(e) => Value::Error(e.kind.python_name().to_string()),
    }
}

fn answer(code: &str) -> Value {
    instance::forget();
    polys::rootoftools::clear_cache();
    let mut lines: Vec<&str> = code.split('\n').collect();
    let code = lines.pop().expect("one line");
    let mut options = SympifyOptions::default();
    for line in lines {
        let [kind, path, _, name] = line.split(' ').collect::<Vec<_>>()[..] else {
            panic!("`{line}` imports nothing");
        };
        let locals = options.locals.get_or_insert_default();
        locals.insert(name.to_string(), dispatch::object(path, kind == "class"));
    }
    let o: Obj = sympify_str_with(code, options);
    let repr = ReprSettings {
        order: Some("none".into()),
        ..ReprSettings::default()
    };
    Value::List(vec![
        text(|| srepr_obj(&obj_from_py(&o), repr)),
        text(|| sstr_obj(&obj_from_py(&o), StrSettings::default())),
        text(|| latex_obj(&obj_from_py(&o), LatexSettings::default())),
        text(|| pretty(&obj_from_py(&o), PrettySettings::default())),
    ])
}

#[test]
fn code_lines() {
    common::run("code_lines", |v| match v.op.as_str() {
        "ask" => answer(v.str(0)),
        _ => v.unknown_op(),
    });
}
