//! Python code that uses numpy, scipy or mpmath, with `rsympy-numpy`,
//! `rsympy-scipy` and `rsympy-mpf` behind it: replays
//! `oracle/diff/{numpy,scipy,mpmath}_code.json` (see the
//! `oracle/gen_diff_*_code.py`).

use rsympy::core::error::SympyError;
use rsympy::core::parsing::pyrun::Session;
use rsympy::core::parsing::{numpy, scipy};
use serde_json::Value;

fn strings(v: &Value) -> Vec<&str> {
    let texts = v.as_array().expect("a list").iter();
    texts.map(|s| s.as_str().expect("a string")).collect()
}

/// What `print(repr(last))` writes after the other statements.
fn shown(install: fn(bool), before: &[&str], code: &[&str]) -> Result<String, SympyError> {
    rsympy::core::ctx::reset();
    install(true);
    let mut session = Session::default();
    let (last, first) = code.split_last().expect("an expression");
    for statement in before.iter().chain(first) {
        session.run(statement)?;
    }
    session.run(&format!("_ = {last}"))?;
    let (_, text) = session.run("print(repr(_))")?;
    Ok(text.trim_end_matches('\n').to_string())
}

#[test]
fn code_with_numpy_prints_what_python_prints() {
    replay("numpy_code.json", numpy::install);
}

#[test]
fn code_with_scipy_prints_what_python_prints() {
    replay("scipy_code.json", scipy::install);
}

/// Root finding, derivatives, sums, differential equations, linear algebra:
/// the parts of mpmath that `oracle/gen_tables_mpmath.py` copies.
#[test]
fn code_with_mpmath_prints_what_python_prints() {
    replay("mpmath_code.json", |_| {});
}

fn replay(file: &str, install: fn(bool)) {
    rsympy::raw::install();
    let path = format!("{}/../../oracle/diff/{file}", env!("CARGO_MANIFEST_DIR"));
    let text = std::fs::read_to_string(path).expect("the vectors");
    let vectors: Value = serde_json::from_str(&text).expect("JSON");
    let before = strings(&vectors["before"]);
    let mut wrong = vec![];
    let cases = vectors["code"].as_array().expect("a list");
    for case in cases {
        let code = strings(&case[0]);
        let difference = match (&case[1], shown(install, &before, &code)) {
            (Value::String(want), Ok(got)) if *want == got => continue,
            (Value::Object(want), Err(e)) if want["error"] == e.kind.python_name() => continue,
            (want, got) => format!("{}\n  want {want}\n  got  {got:?}", code.join("; ")),
        };
        wrong.push(difference);
    }
    scipy::install(false);
    numpy::install(false);
    assert!(
        wrong.is_empty(),
        "{} of {} differ:\n{}",
        wrong.len(),
        cases.len(),
        wrong.join("\n")
    );
}
