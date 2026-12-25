//! Python code that uses numpy, with `rsympy-numpy` behind it: replays
//! `oracle/diff/numpy_code.json` (see `oracle/gen_diff_numpy_code.py`).

use rsympy::core::error::SympyError;
use rsympy::core::parsing::numpy;
use rsympy::core::parsing::pyrun::Session;
use serde_json::Value;

fn strings(v: &Value) -> Vec<&str> {
    let texts = v.as_array().expect("a list").iter();
    texts.map(|s| s.as_str().expect("a string")).collect()
}

/// What `print(repr(last))` writes after the other statements.
fn shown(before: &[&str], code: &[&str]) -> Result<String, SympyError> {
    rsympy::core::ctx::reset();
    numpy::install(true);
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
    rsympy::install();
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../oracle/diff/numpy_code.json"
    );
    let text = std::fs::read_to_string(path).expect("the vectors");
    let vectors: Value = serde_json::from_str(&text).expect("JSON");
    let before = strings(&vectors["before"]);
    let mut wrong = vec![];
    let cases = vectors["code"].as_array().expect("a list");
    for case in cases {
        let code = strings(&case[0]);
        let difference = match (&case[1], shown(&before, &code)) {
            (Value::String(want), Ok(got)) if *want == got => continue,
            (Value::Object(want), Err(e)) if want["error"] == e.kind.python_name() => continue,
            (want, got) => format!("{}\n  want {want}\n  got  {got:?}", code.join("; ")),
        };
        wrong.push(difference);
    }
    numpy::install(false);
    assert!(
        wrong.is_empty(),
        "{} of {} differ:\n{}",
        wrong.len(),
        cases.len(),
        wrong.join("\n")
    );
}
