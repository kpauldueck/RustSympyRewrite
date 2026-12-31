//! The interpreter runs code in two ways: it walks the nodes, or trees that
//! it made of them (`parsing/pyrun/code.rs`). Both must print what CPython
//! prints for the scripts of `oracle/gen_diff_python_code.py`, and for the
//! wrong calls of `oracle/gen_diff_mistakes.py`.

use rsympy::core::parsing::pyrun::{Ready, Session, make_ready};
use serde_json::Value;

/// What the script prints, and the class of the error it ends with.
fn run(script: &str) -> (String, Option<&'static str>) {
    rsympy::core::ctx::reset();
    let script = format!("exec({})", serde_json::to_string(script).expect("a string"));
    let (made, before) = rsympy::core::ctx::capture_output(|| Session::default().run(&script));
    match made {
        Ok((_, printed)) => (before + &printed, None),
        Err(e) => (before, Some(e.kind.python_name())),
    }
}

/// Runs the scripts of `oracle/diff/{name}.json`.
fn check(name: &str) {
    rsympy::raw::install();
    let folder = concat!(env!("CARGO_MANIFEST_DIR"), "/../../oracle/diff");
    let text = std::fs::read_to_string(format!("{folder}/{name}.json")).expect("the vectors");
    let cases: Value = serde_json::from_str(&text).expect("JSON");
    let mut wrong = vec![];
    for (i, case) in cases.as_array().expect("a list").iter().enumerate() {
        let part = |i: usize| case[i].as_str();
        for ready in [Ready::Never, Ready::Again, Ready::Always] {
            make_ready(ready);
            let (printed, error) = run(part(0).expect("a script"));
            // (what a script prints before an error is not given)
            if error != part(2) || error.is_none() && Some(&*printed) != part(1) {
                wrong.push(format!(
                    "script {i}, {ready:?}\n{}\n  want {:?}, {:?}\n  got  {printed:?}, {error:?}",
                    case[0].as_str().expect("a script"),
                    part(1),
                    part(2),
                ));
            }
        }
    }
    let first: Vec<_> = wrong.iter().take(5).cloned().collect();
    assert!(
        wrong.is_empty(),
        "{} differ:\n{}",
        wrong.len(),
        first.join("\n")
    );
}

#[test]
fn scripts_print_what_python_prints() {
    let thread = std::thread::Builder::new().stack_size(256 << 20);
    let run = || {
        rsympy::core::limit_stack(256 << 20);
        check("python_code");
        check("mistakes");
    };
    let thread = thread.spawn(run).expect("a thread");
    if let Err(e) = thread.join() {
        std::panic::resume_unwind(e);
    }
}
