//! Python code that draws with matplotlib, with `rsympy-matplotlib` behind
//! it: replays `oracle/diff/matplotlib_code.json` (see
//! `oracle/gen_diff_matplotlib_code.py`). What is drawn is compared step by
//! step.

use rsympy::core::error::SympyError;
use rsympy::core::parsing::matplotlib;
use rsympy::core::parsing::pyrun::Session;
use serde_json::Value;

/// How far a number may be off, in pixels.
const NEAR: f64 = 0.02;

fn strings(v: &Value) -> Vec<&str> {
    let texts = v.as_array().expect("a list").iter();
    texts.map(|s| s.as_str().expect("a string")).collect()
}

/// The lines that differ.
fn run(before: &[&str], case: &Value) -> Result<Vec<String>, SympyError> {
    rsympy::core::ctx::reset();
    matplotlib::install(true);
    let mut session = Session::default();
    for line in before {
        session.run(line)?;
    }
    let mut wrong = vec![];
    for statement in case["code"].as_array().expect("statements") {
        let code = statement[0].as_str().expect("code");
        let Some(want) = statement[1].as_str() else {
            session.run(code)?;
            continue;
        };
        let (_, got) = session.run(&format!("print(repr(({code})))"))?;
        if got.trim_end() != want {
            wrong.push(format!(
                "{code}\n    want {want}\n    got  {}",
                got.trim_end()
            ));
        }
    }
    // (to look at them, or for `oracle/matplotlib_pictures.py`)
    if let Ok(to) = std::env::var("PICTURES") {
        let n = case["number"].as_u64().expect("a number");
        for ending in ["png", "svg"] {
            session.run(&format!("fig.savefig('{to}/{n}.{ending}')"))?;
        }
    }
    let (_, log) = session.run("print('\\0'.join(plt._tool('log', fig)))")?;
    let got: Vec<&str> = log.trim_end_matches('\n').split('\0').collect();
    let want = strings(&case["log"]);
    for (n, w) in want.iter().enumerate() {
        let g = got.get(n).copied().unwrap_or("nothing");
        if !alike(w, g) {
            wrong.push(format!("line {n}\n    want {w}\n    got  {g}"));
        }
    }
    if got.len() > want.len() {
        wrong.push(format!(
            "{} lines more: {}",
            got.len() - want.len(),
            got[want.len()]
        ));
    }
    Ok(wrong)
}

/// Whether two lines are the same but for the last digits of the numbers.
fn alike(a: &str, b: &str) -> bool {
    let words = |s: &str| -> Vec<String> {
        // (the text stands after the colours)
        s.split([' ', ',']).map(str::to_string).collect()
    };
    let (a, b) = (words(a), words(b));
    let split = |s: &str| {
        let at = s
            .find(|c: char| c.is_ascii_digit() || c == '-')
            .unwrap_or(s.len());
        let (head, tail) = s.split_at(at);
        (head.to_string(), tail.parse::<f64>().ok())
    };
    a.len() == b.len()
        && a.iter().zip(&b).all(|(a, b)| {
            a == b
                || match (split(a), split(b)) {
                    ((h, Some(x)), (k, Some(y))) => h == k && (x - y).abs() <= NEAR,
                    _ => false,
                }
        })
}

#[test]
fn code_with_matplotlib_draws_what_matplotlib_draws() {
    rsympy::raw::install();
    let path = format!(
        "{}/../../oracle/diff/matplotlib_code.json",
        env!("CARGO_MANIFEST_DIR")
    );
    let text = std::fs::read_to_string(path).expect("the vectors");
    let vectors: Value = serde_json::from_str(&text).expect("JSON");
    let before = strings(&vectors["before"]);
    let cases = vectors["cases"].as_array().expect("a list");
    let (mut wrong, mut out) = (0, String::new());
    let most = std::env::var("SHOW").map_or(3, |n| n.parse().expect("a number"));
    for (n, case) in cases.iter().enumerate() {
        let differ = match run(&before, case) {
            Ok(d) if d.is_empty() => continue,
            Ok(d) => format!("{}: {}", d.len(), d[..d.len().min(most)].join("\n  ")),
            Err(e) => format!("{e:?}"),
        };
        wrong += 1;
        let code = case["code"][0][0].as_str().expect("code");
        out += &format!("script {n} ({code} ...)\n  {differ}\n");
    }
    matplotlib::install(false);
    rsympy::core::parsing::numpy::install(false);
    assert!(wrong == 0, "{wrong} of {} differ:\n{out}", cases.len());
}
