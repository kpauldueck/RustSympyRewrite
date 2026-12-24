//! Differential tests against mpmath's special functions: replays
//! `oracle/diff/mpf_special.json` (written by `oracle/gen_diff_special.py`).
//! Each vector runs from a fresh state, as in `diff_m2.rs`.

use std::path::Path;

use rsympy_mpf::ctx::{self, Value};
use rsympy_mpf::pynum::N;
use rsympy_mpf::{Mpf, special};
use rsympy_num::Int;
use serde_json::{Value as J, json};

/// Vectors whose result is `NotPortedYet`: mpmath's `nsum` and Riemann-
/// Siegel paths.
const NOT_PORTED: usize = 0;

fn m(v: &J) -> Mpf {
    Mpf {
        sign: v[0].as_u64().unwrap() as u8,
        man: v[1].as_str().unwrap().parse().unwrap(),
        exp: v[2].as_i64().unwrap().into(),
        bc: v[3].as_i64().unwrap(),
    }
}

fn num(v: &J) -> N {
    if let Some(n) = v.get("i") {
        return N::from(n.as_str().unwrap().parse::<Int>().unwrap());
    }
    match v.get("c") {
        Some(c) => N::from((m(&c[0]), m(&c[1]))),
        None => N::from(m(v)),
    }
}

fn jm(x: &Mpf) -> J {
    json!([x.sign, x.man.to_string(), x.e(), x.bc])
}

#[test]
fn special_functions() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../oracle/diff/mpf_special.json");
    let path = std::env::var("RSYMPY_MPF_SPECIAL").map_or(path, Into::into);
    let text = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let vectors: Vec<J> = serde_json::from_str(&text).expect("valid JSON");
    let all = std::env::var("RSYMPY_DIFF_ALL").is_ok();
    let (mut bad, mut not_ported) = (vec![], 0);
    for v in &vectors {
        ctx::reset_context();
        ctx::set_prec(v["p"].as_i64().unwrap());
        let name = v["f"].as_str().unwrap();
        let list = |v: &J| v.as_array().unwrap().iter().map(num).collect::<Vec<N>>();
        let a = &v["a"];
        if std::env::var("RSYMPY_DIFF_TRACE").is_ok() {
            println!("running {v}");
        }
        let r = match name {
            "hyper" => special::hyper(&list(&a[0]), &list(&a[1]), &num(&a[2])),
            "meijerg" => special::meijerg(
                &list(&a[0]),
                &list(&a[1]),
                &list(&a[2]),
                &list(&a[3]),
                &num(&a[4]),
                &num(&a[5]),
            ),
            _ => special::call(name, &list(a)).unwrap_or_else(|| panic!("no function {name}")),
        };
        let got = match r {
            Ok(Value::Mpf(x)) => jm(&x),
            Ok(Value::Mpc((re, im))) => json!({"c": [jm(&re), jm(&im)]}),
            Err(ctx::CtxError::NotPorted(what)) => {
                not_ported += 1;
                if all {
                    println!("not ported ({what}): {v}");
                }
                continue;
            }
            Err(e) => json!({ "e": e.class() }),
        };
        if got != v["o"] {
            bad.push(format!("{v}\n   got {got}"));
        }
    }
    let shown = if all { bad.len() } else { 10 };
    assert!(
        bad.is_empty(),
        "{} of {} wrong:\n{}",
        bad.len(),
        vectors.len(),
        bad[..bad.len().min(shown)].join("\n")
    );
    if std::env::var("RSYMPY_MPF_SPECIAL").is_err() {
        assert_eq!(not_ported, NOT_PORTED, "not ported vectors");
    }
}
