//! Differential tests against SymPy: replays `oracle/diff/core_polyext.json`
//! (the rest of `sympy.polys`; see
//! `oracle/gen_diff_polyext.py`).
//! `RSYMPY_POLYEXT=<file>` replays another file of that script instead,
//! for which any number of vectors may be unported.

use std::collections::BTreeMap;
use std::panic::AssertUnwindSafe;

use rsympy_core::parsing::alike::alike;
use rsympy_core::parsing::{Obj, dispatch, instance};
use rsympy_core::{ErrorKind, catch, ctx, testing};
use serde_json::Value as Json;

/// The value of such a text.
fn read(j: &Json) -> Obj {
    testing::parse_object(j.as_str().expect("a text"))
}

fn perform(v: &Json) -> Obj {
    let f = v["f"].as_str().expect("f");
    let mut args: Vec<Obj> = v["a"].as_array().expect("a").iter().map(read).collect();
    let keywords = v.get("k").and_then(Json::as_object);
    let keywords = keywords
        .into_iter()
        .flatten()
        .map(|(k, x)| (k.clone(), read(x)))
        .collect();
    match (f, f.strip_prefix('.')) {
        (_, Some(name)) => {
            let me = args.remove(0);
            dispatch::method(&me, name, args, keywords)
        }
        ("()", _) => {
            let me = args.remove(0);
            dispatch::call(&me, args, keywords)
        }
        _ if f.len() > 1 && f.starts_with(['*', '%']) && f != "**" => {
            let items = dispatch::call(&dispatch::object(&f[1..], false), args, keywords);
            let items = dispatch::iterate(&items);
            if f.starts_with('*') {
                Obj::list(items)
            } else {
                Obj::Set(std::rc::Rc::new(items))
            }
        }
        _ if let Some(name) = f.strip_prefix('@') => dispatch::attribute(&args[0], name),
        ("neg", _) => dispatch::unary("-", &args[0]),
        ("+" | "-" | "*" | "/" | "**" | "//" | "%" | "==", _) => {
            dispatch::binary(f, &args[0], &args[1])
        }
        _ => {
            let class = f
                .rsplit('.')
                .next()
                .is_some_and(|n| n.starts_with(char::is_uppercase));
            dispatch::call(&dispatch::object(f, class), args, keywords)
        }
    }
}

#[test]
fn polyext() {
    const NOT_PORTED: usize = 0;
    let other = std::env::var_os("RSYMPY_POLYEXT");
    let path = other.clone().map_or_else(
        || {
            let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
            root.join("../../oracle/diff/core_polyext.json")
        },
        Into::into,
    );
    let vectors = std::fs::read_to_string(&path).expect("the vectors");
    let vectors: Vec<Json> = serde_json::from_str(&vectors).expect("JSON");
    let all = std::env::var_os("RSYMPY_DIFF_ALL").is_some();
    let hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let mut failures = Vec::new();
    let mut unported = BTreeMap::<String, usize>::new();
    for (i, v) in vectors.iter().enumerate() {
        ctx::reset();
        instance::forget();
        let mut message = String::new();
        let r = &v["r"];
        let expected = |o: &Obj| {
            // (the numbers in the answer are for other objects)
            instance::forget();
            r.is_string() && catch(|| alike(&read(r), o)).unwrap_or(false)
        };
        let got = match std::panic::catch_unwind(AssertUnwindSafe(|| catch(|| perform(v)))) {
            // (which of the objects inside are one and the same is not looked at)
            Ok(Ok(o)) if expected(&o) => continue,
            Ok(Ok(o)) => {
                let text = catch(|| testing::number_objects(&instance::encode(&o)));
                Json::String(text.unwrap_or_else(|e| e.message))
            }
            Ok(Err(e)) if e.kind == ErrorKind::NotPortedYet => {
                let f = v["f"].as_str().expect("f");
                *unported.entry(format!("{f}: {}", e.message)).or_default() += 1;
                continue;
            }
            Ok(Err(e)) => {
                message = e.message;
                serde_json::json!({"error": e.kind.python_name()})
            }
            Err(_) => Json::String("a Rust panic".to_string()),
        };
        if got != *r {
            let most = if all { usize::MAX } else { 700 };
            let clip = |j: &Json| j.to_string().chars().take(most).collect::<String>();
            failures.push(format!(
                "#{i} {}({}) {}\n    expected {}\n         got {} {message}",
                v["f"],
                clip(&v["a"]),
                v.get("k").unwrap_or(&Json::Null),
                clip(r),
                clip(&got)
            ));
        }
    }
    std::panic::set_hook(hook);
    let missing: usize = unported.values().sum();
    if std::env::var_os("RSYMPY_DIFF_UNPORTED").is_some() {
        for (reason, n) in &unported {
            println!("{n:6} {reason}");
        }
    }
    let shown = if all { usize::MAX } else { 20 };
    assert!(
        failures.is_empty(),
        "{} of {} vectors differ:\n{}",
        failures.len(),
        vectors.len(),
        failures
            .iter()
            .take(shown)
            .cloned()
            .collect::<Vec<_>>()
            .join("\n")
    );
    println!("{} vectors, {missing} not ported", vectors.len());
    assert!(
        other.is_some() || missing == NOT_PORTED,
        "{missing} vectors are not ported, {NOT_PORTED} expected: update the number in diff_polyext.rs if it went down"
    );
}
