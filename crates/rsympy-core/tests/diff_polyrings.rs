//! Differential tests against SymPy: replays `oracle/diff/core_polyrings.json`
//! (`sympy.polys.ring_series`, `subresultants_qq_zz`, `modulargcd`, ...; see
//! `oracle/gen_diff_polyrings.py`).
//! `RSYMPY_POLYRINGS=<file>` replays another file of that script instead,
//! for which any number of vectors may be unported.

use std::collections::BTreeMap;
use std::panic::AssertUnwindSafe;

use rsympy_core::parsing::alike::alike;
use rsympy_core::parsing::{Obj, dispatch, instance};
use rsympy_core::polys::{domains, ring_series as rs};
use rsympy_core::{ErrorKind, catch, ctx, testing};
use serde_json::Value as Json;

/// The value of such a text.
fn read(j: &Json) -> Obj {
    testing::parse_object(j.as_str().expect("a text"))
}

const SERIES: &str = "sympy.polys.ring_series.";

/// `f(*args).as_expr()` for a function whose result is in a ring with its
/// generators in the order of a set.
fn as_expr(name: &str, args: &[Obj]) -> Obj {
    let small = |o: &Obj| match o {
        Obj::Int(n) => (n.as_i64().expect("small"), 1),
        Obj::Expr(e) => {
            let q = e.as_rational().expect("a number");
            let part = |n: &rsympy_num::Int| n.as_i64().expect("small");
            (part(q.numer()), part(q.denom()))
        }
        _ => panic!("a number"),
    };
    let p = if let (Obj::Expr(e), Obj::Expr(a)) = (&args[0], &args[1]) {
        rs::rs_series(e, a, small(&args[2]).0)
    } else {
        let poly = |o: &Obj| match o {
            Obj::Elem(e) => e.1.as_poly().clone(),
            _ => panic!("a polynomial"),
        };
        let (p, x) = (poly(&args[0]), poly(&args[args.len() - 2]));
        let i = x.ring.gens().iter().position(|g| *g == x);
        let x = &x.ring.symbols[i.expect("a generator")];
        let prec = small(&args[args.len() - 1]).0;
        match name {
            "rs_pow" => {
                let (a, b) = small(&args[1]);
                rs::rs_pow_rational(&p, a, b, x, prec)
            }
            _ => rs::function(name).expect("a function")(&p, x, prec),
        }
    };
    Obj::Expr(domains::poly_as_expr(&p, None))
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
    if let Some(name) = f.strip_prefix("as_expr ") {
        return as_expr(name, &args);
    }
    if let Some(name) = f.strip_prefix("rs_fun ") {
        args.insert(1, dispatch::object(&format!("{SERIES}{name}"), false));
        let f = dispatch::object(&format!("{SERIES}rs_fun"), false);
        return dispatch::call(&f, args, keywords);
    }
    match (f, f.strip_prefix('.')) {
        (_, Some(name)) => {
            let me = args.remove(0);
            dispatch::method(&me, name, args, keywords)
        }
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
fn polyrings() {
    const NOT_PORTED: usize = 16;
    let other = std::env::var_os("RSYMPY_POLYRINGS");
    let path = other.clone().map_or_else(
        || {
            let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
            root.join("../../oracle/diff/core_polyrings.json")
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
        if std::env::var_os("RSYMPY_DIFF_TRACE").is_some() {
            println!("#{i} {}", v["f"]);
        }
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
                match catch(|| testing::number_objects(&instance::encode(&o))) {
                    // (only its `as_expr()` is known)
                    Err(e) if e.kind == ErrorKind::NotPortedYet => {
                        let f = v["f"].as_str().expect("f");
                        *unported.entry(format!("{f}: {}", e.message)).or_default() += 1;
                        continue;
                    }
                    text => Json::String(text.unwrap_or_else(|e| e.message)),
                }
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
        "{missing} vectors are not ported, {NOT_PORTED} expected: update the number in diff_polyrings.rs if it went down"
    );
}
