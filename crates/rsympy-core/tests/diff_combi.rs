//! Differential tests against SymPy: replays `oracle/diff/core_combi.json`
//! (number theory, discrete, crypto, combinatorics and liealgebras; see
//! `oracle/gen_diff_combi.py`). `RSYMPY_COMBI=<file>` replays another file
//! of that script instead, for which any number of vectors may be unported.

use std::collections::BTreeMap;
use std::panic::AssertUnwindSafe;

use rsympy_core::parsing::{Obj, dispatch, instance};
use rsympy_core::{ErrorKind, catch, ctx, testing};
use serde_json::Value as Json;

/// The text of an answer, as `Codec.text` in oracle/suite/codec.py writes it.
fn text(o: &Obj) -> String {
    match o {
        Obj::Expr(e) => testing::encode(e),
        o => instance::encode(o),
    }
}

/// The value of such a text.
fn read(j: &Json) -> Obj {
    testing::parse_object(j.as_str().expect("a text"))
}

fn perform(v: &Json) -> String {
    let f = v["f"].as_str().expect("f");
    let mut args: Vec<Obj> = v["a"].as_array().expect("a").iter().map(read).collect();
    if v.get("g").is_some() {
        let class = dispatch::object("sympy.combinatorics.fp_groups.FpGroup", true);
        let group = args.drain(..2).collect();
        args.insert(0, dispatch::call(&class, group, vec![]));
    }
    let keywords = v.get("k").and_then(Json::as_object);
    let keywords = keywords
        .into_iter()
        .flatten()
        .map(|(k, x)| (k.clone(), read(x)))
        .collect();
    let answer = match f.strip_prefix('.') {
        Some("__getattribute__") => {
            let Obj::Str(name) = &args[1] else {
                panic!("a name is due")
            };
            dispatch::attribute(&args[0], name)
        }
        Some(name) => {
            let me = args.remove(0);
            let sign = match name {
                "__mul__" => "*",
                "__truediv__" => "/",
                "__add__" => "+",
                "__sub__" => "-",
                "__pow__" => "**",
                "__xor__" => "^",
                "__eq__" => "==",
                "__lt__" => "<",
                "__le__" => "<=",
                "__gt__" => ">",
                "__ge__" => ">=",
                _ => "",
            };
            if name == "__call__" {
                dispatch::call(&me, args, keywords)
            } else if sign.is_empty() {
                dispatch::method(&me, name, args, keywords)
            } else {
                dispatch::binary(sign, &me, &args[0])
            }
        }
        None => {
            let class = f
                .rsplit('.')
                .next()
                .is_some_and(|n| n.starts_with(char::is_uppercase));
            dispatch::call(&dispatch::object(f, class), args, keywords)
        }
    };
    // (the script writes `list(r)` for a generator)
    let answer = match answer {
        Obj::Iter(_) => Obj::list(dispatch::iterate(&answer)),
        answer => answer,
    };
    let text = short_quantities(&text(&answer));
    number_dummies(&testing::number_objects(&text))
}

/// Units as `_Printer._generic` in oracle/suite/codec.py writes them,
/// `Quantity(name, abbrev, is_prefixed=True)`. The port writes them with all
/// their state, as the recordings of SymPy's tests do.
fn short_quantities(text: &str) -> String {
    const PATH: &str = "sympy.physics.units.quantities.Quantity";
    const KEYS: [(&str, &str); 5] = [
        (", '_latex_repr': ", "latex_repr"),
        (", '_unicode_repr': ", "pretty_unicode_repr"),
        (", '_ascii_repr': ", "pretty_ascii_repr"),
        (", '_mathml_repr': ", "mathml_presentation_repr"),
        (", '_is_prefixed': ", "is_prefixed"),
    ];
    let middle = format!(", '{PATH}', (");
    let mut out = String::new();
    let mut again = vec![];
    let mut rest = text;
    while let Some(i) = rest.find(&middle) {
        let start = rest[..i].rfind("New_(").expect("New_(n, class, ...)");
        out.push_str(&rest[..start]);
        let state = &rest[i + middle.len()..];
        let (args, mut state) = state.split_once(", ), {").expect("args, state");
        let mut short = format!("{PATH}({args}");
        for (k, (mark, key)) in KEYS.iter().enumerate() {
            state = state.split_once(mark).expect("every attribute").1;
            let end = KEYS.get(k + 1).map_or("})", |next| next.0);
            let value = &state[..state.find(end).expect("the end of the value")];
            if !["None", "False", "''"].contains(&value) {
                short.push_str(&format!(", {key}={value}"));
            }
        }
        short.push(')');
        out.push_str(&short);
        again.push((format!("Ref_({})", &rest[start + 5..i]), short));
        rest = state.split_once("})").expect("the end of the state").1;
    }
    out.push_str(rest);
    // (the same object once more)
    for (mark, short) in again {
        out = out.replace(&mark, &short);
    }
    out
}

/// Numbers the Dummies that a call made from 1000000 in the order they
/// appear, as `number_dummies` in oracle/suite/codec.py does.
fn number_dummies(text: &str) -> String {
    const KEY: &str = "dummy_index=";
    const NEW: usize = 1_000_000;
    let mut seen: Vec<usize> = vec![];
    let mut parts = text.split(KEY);
    let mut out = parts.next().unwrap_or_default().to_string();
    for part in parts {
        let digits = part.chars().take_while(char::is_ascii_digit).count();
        let mut n: usize = part[..digits].parse().unwrap_or(0);
        if n >= NEW {
            n = NEW + seen.iter().position(|x| *x == n).unwrap_or(seen.len());
            if n == NEW + seen.len() {
                seen.push(part[..digits].parse().expect("a number"));
            }
        }
        out.push_str(&format!("{KEY}{n}{}", &part[digits..]));
    }
    out
}

#[test]
fn combi() {
    replay("core_combi.json", 0);
}

/// The vectors of `oracle/gen_diff_units.py`: units and the small modules of
/// sympy.physics.
#[test]
fn physics_units() {
    if std::env::var_os("RSYMPY_COMBI").is_none() {
        replay("core_units.json", 0);
    }
}

/// Replays a file of oracle/diff, of which `not_ported` vectors reach
/// unported code.
fn replay(file: &str, not_ported: usize) {
    let other = std::env::var_os("RSYMPY_COMBI");
    let path = other.clone().map_or_else(
        || {
            let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
            root.join("../../oracle/diff").join(file)
        },
        Into::into,
    );
    let vectors = std::fs::read_to_string(&path).expect("the vectors");
    let vectors: Vec<Json> = serde_json::from_str(&vectors).expect("JSON");
    let hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let mut failures = Vec::new();
    let mut unported = BTreeMap::<String, usize>::new();
    for (i, v) in vectors.iter().enumerate() {
        ctx::reset();
        instance::forget();
        let got = match std::panic::catch_unwind(AssertUnwindSafe(|| catch(|| perform(v)))) {
            Ok(Ok(t)) => Json::String(t),
            Ok(Err(e)) if e.kind == ErrorKind::NotPortedYet => {
                let f = v["f"].as_str().expect("f");
                *unported.entry(format!("{f}: {}", e.message)).or_default() += 1;
                continue;
            }
            Ok(Err(e)) => serde_json::json!({"error": e.kind.python_name()}),
            Err(_) => Json::String("a Rust panic".to_string()),
        };
        let want = match &v["r"] {
            Json::String(t) => Json::String(testing::number_objects(t)),
            error => error.clone(),
        };
        if got != want {
            let clip = |j: &Json| j.to_string().chars().take(700).collect::<String>();
            failures.push(format!(
                "#{i} {}({}) {}\n    expected {}\n         got {}",
                v["f"],
                clip(&v["a"]),
                v.get("k").unwrap_or(&Json::Null),
                clip(&want),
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
    let shown = if std::env::var_os("RSYMPY_DIFF_ALL").is_some() {
        usize::MAX
    } else {
        20
    };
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
        other.is_some() || missing == not_ported,
        "{missing} vectors are not ported, {not_ported} expected: update the number in diff_combi.rs if it went down"
    );
}
