//! Replays `oracle/diff/solvers_ode_core.json` (`oracle/gen_diff_ode_core.py`):
//! the code of this module and of `subscheck` against SymPy, with SymPy's own
//! answers for the functions that are not ported yet (see `recorded`).

use rsympy_num::HashMap;
use std::cell::Cell;
use std::collections::BTreeMap;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::Path;

use rsympy_core::error::{ErrorKind, catch};
use rsympy_core::expr::Expr;
use rsympy_core::order::order as big_o;
use rsympy_core::py::PyDict;
use rsympy_core::symbol::symbol;
use rsympy_core::{ctx, testing};
use serde_json::{Value as Json, json};

use super::sysode::{self, SystemSolution};
use super::*;
use crate::ode::subscheck::{Check, Residual, checkodesol, checksysodesol};
use crate::recorded::{self, Answer};

thread_local! {
    static EMPTY_SOLVER_MAP: Cell<bool> = const { Cell::new(false) };
}

/// Whether the vector was made with `solver_map` empty: `gen_diff_ode_core.py`
/// does that for the power series, so that nothing else classifies.
pub(super) fn solver_map_is_empty() -> bool {
    EMPTY_SOLVER_MAP.get()
}

fn kind(name: &str) -> ErrorKind {
    use ErrorKind::*;
    [
        TypeError,
        ValueError,
        ZeroDivisionError,
        NotImplementedError,
        AttributeError,
        IndexError,
        KeyError,
        RecursionError,
        PolynomialError,
        UnboundLocalError,
        AssertionError,
        PolificationFailed,
    ]
    .into_iter()
    .find(|k| format!("{k:?}") == name)
    .unwrap_or_else(|| panic!("add {name} to `kind`"))
}

fn answers(v: &Json) -> HashMap<String, Answer> {
    let row = |r: &Json| {
        let texts = r.as_array().expect("a row").iter();
        texts.map(|t| t.as_str().expect("text").into()).collect()
    };
    let answer = |a: &Json| match a.get("raised") {
        Some(name) => Answer::Raised(kind(name.as_str().expect("a name"))),
        None => Answer::Rows(
            a["rows"]
                .as_array()
                .expect("rows")
                .iter()
                .map(row)
                .collect(),
        ),
    };
    let table = v["answers"].as_object().expect("answers");
    table.iter().map(|(k, a)| (k.clone(), answer(a))).collect()
}

/// The items of a tagged list or tuple.
fn list(v: &Json) -> &[Json] {
    let items = v.get("list").or_else(|| v.get("tuple"));
    items.and_then(Json::as_array).expect("a list")
}

fn int(v: &Json) -> i64 {
    v["int"].as_str().expect("an int").parse().expect("an int")
}

fn expr(v: &Json) -> Expr {
    match v.get("expr") {
        Some(t) => testing::parse(t.as_str().expect("text")),
        None => Expr::integer(int(v)),
    }
}

fn exprs(v: &Json) -> Vec<Expr> {
    list(v).iter().map(expr).collect()
}

fn dict(v: &Json) -> Vec<(Expr, Expr)> {
    let items = v["dict"].as_array().expect("a dict");
    items
        .iter()
        .map(|kv| (expr(&kv[0]), expr(&kv[1])))
        .collect()
}

// The results, tagged as the generator tags them.

fn e(x: &Expr) -> Json {
    json!({"expr": testing::encode(x)})
}

fn es(v: &[Expr]) -> Json {
    json!({"list": v.iter().map(e).collect::<Vec<_>>()})
}

fn sols(v: &Sols) -> Json {
    match v {
        Sols::One(x) => e(x),
        Sols::Many(v) => es(v),
    }
}

fn residual(r: &Residual) -> Json {
    match r {
        Residual::PythonZero => json!({"int": "0"}),
        Residual::Expr(x) => e(x),
    }
}

fn check(c: &Check) -> Json {
    match c {
        Check::One(ok, r) => json!({"tuple": [{"bool": ok}, residual(r)]}),
        Check::Many(v) => json!({"list": v.iter().map(check).collect::<Vec<_>>()}),
    }
}

fn system(eqs: &[Expr], funcs: &[Expr]) -> Json {
    let mut m = sysode::classify_sysode(eqs, Some(funcs));
    let solution = match (m.is_linear, m.no_of_equation) {
        (true, 2) => SystemSolution::List(sysode::sysode_linear_2eq_order1(&mut m)),
        (false, 2) => sysode::sysode_nonlinear_2eq_order1(&mut m),
        (false, 3) => sysode::sysode_nonlinear_3eq_order1(&m),
        other => panic!("no solver for {other:?}"),
    };
    match solution {
        SystemSolution::List(v) => es(&v),
        SystemSolution::Set(mut v) => {
            v.sort_by_key(testing::encode);
            es(&v)
        }
        SystemSolution::Nested(v) => json!({"list": v.iter().map(sols).collect::<Vec<_>>()}),
    }
}

fn call(op: &str, a: &[Json]) -> Json {
    let x = symbol("x");
    let fx = testing::parse("Function('f')(Symbol('x'))");
    let text = |v: &Json| v["str"].as_str().expect("a str").to_string();
    let flag = |v: &Json| v["bool"].as_bool().expect("a bool");
    match op {
        "constantsimp" => e(&constantsimp(&expr(&a[0]), &exprs(&a[1]))),
        "constant_renumber" => e(&constant_renumber(&expr(&a[0]), None, None)),
        "homogeneous_order" => match homogeneous_order(&expr(&a[0]), &exprs(&a[1])) {
            Some(n) => e(&n),
            None => json!({"none": null}),
        },
        "series" => {
            let ics = dict(&a[2]);
            let options = DesolveOptions {
                ics: (!ics.is_empty()).then_some(ics),
                x0: expr(&a[3]),
                n: Some(int(&a[4])),
                ..DesolveOptions::default()
            };
            match dsolve_with(&expr(&a[0]), Some(&fx), &text(&a[1]), true, &options) {
                Dsolved::Sols(s) => sols(&s),
                Dsolved::All(_) => panic!("one hint was given"),
            }
        }
        "classify_ode" => {
            let options = DesolveOptions::default();
            let hints = classify(&expr(&a[0]), Some(&fx), false, true, &text(&a[1]), &options);
            let hints = hints.ordered_hints.iter().map(|h| json!({"str": h}));
            json!({"list": hints.collect::<Vec<_>>()})
        }
        "solve_ics" => {
            let solved = solve_ics(&exprs(&a[0]), &exprs(&a[1]), &exprs(&a[2]), &dict(&a[3]));
            let items = solved.iter().map(|(k, v)| json!([e(k), e(v)]));
            json!({"dict": items.collect::<Vec<_>>()})
        }
        "checkinfsol" => {
            let given: Vec<PyDict<Expr, Expr>> = list(&a[1])
                .iter()
                .map(|d| dict(d).into_iter().collect())
                .collect();
            let checked = checkinfsol(&expr(&a[0]), &given, Some(&fx), None);
            // (the route turns the zero of a success into SymPy's int)
            let items = checked.iter().map(|(ok, r)| {
                let left = if *ok { json!({"int": "0"}) } else { e(r) };
                json!({"tuple": [{"bool": ok}, left]})
            });
            json!({"list": items.collect::<Vec<_>>()})
        }
        "system" => system(&exprs(&a[0]), &exprs(&a[1])),
        "redundant" => {
            let given = exprs(&a[1]);
            es(&_remove_redundant_solutions(
                &expr(&a[0]),
                &given,
                int(&a[2]),
                &x,
            ))
        }
        "odesimp" => sols(&odesimp(
            &expr(&a[0]),
            &expr(&a[1]),
            &expr(&a[2]),
            &text(&a[3]),
        )),
        "simplicity" => {
            let n = ode_sol_simplicity(&Sols::One(expr(&a[0])), &fx, flag(&a[1]));
            json!({"int": n.min(1_000_000).to_string()})
        }
        "checkodesol" => {
            let (ode, sol) = (expr(&a[0]), expr(&a[1]));
            check(&checkodesol(&ode, &sol, Some(&fx), None, flag(&a[2])))
        }
        "checksysodesol" => {
            let (ok, left) = checksysodesol(&exprs(&a[0]), &exprs(&a[1]));
            let left: Vec<Json> = left.iter().map(residual).collect();
            json!({"tuple": [{"bool": ok}, {"list": left}]})
        }
        "order" => e(&big_o(&expr(&a[0]), std::slice::from_ref(&x))),
        "order_at_1" => {
            let at = vec![(x, Expr::integer(1))];
            e(&rsympy_core::order::order_at(&expr(&a[0]), at))
        }
        "order_sum" => {
            let o = big_o(&x.powi(3), &[]);
            e(&ops::add(&expr(&a[0]), &o))
        }
        "contains" => match rsympy_core::order::contains(&expr(&a[0]), &expr(&a[1])) {
            Some(b) => json!({"bool": b}),
            None => json!({"none": null}),
        },
        _ => panic!("no such op: {op}"),
    }
}

/// `v` with its Dummies numbered from 1 in the order of their indices, and
/// every expression re-encoded.
fn canonical(v: &Json) -> String {
    let text = v.to_string();
    let mut found = Vec::new();
    recorded::renumber(&text, |n| {
        found.push(n);
        n
    });
    found.sort_unstable();
    found.dedup();
    recorded::renumber(&text, |n| {
        1 + found.iter().position(|d| *d == n).expect("found") as u64
    })
}

#[test]
fn ode_core_against_sympy() {
    let path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../oracle/diff/solvers_ode_core.json");
    let text = std::fs::read_to_string(&path).expect("run oracle/gen_diff_ode_core.py");
    let vectors: Vec<Json> = serde_json::from_str(&text).expect("valid JSON");
    let only = std::env::var("RSYMPY_ODE_OP").ok();
    let mut passed: BTreeMap<String, usize> = BTreeMap::new();
    let mut unported: BTreeMap<String, usize> = BTreeMap::new();
    let mut failures = Vec::new();
    for (i, v) in vectors.iter().enumerate() {
        let op = v["op"].as_str().expect("an op");
        if only.as_ref().is_some_and(|o| o != op) {
            continue;
        }
        ctx::reset();
        recorded::set(Some(answers(v)));
        EMPTY_SOLVER_MAP.set(matches!(op, "series" | "classify_ode"));
        let args = v["args"].as_array().expect("args");
        let got = catch_unwind(AssertUnwindSafe(|| catch(|| call(op, args))));
        recorded::set(None);
        EMPTY_SOLVER_MAP.set(false);
        let got = match got {
            Ok(Ok(got)) => got,
            Ok(Err(err)) if err.kind == ErrorKind::NotPortedYet => {
                *unported
                    .entry(format!("{op}: {}", err.message))
                    .or_default() += 1;
                continue;
            }
            Ok(Err(err)) => json!({"error": format!("{:?}", err.kind), "says": err.message}),
            Err(panic) => {
                let text = panic.downcast_ref::<String>().cloned();
                json!({"panic": text.unwrap_or_default()})
            }
        };
        let want = &v["out"];
        let same = match want.get("error") {
            Some(name) => got.get("error") == Some(name),
            None => canonical(&got) == canonical(want),
        };
        if same {
            *passed.entry(op.to_string()).or_default() += 1;
        } else {
            let args = v["args"].to_string();
            failures.push(format!("#{i} {op} {args}\n  got  {got}\n  want {want}"));
        }
    }
    println!("passed: {passed:#?}\nnot ported: {unported:#?}");
    assert!(
        failures.is_empty(),
        "{} differ:\n{}",
        failures.len(),
        failures.join("\n")
    );
    let waiting: usize = unported.values().sum();
    assert!(
        only.is_some() || waiting == UNPORTED,
        "{waiting} wait for unported code"
    );
}

/// How many vectors reach unported code. A ratchet: lower it when porting
/// makes more of them pass.
const UNPORTED: usize = 0;
