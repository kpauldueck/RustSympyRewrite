//! Run one benchmark workload on rsympy (see oracle/bench/README.md).
//!
//!     cargo run --release -p rsympy --example bench -- WORKLOAD {cold|warm} [seconds]
//!
//! Prints one JSON object. The Python twin is oracle/bench/bench_sympy.py:
//! the two must do the same operations in the same order.

use std::cell::RefCell;
use std::time::{Duration, Instant};

use rsympy::core::basic::Pattern;
use rsympy::core::error::reraise;
use rsympy::core::matching::Repl;
use rsympy::core::parsing::pyrun::Session;
use rsympy::core::parsing::{Obj, STANDARD_TRANSFORMATIONS};
use rsympy::core::printing::{obj_from_py, str::sstr_obj};
use rsympy::core::py::PyDict;
use rsympy::core::symbol::{symbol, symbol_with, wild_with};
use rsympy::core::testing::class_by_name;
use rsympy::core::{add, ctx, functions, mul, ops};
use rsympy::raw::{
    ErrorKind, Expr, Fact, StrSettings, SympifyOptions, Transformation, catch, evalf, expand,
    latex, parse_expr_with, srepr, sstr, sympify_str_with,
};
use serde_json::{Value, json};

/// What a run computed, kept so that nothing is optimised away.
enum Out {
    Exprs(Vec<Expr>),
    Objs(Vec<Obj>),
    Text(Vec<String>),
    Facts(Vec<Option<bool>>),
    Matches(Vec<Option<Repl>>),
    /// Many expressions, of which only the last is shown.
    Kept(Vec<Expr>),
}

/// The timed operation and how many items it handles.
struct Prepared {
    run: Box<dyn Fn() -> Out>,
    items: usize,
    /// `match`'s Wilds.
    wilds: Vec<Expr>,
}

fn strings(v: &Value) -> Vec<String> {
    v.as_array()
        .into_iter()
        .flatten()
        .map(|s| s.as_str().expect("a string").to_string())
        .collect()
}

fn read(text: &str, locals: &PyDict<String, Obj>) -> Expr {
    let options = SympifyOptions {
        locals: Some(locals.clone()),
        ..SympifyOptions::default()
    };
    match sympify_str_with(text, options) {
        Obj::Expr(e) => e,
        o => panic!("{text:?} is not an expression: {o:?}"),
    }
}

/// Builds the inputs, as `prepare` in bench_sympy.py does.
fn prepare(w: &Value) -> Prepared {
    let op = w["op"].as_str().expect("op");
    let mut symbols = PyDict::new();
    for (name, facts) in w["symbols"].as_object().into_iter().flatten() {
        let facts: Vec<(Fact, bool)> = facts
            .as_object()
            .expect("facts")
            .iter()
            .map(|(k, v)| {
                (
                    Fact::from_name(k).expect("a fact"),
                    v.as_bool().expect("a bool"),
                )
            })
            .collect();
        symbols.insert(name.clone(), Obj::Expr(symbol_with(name, &facts)));
    }
    if op == "python" {
        let mut session = Session::default();
        session.import_all();
        let run = |s: &mut Session, code: &str| match s.run(code) {
            Ok((v, _)) => v,
            Err(e) => reraise(e),
        };
        for line in strings(&w["setup"]) {
            run(&mut session, &line);
        }
        let code = w["code"].as_str().expect("code").to_string();
        let session = RefCell::new(session);
        return Prepared {
            run: Box::new(move || {
                let v = run(&mut session.borrow_mut(), &code);
                Out::Objs(vec![v.expect("a value")])
            }),
            items: 1,
            wilds: Vec::new(),
        };
    }
    let (x, y) = (symbol("x"), symbol("y"));
    let texts = strings(&w["args"]);
    let n = w["n"].as_i64().unwrap_or(0);
    let count = texts.len();
    let int = |i: i64| Expr::integer(i);
    let done = |items: usize, run: Box<dyn Fn() -> Out>| Prepared {
        run,
        items,
        wilds: Vec::new(),
    };
    match op {
        "parse" => {
            let evaluate = w["evaluate"].as_bool().unwrap_or(true);
            return done(
                count,
                Box::new(move || {
                    let one = |t: &String| {
                        let options = SympifyOptions {
                            evaluate: Some(evaluate),
                            ..SympifyOptions::default()
                        };
                        sympify_str_with(t, options)
                    };
                    Out::Objs(texts.iter().map(one).collect())
                }),
            );
        }
        "parse_typed" => {
            let mut t = STANDARD_TRANSFORMATIONS.to_vec();
            t.push(Transformation::ImplicitMultiplicationApplication);
            t.push(Transformation::ConvertXor);
            return done(
                count,
                Box::new(move || {
                    let one = |s: &String| parse_expr_with(s, None, &t, None, true);
                    Out::Objs(texts.iter().map(one).collect())
                }),
            );
        }
        "sum_loop" => {
            return done(
                n as usize,
                Box::new(move || {
                    let mut s = int(0);
                    for i in 1..=n {
                        s = ops::add(&s, &ops::reflected::mul(&int(i), &ops::pow(&x, &int(i))));
                    }
                    Out::Exprs(vec![s])
                }),
            );
        }
        "sum_flat" => {
            return done(
                n as usize,
                Box::new(move || {
                    let term = |i| ops::reflected::mul(&int(i), &ops::pow(&x, &int(i)));
                    Out::Exprs(vec![add::add((1..=n).map(term).collect())])
                }),
            );
        }
        "product_loop" => {
            return done(
                n as usize,
                Box::new(move || {
                    let mut p = int(1);
                    for i in 1..=n {
                        p = ops::mul(&p, &ops::add(&x, &int(i)));
                    }
                    Out::Exprs(vec![p])
                }),
            );
        }
        "product_flat" => {
            return done(
                n as usize,
                Box::new(move || {
                    let factor = |i| ops::mul(&ops::add(&x, &int(i)), &ops::pow(&y, &int(i)));
                    Out::Exprs(vec![mul::mul((1..=n).map(factor).collect())])
                }),
            );
        }
        "keep" => {
            return done(
                n as usize,
                Box::new(move || {
                    let one =
                        |i| ops::add(&ops::pow(&x, &int(i)), &ops::reflected::mul(&int(i), &y));
                    Out::Kept((1..=n).map(one).collect())
                }),
            );
        }
        _ => {}
    }

    let mut args: Vec<Expr> = texts.iter().map(|t| read(t, &symbols)).collect();
    if w["setup"] == "expand" {
        args = args.iter().map(expand).collect();
    }
    match op {
        "expand" => done(
            count,
            Box::new(move || Out::Exprs(args.iter().map(expand).collect())),
        ),
        "power" => {
            let exponents: Vec<Expr> = strings(&w["exponents"])
                .iter()
                .map(|t| read(t, &symbols))
                .collect();
            done(
                count * exponents.len(),
                Box::new(move || {
                    let mut out = Vec::with_capacity(args.len() * exponents.len());
                    for b in &args {
                        out.extend(exponents.iter().map(|e| ops::pow(b, e)));
                    }
                    Out::Exprs(out)
                }),
            )
        }
        "subs" => {
            let old = read(w["old"].as_str().expect("old"), &symbols);
            let new = read(w["new"].as_str().expect("new"), &symbols);
            done(
                count,
                Box::new(move || Out::Exprs(args.iter().map(|e| e.subs(&old, &new)).collect())),
            )
        }
        "match" => {
            let exclude: Vec<Pattern> = strings(&w["exclude"])
                .iter()
                .map(|t| Pattern::Expr(read(t, &symbols)))
                .collect();
            let mut names = PyDict::new();
            let mut wilds = Vec::new();
            for name in strings(&w["wilds"]) {
                let v = wild_with(&name, exclude.clone(), Vec::new(), &[]);
                wilds.push(v.clone());
                names.insert(name, Obj::Expr(v));
            }
            let pattern = read(w["pattern"].as_str().expect("pattern"), &names);
            Prepared {
                run: Box::new(move || {
                    Out::Matches(args.iter().map(|e| e.match_(&pattern)).collect())
                }),
                items: count,
                wilds,
            }
        }
        "str" | "latex" | "srepr" => {
            let f: fn(&Expr) -> String = match op {
                "str" => sstr,
                "latex" => latex,
                _ => srepr,
            };
            done(
                count,
                Box::new(move || Out::Text(args.iter().map(f).collect())),
            )
        }
        "assume" => {
            let facts: Vec<Fact> = strings(&w["facts"])
                .iter()
                .map(|f| Fact::from_name(f).expect("a fact"))
                .collect();
            done(
                count * facts.len(),
                Box::new(move || {
                    let mut out = Vec::with_capacity(args.len() * facts.len());
                    for e in &args {
                        out.extend(facts.iter().map(|f| e.is(*f)));
                    }
                    Out::Facts(out)
                }),
            )
        }
        "evalf" => {
            let digits = w["digits"].as_i64().expect("digits");
            done(
                count,
                Box::new(move || Out::Exprs(args.iter().map(|e| evalf(e, digits)).collect())),
            )
        }
        "call" => {
            let functions: Vec<_> = strings(&w["functions"])
                .iter()
                .map(|f| class_by_name(f).expect("a class"))
                .collect();
            done(
                count * functions.len(),
                Box::new(move || {
                    let mut out = Vec::with_capacity(args.len() * functions.len());
                    for f in &functions {
                        out.extend(args.iter().map(|e| functions::call(*f, vec![e.clone()])));
                    }
                    Out::Exprs(out)
                }),
            )
        }
        other => panic!("unknown op {other:?}"),
    }
}

/// The result as the strings bench_sympy.py's `show` makes.
fn show(out: &Out, wilds: &[Expr]) -> Vec<String> {
    match out {
        Out::Exprs(v) => v.iter().map(sstr).collect(),
        Out::Objs(v) => v
            .iter()
            .map(|o| sstr_obj(&obj_from_py(o), StrSettings::default()))
            .collect(),
        Out::Text(v) => v.clone(),
        Out::Facts(v) => v
            .iter()
            .map(|f| match f {
                Some(true) => "True".to_string(),
                Some(false) => "False".to_string(),
                None => "None".to_string(),
            })
            .collect(),
        Out::Matches(v) => v
            .iter()
            .map(|m| match m {
                None => "None".to_string(),
                Some(m) => {
                    let pairs: Vec<String> = wilds
                        .iter()
                        .filter_map(|w| Some(format!("{}: {}", sstr(w), sstr(m.get(w)?))))
                        .collect();
                    pairs.join(", ")
                }
            })
            .collect(),
        Out::Kept(v) => vec![v.len().to_string(), sstr(v.last().expect("not empty"))],
    }
}

/// `ru_maxrss`: the most memory the process has held, in kB.
fn peak_kb() -> u64 {
    let status = std::fs::read_to_string("/proc/self/status").unwrap_or_default();
    status
        .lines()
        .find_map(|l| l.strip_prefix("VmHWM:"))
        .and_then(|l| l.trim().trim_end_matches(" kB").parse().ok())
        .unwrap_or(0)
}

fn measure(w: &Value, mode: &str, seconds: f64) -> Value {
    // What a first small call costs (tables, ...) is not the workload's.
    sstr(&read("x + 1", &PyDict::new()));
    let base_kb = peak_kb();

    let mut p = prepare(w);
    let output = show(&(p.run)(), &p.wilds);
    let mut samples: Vec<f64> = Vec::new();
    let deadline = Instant::now() + Duration::from_secs_f64(seconds);
    if mode == "cold" {
        // Every run: new input objects (untimed), so no assumption is known.
        while samples.len() < 5 || Instant::now() < deadline {
            ctx::reset();
            p = prepare(w);
            let t = Instant::now();
            let r = (p.run)();
            samples.push(t.elapsed().as_nanos() as f64);
            drop(r);
        }
    } else {
        // The same input objects, in batches of at least a millisecond.
        let time = |batch: u32| {
            let t = Instant::now();
            for _ in 0..batch {
                std::hint::black_box((p.run)());
            }
            t.elapsed().as_nanos() as f64
        };
        let mut batch = 1;
        while time(batch) < 1e6 {
            batch *= 2;
        }
        while samples.len() < 5 || Instant::now() < deadline {
            samples.push(time(batch) / f64::from(batch));
        }
    }
    samples.sort_by(f64::total_cmp);
    let m = samples.len();
    let median = (samples[(m - 1) / 2] + samples[m / 2]) / 2.0;
    json!({
        "name": w["name"], "mode": mode, "items": p.items, "samples": m,
        "median_ns": median, "min_ns": samples[0],
        "base_kb": base_kb, "peak_kb": peak_kb(), "output": output,
    })
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [name, mode, rest @ ..] = args.as_slice() else {
        eprintln!("usage: bench WORKLOAD {{cold|warm|once}} [seconds]");
        std::process::exit(2);
    };
    assert!(
        mode == "cold" || mode == "warm" || mode == "once",
        "mode must be cold, warm or once"
    );
    let seconds = rest.first().map_or(1.0, |s| s.parse().expect("seconds"));
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../oracle/bench/workloads.json"
    );
    let text = std::fs::read_to_string(path).expect("workloads.json");
    let doc: Value = serde_json::from_str(&text).expect("valid JSON");
    let w = doc["workloads"]
        .as_array()
        .expect("workloads")
        .iter()
        .find(|w| w["name"] == name.as_str())
        .unwrap_or_else(|| panic!("no workload {name:?}"));
    rsympy::raw::install();
    if mode == "once" {
        // For heap profilers: the setup, one run, and no clean-up, so that
        // what the run allocates is what the profile ends with.
        sstr(&read("x + 1", &PyDict::new()));
        let p = prepare(w);
        let r = std::hint::black_box((p.run)());
        std::mem::forget((p, r));
        std::process::exit(0);
    }
    let result = catch(|| measure(w, mode, seconds)).unwrap_or_else(|e| {
        let key = if e.kind == ErrorKind::NotPortedYet {
            "not_ported"
        } else {
            "error"
        };
        json!({"name": name, "mode": mode, key: e.to_string()})
    });
    println!("{result}");
}
