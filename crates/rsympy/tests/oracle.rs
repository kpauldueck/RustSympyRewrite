//! Conformance against SymPy.
//!
//! Loads the golden cases in `oracle/cases/*.json` (written by
//! `oracle/gen_cases.py`), runs each one through rsympy, and reports a score
//! per topic. Run with `cargo test -p rsympy --test oracle -- --nocapture` to
//! see the table; with `RSYMPY_ORACLE_UNSUPPORTED=1` it also lists every case
//! that isn't answered yet and what it waits for.
//!
//! rsympy copies SymPy 1:1, so every case's expected answer is what SymPy
//! itself returned: its `str()`, its `latex()` where the case records one, or
//! the exception it raised.
//!
//! The test fails when:
//! - a case gives a wrong answer and is not listed in `oracle/divergences.json`,
//! - a `divergences.json` entry is malformed, names no case, or names a case
//!   that now passes (delete the entry), or
//! - a topic passes fewer cases than recorded in `oracle/baseline.json`.
//!
//! `divergences.json` maps a case id to `{"category", "reason"}`. The
//! category is `bug` (rsympy is wrong; fix it), `unstable` (SymPy's own
//! answer depends on hash order or call history, so there is no single
//! answer to copy) or `unportable` (the behaviour can't exist outside
//! Python, e.g. `parse_expr` evaluating arbitrary Python code).
//!
//! `baseline.json` maps topic -> passing count. When a topic improves, raise
//! its number so it can't silently regress. Lowering a baseline or adding a
//! divergence needs a human reviewer (docs/PLAN.md).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use rsympy::core::ctx;
use rsympy::core::parsing::{self, Obj as PyObj};
use rsympy::core::printing::{Obj, obj_from_py};
use rsympy::core::py::PyDict;
use rsympy::core::symbol::symbol_with;
use rsympy::num::Int;
use rsympy::raw::{
    ErrorKind, Expr, Fact, LatexSettings, StrSettings, SympifyOptions, SympyResult, Transformation,
    catch, diff, evalf, expand, expand_log, expand_trig, fraction, latex_obj, logcombine,
    parse_expr_with, sstr, sstr_obj, sympify_str_with,
};
use serde_json::Value;

const CATEGORIES: [&str; 3] = ["bug", "unstable", "unportable"];

/// Outcome of running one case.
enum Outcome {
    Pass,
    Fail(String),
    /// The operation isn't implemented yet: what is missing.
    Unsupported(String),
}

/// What rsympy did with a case's input.
type Answer = SympyResult<Obj>;

/// Runs `op` on `args`: the answer, the exception raised, or `None` if the
/// operation isn't implemented yet. An operation that is implemented but
/// reaches an unported path raises `NotPortedYet`, which also counts as
/// not implemented yet.
///
/// `case` gives access to `options` and `assumptions`. Every new rsympy
/// feature gets wired in here.
fn dispatch(op: &str, args: &[&str], case: &Value) -> Option<Answer> {
    let locals = Locals::new(case);
    let e = |i: usize| locals.expr(args[i]);
    let ex = |e: Expr| Obj::Expr(e);
    // An operation that is a class of SymPy's namespace.
    let class = |name: &str| {
        let args = args.iter().map(|a| locals.arg(a)).collect();
        obj_from_py(&parsing::call_global(name, args, vec![]))
    };
    let run: &dyn Fn() -> Obj = match (op, args.len()) {
        // ------------------------------------------------ reading text
        ("sympify", 1) => &|| obj_from_py(&sympify_str_with(args[0], sympify_options(case))),
        ("parse_expr", 1) => {
            let options = &case["options"];
            if options.get("local_dict").is_some() {
                return None; // sympy.physics.units (Tier 7)
            }
            &|| {
                let t: Vec<Transformation> = options["transformations"]
                    .as_array()
                    .expect("transformations")
                    .iter()
                    .map(|n| transformation(n.as_str().expect("a name")))
                    .collect();
                obj_from_py(&parse_expr_with(args[0], None, &t, None, true))
            }
        }
        // ------------------------------------------------ printing
        ("latex", 1) => &|| {
            let settings = LatexSettings {
                ln_notation: case["options"]["ln_notation"].as_bool().unwrap_or(false),
                ..LatexSettings::default()
            };
            Obj::Str(latex_obj(&obj_from_py(&locals.sympify(args[0])), settings))
        },
        // ------------------------------------------------ numbers
        ("gcd", 2) => &|| ex(integer_op(&e(0), &e(1), Int::gcd)),
        ("lcm", 2) => &|| ex(integer_op(&e(0), &e(1), Int::lcm)),
        ("factorint", 1) => &|| class("factorint"),
        ("evalf" | "N", 2) => &|| {
            let n = e(1).as_int().and_then(Int::as_i64).expect("n digits");
            ex(evalf(&e(0), n))
        },
        ("binomial", 2) => &|| class("binomial"),
        ("ff", 2) => &|| class("ff"),
        // ------------------------------------------------ expressions
        ("expand", 1) => &|| ex(expand(&e(0))),
        ("expand_trig", 1) => &|| ex(expand_trig(&e(0), true)),
        ("expand_log", 1) => &|| ex(expand_log(&e(0), true, force(case), false)),
        ("logcombine", 1) => &|| ex(logcombine(&e(0), force(case))),
        ("fraction", 1) => &|| {
            let (n, d) = fraction(&e(0), false);
            Obj::Tuple(vec![ex(n), ex(d)])
        },
        ("diff", 2..) => &|| {
            let variables: Vec<_> = (1..args.len()).map(e).collect();
            ex(diff(&e(0), &variables))
        },
        ("subs", 3) => &|| ex(e(0).subs(&e(1), &e(2))),
        ("sqrt", 1) => &|| class("sqrt"),
        ("free_symbols", 1) => &|| {
            // sorted(e.free_symbols, key=str)
            let mut v = e(0).free_symbols();
            v.sort_by_key(sstr);
            Obj::List(v.into_iter().map(Obj::Expr).collect())
        },
        // ------------------------------------------------ sets
        ("union", 2) => &|| class("Union"),
        ("intersection", 2) if case["id"].as_str()?.starts_with("toolkit") => {
            &|| class("Intersection")
        }
        ("complement", 2) => &|| class("Complement"),
        _ => return None,
    };
    Some(catch(run))
}

/// The case's options as `sympify`'s keyword arguments.
fn sympify_options(case: &Value) -> SympifyOptions {
    let mut options = SympifyOptions::default();
    for (k, v) in case["options"].as_object().into_iter().flatten() {
        match k.as_str() {
            "evaluate" => options.evaluate = v.as_bool(),
            other => panic!("unknown sympify option {other}"),
        }
    }
    options
}

fn force(case: &Value) -> bool {
    case["options"]["force"].as_bool().unwrap_or(false)
}

fn transformation(name: &str) -> Transformation {
    match name {
        "lambda_notation" => Transformation::LambdaNotation,
        "auto_symbol" => Transformation::AutoSymbol,
        "repeated_decimals" => Transformation::RepeatedDecimals,
        "auto_number" => Transformation::AutoNumber,
        "factorial_notation" => Transformation::FactorialNotation,
        "implicit_multiplication_application" => Transformation::ImplicitMultiplicationApplication,
        "implicit_multiplication" => Transformation::ImplicitMultiplication,
        "convert_xor" => Transformation::ConvertXor,
        other => panic!("unknown transformation {other}"),
    }
}

/// `gcd` or `lcm` of two Integers; other arguments need polys.
fn integer_op(a: &Expr, b: &Expr, f: fn(&Int, &Int) -> Int) -> Expr {
    match (a.as_int(), b.as_int()) {
        (Some(a), Some(b)) => Expr::integer(f(a, b)),
        _ => rsympy::core::error::not_ported("gcd and lcm of expressions (sympy.polys)"),
    }
}

/// How a case's args, written in SymPy syntax, are read: `sympify` with
/// the case's symbols, whose assumptions a string cannot carry, as locals.
struct Locals(PyDict<String, PyObj>);

impl Locals {
    fn new(case: &Value) -> Locals {
        let mut d = PyDict::new();
        for (name, facts) in case["assumptions"].as_object().into_iter().flatten() {
            let facts: Vec<(Fact, bool)> = facts
                .as_object()
                .expect("facts")
                .iter()
                .map(|(k, v)| {
                    let fact = Fact::from_name(k).unwrap_or_else(|| panic!("no fact {k}"));
                    (fact, v.as_bool().expect("a bool"))
                })
                .collect();
            d.insert(name.clone(), PyObj::Expr(symbol_with(name, &facts)));
        }
        Locals(d)
    }

    fn sympify(&self, text: &str) -> PyObj {
        let options = SympifyOptions {
            locals: Some(self.0.clone()),
            ..SympifyOptions::default()
        };
        sympify_str_with(text, options)
    }

    fn expr(&self, text: &str) -> Expr {
        match self.sympify(text) {
            PyObj::Expr(e) => e,
            other => panic!("the argument {text:?} is not an expression: {other:?}"),
        }
    }

    /// An argument that may be a FiniteSet, which prints like (and so reads
    /// back as) a Python set.
    fn arg(&self, text: &str) -> PyObj {
        match self.sympify(text) {
            PyObj::Set(items) => parsing::call_global("FiniteSet", items.to_vec(), vec![]),
            o => o,
        }
    }
}

fn run_case(case: &Value) -> Outcome {
    let op = case["op"].as_str().expect("case.op");
    let args: Vec<&str> = case["args"]
        .as_array()
        .expect("case.args")
        .iter()
        .map(|a| a.as_str().expect("case.args[i]"))
        .collect();
    let expected = case["expected"].as_str().expect("case.expected");
    let Some(answer) = dispatch(op, &args, case) else {
        return Outcome::Unsupported(format!("{op} is not wired in"));
    };
    // rsympy copies SymPy 1:1: the printed answer must match exactly, or the
    // same exception class must be raised.
    let compare = case["compare"].as_str().expect("case.compare");
    let answer = match answer.and_then(|a| printed(&a, case)) {
        Err(e) if e.kind == ErrorKind::NotPortedYet => return Outcome::Unsupported(e.message),
        Err(e) => Err(e.kind.python_name()),
        Ok(v) => Ok(v),
    };
    match (compare, answer) {
        ("error", Err(class)) if class == expected => Outcome::Pass,
        ("error", Ok((got, _))) => {
            Outcome::Fail(format!("returned {got}, SymPy raises {expected}"))
        }
        ("error" | "exact", Err(class)) => Outcome::Fail(format!("raised {class}")),
        ("exact", Ok((got, _))) if got != expected => Outcome::Fail(got),
        ("exact", Ok((_, tex))) if tex.as_deref() != case["expected_latex"].as_str() => {
            Outcome::Fail(format!("the right str(), but latex() {tex:?}"))
        }
        ("exact", Ok(_)) => Outcome::Pass,
        (other, _) => panic!("unknown compare mode {other:?}"),
    }
}

/// `sstr(answer)`, and `latex(answer)` if the case records it.
fn printed(answer: &Obj, case: &Value) -> SympyResult<(String, Option<String>)> {
    catch(|| {
        let text = match answer {
            // `caselib._text` leaves a str alone.
            Obj::Str(s) => s.clone(),
            o => sstr_obj(o, StrSettings::default()),
        };
        let tex = case
            .get("expected_latex")
            .map(|_| latex_obj(answer, LatexSettings::default()));
        (text, tex)
    })
}

fn oracle_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../oracle")
}

fn read_json(path: &Path) -> Value {
    let text = fs::read_to_string(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    serde_json::from_str(&text).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
}

/// Checks every divergence entry's shape; returns the problems found.
fn check_divergences(divergences: &Value, ids: &BTreeSet<String>) -> Vec<String> {
    let mut problems = Vec::new();
    let Some(entries) = divergences.as_object() else {
        return vec!["divergences.json must be an object".into()];
    };
    for (id, entry) in entries {
        let category = entry["category"].as_str().unwrap_or_default();
        if !CATEGORIES.contains(&category) {
            problems.push(format!(
                "divergence {id}: category must be one of {CATEGORIES:?}"
            ));
        }
        if entry["reason"].as_str().is_none_or(|r| r.trim().is_empty()) {
            problems.push(format!("divergence {id}: needs a reason"));
        }
        if !ids.contains(id) {
            problems.push(format!("divergence {id}: no such case"));
        }
    }
    problems
}

#[test]
fn sympy_conformance() {
    let dir = oracle_dir();
    let baseline = read_json(&dir.join("baseline.json"));
    let divergences = read_json(&dir.join("divergences.json"));

    let mut files: Vec<PathBuf> = fs::read_dir(dir.join("cases"))
        .expect("oracle/cases")
        .map(|e| e.expect("dir entry").path())
        .filter(|p| p.extension().is_some_and(|x| x == "json"))
        .collect();
    files.sort();
    assert!(
        !files.is_empty(),
        "no golden cases; run oracle/gen_cases.py"
    );
    let docs: Vec<Value> = files.iter().map(|f| read_json(f)).collect();

    let ids: BTreeSet<String> = docs
        .iter()
        .flat_map(|d| d["cases"].as_array().expect("cases"))
        .map(|c| c["id"].as_str().expect("case.id").to_owned())
        .collect();
    let mut problems = check_divergences(&divergences, &ids);

    // topic -> (passed, total)
    let show_unsupported = std::env::var_os("RSYMPY_ORACLE_UNSUPPORTED").is_some();
    let mut unsupported = Vec::new();
    let mut scores: BTreeMap<String, (usize, usize)> = BTreeMap::new();
    for doc in &docs {
        let topic = doc["topic"].as_str().expect("topic");
        let cases = doc["cases"].as_array().expect("cases");
        let mut passed = 0;
        // SymPy's global state (caches, random streams) as the generator
        // resets it before each topic (`fresh_state` in oracle/gen_cases.py).
        ctx::reset();
        for case in cases {
            let id = case["id"].as_str().expect("case.id");
            let excused = divergences.get(id).is_some();
            match run_case(case) {
                Outcome::Pass if excused => problems.push(format!(
                    "{id} passes now; delete its divergences.json entry"
                )),
                Outcome::Pass => passed += 1,
                Outcome::Unsupported(why) => {
                    if show_unsupported {
                        unsupported.push(format!("{id}: {why}"));
                    }
                }
                Outcome::Fail(_) if excused => {}
                Outcome::Fail(got) => problems.push(format!(
                    "{id}: {}({}) gave {got:?}, expected {:?}",
                    case["op"].as_str().unwrap_or_default(),
                    case["args"],
                    case["expected"].as_str().unwrap_or_default(),
                )),
            }
        }
        scores.insert(topic.to_owned(), (passed, cases.len()));
    }

    for line in &unsupported {
        println!("{line}");
    }
    println!("\n{:<16} {:>6} {:>6}", "topic", "pass", "total");
    let (mut all_pass, mut all_total) = (0, 0);
    for (topic, &(pass, total)) in &scores {
        println!("{topic:<16} {pass:>6} {total:>6}");
        all_pass += pass;
        all_total += total;
        let floor = baseline[topic.as_str()].as_u64().unwrap_or(0) as usize;
        if pass < floor {
            problems.push(format!("{topic}: {pass} passing, baseline is {floor}"));
        } else if pass > floor {
            println!("  note: {topic} beats baseline ({floor}); raise it in oracle/baseline.json");
        }
    }
    println!("{:<16} {all_pass:>6} {all_total:>6}", "all");

    assert!(
        problems.is_empty(),
        "conformance problems:\n{}",
        problems.join("\n")
    );
}
