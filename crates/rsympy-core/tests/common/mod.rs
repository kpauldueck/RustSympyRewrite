//! Replays the oracle's differential vectors (`oracle/diff/core_*.json`,
//! written through `oracle/exprenc.py`; see docs/PORTING.md).
//!
//! A test file loads its area with [`run`] and maps each vector's `op` to
//! the rsympy call that SymPy made:
//!
//! ```ignore
//! common::run("numbers", |v| match v.op.as_str() {
//!     "add" => Value::Expr(ops::add(&v.expr(0), &v.expr(1))),
//!     _ => v.unknown_op(),
//! });
//! ```
//!
//! Each vector starts from `ctx::reset()`. A Python exception becomes
//! `Value::Error(class name)`; `NotPortedYet` is always a failure.

#![allow(dead_code)]

use std::panic::AssertUnwindSafe;
use std::path::Path;

use rsympy_core::{Expr, catch, ctx, testing};
use rsympy_num::Int;
use serde_json::Value as Json;

/// A decoded value from a vector (see `oracle/exprenc.py`).
#[derive(Clone, Debug, PartialEq)]
pub enum Value {
    Expr(Expr),
    Bool(bool),
    None,
    Int(Int),
    /// `repr(f)` of a Python float.
    Float(String),
    Str(String),
    Tuple(Vec<Value>),
    List(Vec<Value>),
    Dict(Vec<(Value, Value)>),
    /// The Python exception class raised.
    Error(String),
}

impl Value {
    /// `Some(b)`, `None` as Python's `True`/`False`/`None`.
    pub fn fuzzy(v: Option<bool>) -> Value {
        match v {
            Some(b) => Value::Bool(b),
            None => Value::None,
        }
    }
}

pub struct Vector {
    pub op: String,
    pub args: Vec<Value>,
    /// Extra settings the generator recorded (`vector(..., **params)`).
    pub params: Json,
    pub out: Json,
}

impl Vector {
    /// Argument `i` as an expression; a Python int becomes `Integer(i)`
    /// (what `_sympify` does with it).
    pub fn expr(&self, i: usize) -> Expr {
        match &self.args[i] {
            Value::Expr(e) => e.clone(),
            Value::Int(n) => Expr::integer(n.clone()),
            other => panic!(
                "argument {i} of {} is not an expression: {other:?}",
                self.op
            ),
        }
    }

    pub fn int(&self, i: usize) -> Int {
        match &self.args[i] {
            Value::Int(n) => n.clone(),
            other => panic!("argument {i} of {} is not an int: {other:?}", self.op),
        }
    }

    pub fn str(&self, i: usize) -> &str {
        match &self.args[i] {
            Value::Str(s) => s,
            other => panic!("argument {i} of {} is not a str: {other:?}", self.op),
        }
    }

    pub fn param_i64(&self, key: &str) -> i64 {
        self.params[key]
            .as_i64()
            .unwrap_or_else(|| panic!("vector {} has no integer param {key}", self.op))
    }

    pub fn param_str(&self, key: &str) -> &str {
        self.params[key]
            .as_str()
            .unwrap_or_else(|| panic!("vector {} has no string param {key}", self.op))
    }

    /// What SymPy answered, for a test that has its own idea of "equal".
    pub fn expected(&self) -> Value {
        decode(&self.out)
    }

    pub fn unknown_op(&self) -> Value {
        panic!("no Rust dispatch for op {:?}", self.op)
    }
}

fn decode(j: &Json) -> Value {
    let obj = j.as_object().expect("a tagged value");
    let (tag, v) = obj.iter().next().expect("one tag");
    match tag.as_str() {
        "expr" => Value::Expr(testing::parse(v.as_str().expect("expr text"))),
        "bool" => Value::Bool(v.as_bool().expect("bool")),
        "none" => Value::None,
        "int" => Value::Int(v.as_str().expect("int text").parse().expect("an int")),
        "float" => Value::Float(v.as_str().expect("float repr").to_string()),
        "str" => Value::Str(v.as_str().expect("str").to_string()),
        "tuple" => Value::Tuple(v.as_array().expect("list").iter().map(decode).collect()),
        "list" => Value::List(v.as_array().expect("list").iter().map(decode).collect()),
        "dict" => Value::Dict(
            v.as_array()
                .expect("pairs")
                .iter()
                .map(|kv| (decode(&kv[0]), decode(&kv[1])))
                .collect(),
        ),
        "error" => Value::Error(v.as_str().expect("exception name").to_string()),
        _ => panic!("unknown value tag {tag}"),
    }
}

/// Loads `oracle/diff/core_<area>.json`, or the file of that name in
/// `$RSYMPY_DIFF_DIR` (for throwaway comparisons outside the repository).
pub fn load(area: &str) -> Vec<Json> {
    load_field(area, "vectors")
}

fn load_field(area: &str, field: &str) -> Vec<Json> {
    let dir = std::env::var_os("RSYMPY_DIFF_DIR").map_or_else(
        || Path::new(env!("CARGO_MANIFEST_DIR")).join("../../oracle/diff"),
        std::path::PathBuf::from,
    );
    let path = dir.join(format!("core_{area}.json"));
    let text = std::fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("{}: {e}; run oracle/gen_diff_{area}.py", path.display()));
    let mut body: Json = serde_json::from_str(&text).expect("valid JSON");
    // `@name@` stands for a text that is often there (exprenc.write)
    if let Some(names) = body.get("names").and_then(Json::as_object) {
        let mut names: Vec<(String, String)> = names
            .iter()
            .map(|(k, v)| (format!("@{k}@"), v.as_str().expect("text").to_string()))
            .collect();
        for _ in 0..names.len() {
            let known = names.clone();
            for (_, v) in &mut names {
                known.iter().for_each(|(k, t)| *v = v.replace(k, t));
            }
        }
        fn expand(j: &mut Json, names: &[(String, String)]) {
            match j {
                Json::String(s) if s.contains('@') => {
                    names.iter().for_each(|(k, t)| *s = s.replace(k, t));
                }
                Json::Array(v) => v.iter_mut().for_each(|x| expand(x, names)),
                Json::Object(m) => m.values_mut().for_each(|x| expand(x, names)),
                _ => {}
            }
        }
        expand(&mut body["vectors"], &names);
    }
    // names that stand for long texts (oracle/areaenc.py)
    if let Some(short) = body["short"].as_object() {
        let (_, vectors) = text.split_once("\"vectors\":").expect("vectors");
        let mut vectors = vectors.trim_end().strip_suffix('}').expect("}").to_string();
        for (name, long) in short {
            vectors = vectors.replace(name, long.as_str().expect("a text"));
        }
        body["vectors"] = serde_json::from_str(&vectors).expect("valid JSON");
    }
    body[field].as_array().expect("a list").clone()
}

/// The answers `oracle/polyrec.py` recorded in `core_<area>.json`, for
/// `polyhooks::with_answers`.
pub fn load_answers(area: &str) -> std::rc::Rc<rsympy_core::polyhooks::Answers> {
    let text = |j: &Json| j.as_str().expect("text").to_string();
    let answers = load_field(area, "polys").into_iter().map(|j| {
        let out = j[2].as_array().expect("answers").iter().map(text).collect();
        ((text(&j[0]), text(&j[1])), out)
    });
    std::rc::Rc::new(answers.collect())
}

/// Replays every vector of `area` through `f` and fails listing the
/// vectors whose outcome differs from SymPy's, including any that reach
/// code not ported yet.
pub fn run(area: &str, f: impl Fn(&Vector) -> Value) {
    run_partial(area, 0, f);
}

/// Like [`run`], but at most `not_ported` vectors may reach unported code
/// (`NotPortedYet`). A wrong answer always fails. The count is a ratchet:
/// when it could be lower, a passing test says so (seen with `--nocapture`),
/// and whoever sees that lowers it. (It does not fail then, because vectors
/// often start to pass through another area's port.)
/// `RSYMPY_DIFF_UNPORTED=1` lists what the unported vectors wait for.
pub fn run_partial(area: &str, not_ported: usize, f: impl Fn(&Vector) -> Value) {
    // (the core calls the solvers by name)
    rsympy_solvers::install();
    let vectors = load(area);
    let mut failures = Vec::new();
    let mut unported = Vec::new();
    for (i, j) in vectors.iter().enumerate() {
        ctx::reset();
        let decoded = catch(|| {
            let args = j["args"]
                .as_array()
                .expect("args")
                .iter()
                .map(decode)
                .collect();
            let v = Vector {
                op: j["op"].as_str().expect("op").to_string(),
                args,
                params: j.get("params").cloned().unwrap_or(Json::Null),
                out: j["out"].clone(),
            };
            let expected = decode(&v.out);
            (v, expected)
        });
        let (v, expected) = match decoded {
            Ok(x) => x,
            // building an argument reads facts (is_commutative, ...)
            Err(e) if e.kind == rsympy_core::ErrorKind::NotPortedYet => {
                unported.push(format!("#{i} {}: not ported: {}", j["op"], e.message));
                continue;
            }
            Err(e) => {
                failures.push(format!("#{i}: cannot decode: {e}"));
                continue;
            }
        };
        let got = match std::panic::catch_unwind(AssertUnwindSafe(|| catch(|| f(&v)))) {
            Ok(Ok(got)) => got,
            Ok(Err(e)) if e.kind == rsympy_core::ErrorKind::NotPortedYet => {
                if std::env::var("RSYMPY_DIFF_UNPORTED").is_ok_and(|v| v == "all") {
                    println!("unported {:?}: {}", v.args, e.message);
                }
                unported.push(format!("#{i} {}: not ported: {}", v.op, e.message));
                continue;
            }
            Ok(Err(e)) => Value::Error(e.kind.python_name().to_string()),
            Err(payload) => {
                let msg = payload
                    .downcast_ref::<String>()
                    .map(String::as_str)
                    .or_else(|| payload.downcast_ref::<&str>().copied())
                    .unwrap_or("?");
                failures.push(format!("#{i} {}({:?}): Rust panic: {msg}", v.op, v.args));
                continue;
            }
        };
        if got != expected {
            failures.push(format!(
                "#{i} {}({:?}):\n    expected {expected:?}\n         got {got:?}",
                v.op, v.args
            ));
        }
    }
    if std::env::var_os("RSYMPY_DIFF_UNPORTED").is_some() {
        let mut reasons = std::collections::BTreeMap::<&str, usize>::new();
        for u in &unported {
            let reason = u.split_once("not ported: ").map_or(u.as_str(), |(_, r)| r);
            *reasons.entry(reason).or_default() += 1;
        }
        let mut reasons: Vec<_> = reasons.into_iter().collect();
        reasons.sort_by_key(|&(_, n)| std::cmp::Reverse(n));
        for (reason, n) in reasons {
            println!("{n:6} {reason}");
        }
    }
    if unported.len() > not_ported {
        failures.extend(unported.iter().cloned());
        failures.push(format!(
            "expected at most {not_ported} vectors to reach unported code, but {} did",
            unported.len()
        ));
    }
    if !failures.is_empty() {
        // RSYMPY_DIFF_ALL=1 lists every failure instead of the first 30.
        let limit = if std::env::var_os("RSYMPY_DIFF_ALL").is_some() {
            usize::MAX
        } else {
            30
        };
        let mut by_kind: Vec<(String, usize)> = Vec::new();
        for f in &failures {
            let kind = f.split(['(', ':']).next().unwrap_or("").trim().to_string();
            let kind = kind
                .split_once(' ')
                .map_or(kind.clone(), |(_, op)| op.to_string());
            match by_kind.iter_mut().find(|(k, _)| *k == kind) {
                Some((_, n)) => *n += 1,
                None => by_kind.push((kind, 1)),
            }
        }
        let summary: Vec<_> = by_kind.iter().map(|(k, n)| format!("{k}: {n}")).collect();
        let shown: Vec<_> = failures.iter().take(limit).cloned().collect();
        panic!(
            "{} of {} vectors in core_{area}.json differ from SymPy ({}):\n{}",
            failures.len(),
            vectors.len(),
            summary.join(", "),
            shown.join("\n")
        );
    }
    if unported.len() < not_ported {
        eprintln!(
            "core_{area}.json: lower the count of unported vectors to {}",
            unported.len()
        );
    }
    eprintln!(
        "core_{area}.json: {} of {} vectors match SymPy, {} not ported yet",
        vectors.len() - unported.len(),
        vectors.len(),
        unported.len()
    );
}
