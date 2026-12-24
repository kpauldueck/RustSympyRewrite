//! Differential tests against SymPy: replays `oracle/diff/core_agca.json`
//! (`sympy.polys.agca`, the old polynomial rings, `DMF` and what goes with
//! them), small programs whose every statement is compared; see
//! `oracle/gen_diff_agca.py`; and `core_algnum.json`, programs of the same
//! kind. `RSYMPY_AGCA=<file>` replays another file of
//! that script instead, for which any number of statements may be unported.

use std::collections::BTreeMap;
use std::panic::AssertUnwindSafe;

use rsympy_core::parsing::alike::alike;
use rsympy_core::parsing::eval::{compile_eval_str, eval_expr, type_name};
use rsympy_core::parsing::namespace::Namespace;
use rsympy_core::parsing::{Obj, dispatch, instance};
use rsympy_core::{ErrorKind, SympyError, catch, ctx, testing};
use serde_json::{Value as Json, json};

/// `NAMES` of the script.
fn names() -> Namespace {
    let mut ns = Namespace::new();
    for (name, target) in [
        ("homomorphism", "agca.homomorphisms.homomorphism"),
        ("FiniteExtension", "agca.extensions.FiniteExtension"),
        ("DMP", "polyclasses.DMP"),
        ("DMF", "polyclasses.DMF"),
        ("DomainMatrix", "matrices.domainmatrix.DomainMatrix"),
        ("dom_eigenvects", "matrices.eigen.dom_eigenvects"),
        (
            "dom_eigenvects_to_sympy",
            "matrices.eigen.dom_eigenvects_to_sympy",
        ),
        ("FreeModule", "agca.modules.FreeModule"),
        ("FreeModulePolyRing", "agca.modules.FreeModulePolyRing"),
        (
            "minimal_polynomial",
            "numberfields.minpoly.minimal_polynomial",
        ),
        ("galois_group", "numberfields.galoisgroups.galois_group"),
        (
            "tschirnhausen_transformation",
            "numberfields.galoisgroups.tschirnhausen_transformation",
        ),
        (
            "field_isomorphism",
            "numberfields.subfield.field_isomorphism",
        ),
        (
            "primitive_element",
            "numberfields.subfield.primitive_element",
        ),
        ("to_number_field", "numberfields.subfield.to_number_field"),
        (
            "is_isomorphism_possible",
            "numberfields.subfield.is_isomorphism_possible",
        ),
        ("PowerBasis", "numberfields.modules.PowerBasis"),
        (
            "ModuleEndomorphism",
            "numberfields.modules.ModuleEndomorphism",
        ),
        (
            "InnerEndomorphism",
            "numberfields.modules.InnerEndomorphism",
        ),
        ("PolyMatrix", "polymatrix.MutablePolyDenseMatrix"),
    ] {
        let class = name.starts_with(char::is_uppercase) && name != "FiniteExtension";
        let o = dispatch::object(&format!("sympy.polys.{target}"), class);
        ns.local_set(name, o);
    }
    for (name, target) in [("srepr", "repr.srepr"), ("latex", "latex.latex")] {
        let o = dispatch::object(&format!("sympy.printing.{target}"), false);
        ns.local_set(name, o);
    }
    for name in ["x", "y", "z", "t"] {
        ns.local_set(
            name,
            Obj::Expr(testing::parse(&format!("Symbol('{name}')"))),
        );
    }
    ns
}

/// Whether `r` is what the script writes for `o`.
fn matches(r: &Json, o: &Obj) -> bool {
    if let Some(items) = r.get("l").and_then(Json::as_array) {
        let own = match o {
            Obj::List(v) => v.borrow().clone(),
            Obj::Tuple(v) => v.to_vec(),
            _ => return false,
        };
        return items.len() == own.len() && items.iter().zip(&own).all(|(r, o)| matches(r, o));
    }
    if let Some(text) = r.get("s").and_then(Json::as_str) {
        return class_and_repr(o).is_some_and(|t| t == text);
    }
    match r.get("t").and_then(Json::as_str) {
        Some(text) => {
            instance::forget();
            match o {
                // (a mutable matrix is no expression)
                Obj::Matrix(_) => instance::encode(o) == text,
                o => {
                    let own = testing::number_objects(&instance::encode(o));
                    // (the text leaves out what the numbers also compare)
                    if text.contains("AlgebraicNumber(") && renumbered(&own, None) == text {
                        return true;
                    }
                    instance::forget();
                    alike(&testing::parse_object(&renumbered(text, Some(&own))), o)
                }
            }
        }
        None => false,
    }
}

/// `text` with the indices of its Dummies counted from 0, or with those that
/// the Dummies of `other` have, in the order in which they come.
fn renumbered(text: &str, other: Option<&str>) -> String {
    const KEY: &str = "dummy_index=";
    fn index(part: &str) -> (&str, &str) {
        let end = part.find(|c: char| !c.is_ascii_digit());
        part.split_at(end.unwrap_or(part.len()))
    }
    fn place<'a>(known: &mut Vec<&'a str>, index: &'a str) -> usize {
        known.iter().position(|k| *k == index).unwrap_or_else(|| {
            known.push(index);
            known.len() - 1
        })
    }
    let mut theirs: Vec<&str> = vec![];
    for part in other.unwrap_or_default().split(KEY).skip(1) {
        place(&mut theirs, index(part).0);
    }
    let mut parts = text.split(KEY);
    let mut out = parts.next().unwrap_or_default().to_string();
    let mut known: Vec<&str> = vec![];
    for part in parts {
        let (index, rest) = index(part);
        let at = place(&mut known, index);
        let index = match theirs.get(at) {
            Some(index) => (*index).to_string(),
            None => at.to_string(),
        };
        out.push_str(&format!("{KEY}{index}{rest}"));
    }
    out
}

fn class_and_repr(o: &Obj) -> Option<String> {
    let Obj::Py(p) = o else { return None };
    let class = p.class().rsplit('.').next()?.to_string();
    let repr = dispatch::object("builtins.repr", false);
    match dispatch::call(&repr, vec![o.clone()], vec![]) {
        Obj::Str(s) => Some(format!("{class}: {s}")),
        _ => None,
    }
}

fn shown(o: &Obj, wanted: &Json) -> String {
    let text = || testing::number_objects(&instance::encode(o));
    let repr = || class_and_repr(o).filter(|_| wanted.get("t").is_none());
    catch(|| repr().unwrap_or_else(text))
        .unwrap_or_else(|e| format!("{} ({})", type_name(o), e.message))
}

fn run<T>(f: impl FnOnce() -> T) -> Result<T, SympyError> {
    std::panic::catch_unwind(AssertUnwindSafe(|| catch(f))).unwrap_or_else(|_| {
        Err(SympyError {
            kind: ErrorKind::AssertionError,
            message: "a Rust panic".to_string(),
        })
    })
}

#[test]
fn agca() {
    replay("core_agca.json", "RSYMPY_AGCA", 38);
}

/// Algebraic numbers and fields, Galois groups, endomorphisms of modules and
/// polynomial matrices: `oracle/gen_diff_algnum.py`.
#[test]
fn algnum() {
    replay("core_algnum.json", "RSYMPY_ALGNUM", 102);
}

/// Replays `oracle/diff/<file>`, or the file that `variable` names. Exactly
/// `expected` statements are not ported.
fn replay(file: &str, variable: &str, expected: usize) {
    let other = std::env::var_os(variable);
    let path = other.clone().map_or_else(
        || {
            let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
            root.join("../../oracle/diff").join(file)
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
    let mut compared = 0;
    for (i, v) in vectors.iter().enumerate() {
        ctx::reset();
        instance::forget();
        let mut ns = names();
        // names that have no value here because something is not ported
        let mut missing: Vec<&str> = vec![];
        let lines = v["p"].as_array().expect("p").iter();
        let lines: Vec<&str> = lines.map(|l| l.as_str().expect("a line")).collect();
        for (line, r) in lines.iter().zip(v["r"].as_array().expect("r")) {
            let (name, code) = match line.split_once(" = ") {
                Some((name, code)) if name.chars().all(char::is_alphanumeric) => (Some(name), code),
                _ => (None, *line),
            };
            let words = |c: &str| {
                let mut w = c.split(|c: char| !c.is_alphanumeric() && c != '_');
                w.any(|w| missing.contains(&w))
            };
            if words(code) {
                missing.extend(name);
                continue;
            }
            compared += 1;
            let mut wrong = |got: String| {
                let most = if all { usize::MAX } else { 500 };
                let clip = |t: String| t.chars().take(most).collect::<String>();
                let head = lines[..lines.len().min(7)].join("; ");
                let expected = clip(r.to_string());
                failures.push(format!(
                    "#{i} {line}\n    in {head}\n    expected {expected}\n         got {}",
                    clip(got)
                ));
            };
            match run(|| eval_expr(&compile_eval_str(code), &mut ns)) {
                Ok(o) => {
                    match run(|| r.is_null() || matches(r, &o)) {
                        Ok(true) => {}
                        Err(e) if e.kind == ErrorKind::NotPortedYet => {
                            *unported.entry(e.message).or_default() += 1;
                        }
                        _ => wrong(shown(&o, r)),
                    }
                    if let Some(name) = name {
                        ns.local_set(name, o);
                    }
                }
                Err(e) if e.kind == ErrorKind::NotPortedYet => {
                    *unported.entry(e.message).or_default() += 1;
                    missing.extend(name);
                }
                Err(e) if json!({"error": e.kind.python_name()}) == *r => {}
                Err(e) => {
                    wrong(format!("{} {}", e.kind.python_name(), e.message));
                    missing.extend(name);
                }
            }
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
        "{} of {compared} statements differ:\n{}",
        failures.len(),
        failures
            .iter()
            .take(shown)
            .cloned()
            .collect::<Vec<_>>()
            .join("\n")
    );
    println!("{compared} statements, {missing} not ported");
    assert!(
        other.is_some() || missing == expected,
        "{missing} statements are not ported, {expected} expected: update the number in diff_agca.rs if it went down"
    );
}
