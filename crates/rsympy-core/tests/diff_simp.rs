//! Differential tests against SymPy: replays `oracle/diff/core_simp.json`
//! (`simplify` with its keywords, the other functions of
//! `sympy.simplify.simplify`, `combsimp`, `ratsimp`, `nfloat`, `Expr.equals`
//! and `Expr.is_constant`; see `oracle/gen_diff_simp.py`). The calls into
//! `sympy.polys`, `gammasimp` and `hyperexpand` give the answers recorded there.

mod common;

use std::rc::Rc;

use common::{Value, Vector, load_answers, run_partial};
use rsympy_core::exprtools::factor_nc;
use rsympy_solvers::inequalities::solve_inequality;
use rsympy_core::nfloat::nfloat;
use rsympy_core::polyhooks::with_answers;
use rsympy_core::py::PyDict;
use rsympy_core::simplify::dotprod::dotprodsimp_with_flag;
use rsympy_core::simplify::separate::{SeparateBy, VarKey, separatevars, separatevars_dict};
use rsympy_core::simplify::sums::{
    CombineBy, product_mul, product_simplify, sum_add, sum_combine, sum_simplify,
};
use rsympy_core::simplify::{SimplifyOptions, combsimp, constant, posify, simplify_with, special};
use rsympy_core::symbol::symbol;
use rsympy_core::{Expr, simplify::ratsimp};

fn flag(v: &Vector, key: &str) -> Option<bool> {
    v.params["opts"][key].as_bool()
}

fn options(v: &Vector) -> SimplifyOptions {
    let opts = &v.params["opts"];
    let mut out = SimplifyOptions::default();
    if let Some(ratio) = opts["ratio"].as_f64() {
        out.ratio = ratio;
    } else if opts["ratio"] == "oo" {
        out.ratio = f64::INFINITY;
    }
    if opts.get("rational").is_some() {
        out.rational = flag(v, "rational");
    }
    out.inverse = flag(v, "inverse").unwrap_or(false);
    out.doit = flag(v, "doit").unwrap_or(true);
    out
}

/// A dict in the order of the generator's `in_order`.
fn dict<K: std::hash::Hash + Eq + Clone>(d: PyDict<K, Expr>, key: impl Fn(K) -> Value) -> Value {
    let text = |k: &Value| match k {
        Value::Expr(e) => e.to_string(),
        Value::Str(s) => s.clone(),
        k => panic!("no key: {k:?}"),
    };
    let mut items: Vec<(Value, Value)> = d
        .into_iter()
        .map(|(k, v)| (key(k), Value::Expr(v)))
        .collect();
    items.sort_by_key(|(k, _)| text(k));
    Value::Dict(items)
}

fn separate(v: &Vector) -> Value {
    let force = flag(v, "force").unwrap_or(false);
    let opts = &v.params["opts"];
    if flag(v, "dict") != Some(true) {
        return Value::Expr(separatevars(&v.expr(0), force));
    }
    let by = match opts.get("symbols") {
        None => SeparateBy::All,
        Some(s) if s.is_null() => SeparateBy::Nothing,
        Some(_) => SeparateBy::Symbols(vec![symbol("x"), symbol("y")]),
    };
    match separatevars_dict(&v.expr(0), &by, force) {
        None => Value::None,
        Some(d) => dict(d, |k| match k {
            VarKey::Symbol(e) => Value::Expr(e),
            VarKey::Coeff => Value::Str("coeff".to_string()),
        }),
    }
}

/// The generator's `posify_named`.
fn posify_named(e: &Expr) -> Value {
    let (e, reps) = posify(e);
    let named = |d: &Expr| symbol(&format!("d_{d}").replace("d__", "d_"));
    let names: PyDict<Expr, Expr> = reps.keys().map(|d| (d.clone(), named(d))).collect();
    let e = e.xreplace(&names);
    Value::Tuple(vec![
        Value::Expr(e),
        dict(reps, |d| Value::Expr(names.get(&d).expect("a key").clone())),
    ])
}

fn combine(v: &Vector, f: fn(&Expr, &Expr, CombineBy) -> Expr) -> Expr {
    let by = match v.params["opts"]["method"].as_i64() {
        Some(0) => CombineBy::Limits,
        Some(1) => CombineBy::Functions,
        m => panic!("no method {m:?}"),
    };
    f(&v.expr(0), &v.expr(1), by)
}

fn dispatch(v: &Vector) -> Value {
    let e = v.expr(0);
    Value::Expr(match v.op.as_str() {
        "simplify" => simplify_with(&e, &options(v)),
        "simplify_by_length" => simplify_with(
            &e,
            &SimplifyOptions {
                measure: Some(Rc::new(|e: &Expr| e.to_string().len() as f64)),
                ..SimplifyOptions::default()
            },
        ),
        "separatevars" => return separate(v),
        "posify" => return posify_named(&e),
        "hypersimp" => {
            return special::hypersimp(&e, &v.expr(1)).map_or(Value::None, Value::Expr);
        }
        "hypersimilar" => {
            return Value::fuzzy(special::hypersimilar(&e, &v.expr(1), &v.expr(2)));
        }
        "inversecombine" => special::inversecombine(&e),
        "kroneckersimp" => special::kroneckersimp(&e),
        "nthroot" => special::nthroot(&e, &v.expr(1), 4),
        "sum_simplify" => sum_simplify(&e, &options(v)),
        "product_simplify" => product_simplify(&e, &options(v)),
        "sum_combine" => sum_combine((0..v.args.len()).map(|i| v.expr(i)).collect()),
        "sum_add" => combine(v, sum_add),
        "product_mul" => combine(v, product_mul),
        "factor_nc" => factor_nc(&e),
        "dotprodsimp" => {
            let (e, simplified) = dotprodsimp_with_flag(&e);
            return Value::Tuple(vec![Value::Expr(e), Value::Bool(simplified)]);
        }
        "solve_inequality" => solve_inequality(&e, &v.expr(1), flag(v, "linear").unwrap_or(false)),
        "combsimp" => combsimp::combsimp(&e),
        "ratsimp" => ratsimp::ratsimp(&e),
        "nfloat" => nfloat(
            &e,
            v.params["opts"]["n"].as_i64().unwrap_or(15),
            flag(v, "exponent").unwrap_or(false),
        ),
        "equals" => {
            let other = v.expr(1);
            return Value::fuzzy(rsympy_core::relational::equals(&e, &other));
        }
        "is_constant" => {
            let wrt: Vec<Expr> = (1..v.args.len()).map(|i| v.expr(i)).collect();
            return Value::fuzzy(constant::is_constant(&e, &wrt));
        }
        _ => return v.unknown_op(),
    })
}

#[test]
fn simplify_matches_sympy() {
    let answers = load_answers("simp");
    with_answers(answers, || run_partial("simp", 0, dispatch));
}
