//! Differential tests against SymPy: replays `oracle/diff/core_cse.json`
//! (`cse`, `nsimplify`, `nc_simplify`, mpmath's `identify`, `pslq` and
//! `findpoly`, and the comparisons of `core.random`; see
//! `oracle/gen_diff_cse.py`).

mod common;

use std::rc::Rc;

use common::{Value, Vector, run};
use rsympy_core::cse::{self, CseOptions, Optimization, Order, Replacement};
use rsympy_core::derivative::derivative;
use rsympy_core::error::raise_ctx;
use rsympy_core::evalf::{Mpm, to_mpmath};
use rsympy_core::nc_simplify::nc_simplify;
use rsympy_core::nsimplify::{NsimplifyOptions, RationalConversion, Tolerance, nsimplify};
use rsympy_core::random::{self, Comparison, Region};
use rsympy_core::{Expr, symbol};
use rsympy_mpf::ctx::{self as mp, Num};
use rsympy_mpf::identification::{IdentifyOptions, findpoly, identify, pslq};

fn exprs(v: &Vector, i: usize) -> Vec<Expr> {
    v.expr(i).args().to_vec()
}

fn pairs(v: &Vector, i: usize) -> Vec<Replacement> {
    let pair = |p: &Expr| (p.args()[0].clone(), p.args()[1].clone());
    exprs(v, i).iter().map(pair).collect()
}

fn flag(v: &Vector, key: &str) -> bool {
    v.params[key].as_bool().expect("a bool param")
}

fn list(items: Vec<Expr>) -> Value {
    Value::List(items.into_iter().map(Value::Expr).collect())
}

fn pair_list(items: Vec<Replacement>) -> Value {
    let pair = |(a, b)| Value::Tuple(vec![Value::Expr(a), Value::Expr(b)]);
    Value::List(items.into_iter().map(pair).collect())
}

fn mpmath(e: &Expr) -> mp::Value {
    match to_mpmath(e, mp::prec(), true) {
        Mpm::Int(i) => mp::convert_int(&i),
        Mpm::Mpf(m) => mp::Value::Mpf(m),
        Mpm::Mpc(re, im) => mp::Value::Mpc((re, im)),
    }
}

fn float(x: f64) -> mp::Value {
    mp::convert(&Num::Float(x)).unwrap_or_else(|e| raise_ctx(e))
}

fn relation(r: mp::CtxResult<Option<Vec<rsympy_num::Int>>>) -> Value {
    match r.unwrap_or_else(|e| raise_ctx(e)) {
        Some(r) => Value::List(r.into_iter().map(Value::Int).collect()),
        None => Value::None,
    }
}

fn comparison(c: Comparison) -> Value {
    match c {
        Comparison::Python(b) => Value::Bool(b),
        Comparison::Sympy(e) => Value::Expr(e),
    }
}

fn call_cse(v: &Vector) -> Value {
    let pre = || Some(Rc::new(cse::sub_pre) as cse::Transformation);
    let post = || Some(Rc::new(cse::sub_post) as cse::Transformation);
    let optimizations: Vec<Optimization> = match v.param_str("optimizations") {
        "none" | "empty" => vec![],
        "basic" => cse::basic_optimizations(),
        "subs" => vec![(pre(), post())],
        "pre" => vec![(pre(), None)],
        "post" => vec![(None, post())],
        other => panic!("optimizations {other}"),
    };
    let named = (0..50).map(|i| symbol::symbol(&format!("t{i}")));
    let options = CseOptions {
        symbols: flag(v, "named").then(|| Box::new(named) as cse::Symbols),
        optimizations,
        order: match v.param_str("order") {
            "canonical" => Order::Canonical,
            _ => Order::None,
        },
        ignore: exprs(v, 1),
    };
    let (replacements, reduced) = cse::cse(&exprs(v, 0), options);
    Value::Tuple(vec![pair_list(replacements), list(reduced)])
}

fn call_nsimplify(v: &Vector) -> Value {
    let tolerance = &v.params["tolerance"];
    let options = NsimplifyOptions {
        constants: exprs(v, 1),
        tolerance: match tolerance.as_i64() {
            Some(i) => Some(Tolerance::Number(Expr::integer(i))),
            None => tolerance.as_f64().map(Tolerance::Float),
        },
        full: flag(v, "full"),
        rational: v.params["rational"].as_bool(),
        rational_conversion: match v.param_str("conversion") {
            "exact" => RationalConversion::Exact,
            _ => RationalConversion::Base10,
        },
    };
    Value::Expr(nsimplify(&v.expr(0), &options))
}

fn call_identify(v: &Vector) -> Value {
    let full = flag(v, "full");
    let found = mp::workdps(v.param_i64("dps"), || {
        let names = v.params["constants"].as_array().expect("a list");
        // mpmath evaluates the formulas of a list of constants
        let constant = |name: &str| {
            let value = match name {
                "pi" => mp::convert(&Num::Val(mpmath(&rsympy_core::numbers::s::pi()))),
                "e" => mp::convert(&Num::Val(mpmath(&rsympy_core::numbers::s::exp1()))),
                "log(2)" => mp::log(&mp::convert_int(&2.into()), None),
                other => panic!("constant {other}"),
            };
            (name.to_string(), value.unwrap_or_else(|e| raise_ctx(e)))
        };
        let options = IdentifyOptions {
            constants: names
                .iter()
                .map(|n| constant(n.as_str().expect("a name")))
                .collect(),
            tol: v.params["tol"].as_f64().map(Num::Float),
            maxcoeff: v.param_i64("maxcoeff"),
            full,
        };
        identify(&mpmath(&v.expr(0)), &options).unwrap_or_else(|e| raise_ctx(e))
    });
    let mut found = found.into_iter().map(Value::Str);
    if full {
        Value::List(found.collect())
    } else {
        found.next().unwrap_or(Value::None)
    }
}

fn dispatch(v: &Vector) -> Value {
    let x = || symbol::symbol("x");
    let tol = || rsympy_core::numbers::float_from_f64(1e-6);
    match v.op.as_str() {
        "cse" => call_cse(v),
        "reps_toposort" => pair_list(cse::reps_toposort(&pairs(v, 0))),
        "cse_separate" => {
            let (r, e) = cse::cse_separate(&pairs(v, 0), &exprs(v, 1));
            Value::List(vec![pair_list(r), list(e)])
        }
        "cse_release_variables" => {
            let r = pairs(v, 0);
            if r.is_empty() {
                return Value::Tuple(vec![Value::List(vec![]), list(exprs(v, 1))]);
            }
            let (r, e) = cse::cse_release_variables(&r, &exprs(v, 1));
            let pair = |(s, e): (Expr, Option<Expr>)| {
                Value::Tuple(vec![Value::Expr(s), e.map_or(Value::None, Value::Expr)])
            };
            Value::Tuple(vec![
                Value::List(r.into_iter().map(pair).collect()),
                Value::Tuple(e.into_iter().map(Value::Expr).collect()),
            ])
        }
        "nsimplify" => call_nsimplify(v),
        "nc_simplify" => Value::Expr(nc_simplify(&v.expr(0), flag(v, "deep"))),
        "identify" => call_identify(v),
        "pslq" => mp::workdps(v.param_i64("dps"), || {
            let xs: Vec<_> = exprs(v, 0).iter().map(mpmath).collect();
            let tol = v.params["tol"].as_f64().map(float);
            let maxsteps = usize::try_from(v.param_i64("maxsteps")).expect("a count");
            relation(pslq(&xs, tol.as_ref(), v.param_i64("maxcoeff"), maxsteps))
        }),
        "findpoly" => mp::workdps(15, || {
            let n = usize::try_from(v.param_i64("n")).expect("a degree");
            relation(findpoly(&mpmath(&v.expr(0)), n))
        }),
        "doit_numerically" => {
            let d = derivative(&v.expr(0), &[x()]);
            Value::Expr(random::doit_numerically(&d, &v.expr(1)))
        }
        "test_derivative_numerically" => comparison(random::test_derivative_numerically(
            &v.expr(0),
            &x(),
            &tol(),
            Region::default(),
        )),
        "_random" => {
            let unit = Region {
                a: -1.0,
                b: -1.0,
                c: 1.0,
                d: 1.0,
            };
            random::random_value(&v.expr(0), v.params["n"].as_i64(), unit)
                .map_or(Value::None, Value::Expr)
        }
        "_random_region" => {
            let region = Region {
                a: 0.0,
                b: -2.0,
                c: 4.0,
                d: 0.5,
            };
            random::random_value(&v.expr(0), None, region).map_or(Value::None, Value::Expr)
        }
        "verify_numerically" => comparison(random::verify_numerically(
            &v.expr(0),
            &v.expr(1),
            None,
            &tol(),
            Region::default(),
        )),
        _ => v.unknown_op(),
    }
}

#[test]
fn cse_matches_sympy() {
    run("cse", dispatch);
}
