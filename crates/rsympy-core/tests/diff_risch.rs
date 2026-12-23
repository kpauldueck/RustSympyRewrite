//! Differential tests against SymPy: replays `oracle/diff/core_risch.json`
//! (see `oracle/gen_diff_risch.py`).

mod common;

use common::{Value, Vector, run_partial};
use rsympy_core::Expr;
use rsympy_core::integrals::risch::{
    self, BuildOptions, DifferentialExtension, First, RischOptions,
};
use rsympy_core::parsing::pyobj::Obj;
use rsympy_core::polys::poly::Poly;

fn items(v: &Value) -> &[Value] {
    match v {
        Value::Tuple(v) | Value::List(v) => v,
        _ => panic!("not a sequence: {v:?}"),
    }
}

fn poly_of(v: &Value) -> Poly {
    match v {
        Value::Expr(e) => Poly::of(e).expect("a Poly").clone(),
        _ => panic!("not a Poly: {v:?}"),
    }
}

/// `(D, level)`, always at the top level.
fn extension(v: &Value) -> DifferentialExtension {
    let d = items(&items(v)[0]).iter().map(poly_of).collect();
    DifferentialExtension::from_derivations(d)
}

fn p(p: Poly) -> Value {
    Value::Expr(p.expr())
}

fn f((a, d): (Poly, Poly)) -> Value {
    Value::Tuple(vec![p(a), p(d)])
}

fn e(e: Expr) -> Value {
    Value::Expr(e)
}

fn list<T>(v: Vec<T>, f: impl Fn(T) -> Value) -> Value {
    Value::List(v.into_iter().map(f).collect())
}

fn pair((a, b): (Expr, Expr)) -> Value {
    Value::Tuple(vec![e(a), e(b)])
}

fn or_none<T>(v: Option<T>, f: impl Fn(T) -> Value) -> Value {
    v.map_or(Value::None, f)
}

fn factors(v: Vec<(Poly, i64)>) -> Value {
    let one = |(q, i): (Poly, i64)| Value::Tuple(vec![p(q), Value::Int(i.into())]);
    Value::Tuple(v.into_iter().map(one).collect())
}

fn first(v: &Vector) -> First {
    match v.str(2) {
        "log" => First::Log,
        _ => First::Exp,
    }
}

/// A function of the tower: a `Lambda`, or the name of a class.
fn function(o: Obj) -> Value {
    match o {
        Obj::Expr(l) => e(l),
        Obj::Entry(c) => Value::Str(c.target.rsplit('.').next().expect("a name").to_string()),
        o => Value::Str(format!("{o:?}")),
    }
}

fn build(v: &Vector) -> Value {
    let options = BuildOptions {
        handle_first: first(v),
        dummy: false,
        rewrite_complex: match v.args[3] {
            Value::Bool(b) => Some(b),
            _ => None,
        },
    };
    let de = DifferentialExtension::new(&v.expr(0), &v.expr(1), options);
    Value::Tuple(vec![
        or_none(de.fa, p),
        or_none(de.fd, p),
        list(de.D, p),
        list(de.T, e),
        list(de.tfuncs.expect("Tfuncs"), function),
        list(de.backsubs.expect("backsubs"), pair),
        list(de.exts.expect("exts"), |x| or_none(x, Value::Str)),
        list(de.extargs.expect("extargs"), |x| or_none(x, e)),
        list(de.cases, |c| Value::Str(c.to_string())),
        or_none(de.newf, e),
    ])
}

fn call(v: &Vector) -> Value {
    let q = |i: usize| poly_of(&v.args[i]);
    let de = || extension(&v.args[0]);
    let flag = |i: usize| v.args[i] == Value::Bool(true);
    let z = rsympy_core::testing::parse("Symbol('z')");
    match v.op.as_str() {
        "build" => build(v),
        "risch_integrate" => {
            let build = BuildOptions {
                handle_first: first(v),
                ..RischOptions::default().build
            };
            let conds = v.str(3);
            e(risch::risch_integrate_with(
                &v.expr(0),
                &v.expr(1),
                RischOptions { build, conds },
            ))
        }
        "separate" => {
            let (r, i) =
                risch::risch_integrate_parts(&v.expr(0), &v.expr(1), RischOptions::default());
            pair((r, i.unwrap_or_else(|| Expr::integer(0))))
        }
        "integer_powers" => {
            let terms: Vec<Expr> = items(&v.args[0])
                .iter()
                .map(|t| match t {
                    Value::Expr(t) => t.clone(),
                    _ => panic!("not an expression: {t:?}"),
                })
                .collect();
            list(risch::integer_powers(&terms), |(a, b)| {
                Value::Tuple(vec![e(a), list(b, pair)])
            })
        }
        "derivation" => p(risch::derivation(&q(1), &de())),
        "derivation_coefficients" => p(risch::derivation_with(&q(1), &de(), true)),
        "derivation_basic" => e(risch::derivation_basic(&v.expr(1), &de())),
        "gcdex_diophantine" => f(risch::gcdex_diophantine(&q(0), &q(1), &q(2))),
        "splitfactor" => f(risch::splitfactor(&q(1), &de())),
        "splitfactor_sqf" | "splitfactor_sqf_basic" => {
            let basic = v.op.ends_with("basic");
            let (n, s) = risch::splitfactor_sqf(&q(1), &de(), false, None, basic);
            Value::Tuple(vec![factors(n), factors(s)])
        }
        "frac_in" => f(risch::frac_in_with(
            &v.expr(0),
            &v.expr(1),
            flag(2),
            &Default::default(),
        )),
        "as_poly_1t" => p(risch::as_poly_1t(&v.expr(0), &v.expr(1), &v.expr(2))),
        "get_case" => Value::Str(risch::get_case(&q(0), &v.expr(1)).to_string()),
        "canonical_representation" => {
            let (a, b, c) = risch::canonical_representation(&q(1), &q(2), &de());
            Value::Tuple(vec![p(a), f(b), f(c)])
        }
        "hermite_reduce" => {
            let (a, b, c) = risch::hermite_reduce(&q(1), &q(2), &de());
            Value::Tuple(vec![f(a), f(b), f(c)])
        }
        "polynomial_reduce" => f(risch::polynomial_reduce(&q(1), &de())),
        "integrate_hypertangent_polynomial" => {
            f(risch::integrate_hypertangent_polynomial(&q(1), &de()))
        }
        "integrate_nonlinear_no_specials" => {
            let mut de = de();
            de.x = rsympy_core::testing::parse("Symbol('x')");
            de.tfuncs = Some(vec![Obj::Expr(rsympy_core::testing::parse(
                "Lambda(Tuple(Symbol('x')), Function('f')(Symbol('x')))",
            ))]);
            de.backsubs = Some(vec![]);
            let (g, b) = risch::integrate_nonlinear_no_specials(&q(1), &q(2), &de, Some(&z));
            Value::Tuple(vec![e(g), Value::Bool(b)])
        }
        "integrate_primitive_polynomial" => {
            let (a, b, c) = risch::integrate_primitive_polynomial(&q(1), &de());
            Value::Tuple(vec![p(a), p(b), Value::Bool(c)])
        }
        "integrate_hyperexponential_polynomial" => {
            let g = risch::as_poly_1t(&v.expr(1), &v.expr(2), &z);
            let (a, b, c) = risch::integrate_hyperexponential_polynomial(&g, &de(), &z);
            Value::Tuple(vec![p(a), p(b), Value::Bool(c)])
        }
        "residue_reduce" => {
            let (h, b) = risch::residue_reduce(&q(1), &q(2), &de(), Some(&z), flag(3));
            Value::Tuple(vec![list(h, f), Value::Bool(b)])
        }
        "recognize_derivative" => {
            Value::Bool(risch::recognize_derivative(&q(1), &q(2), &de(), Some(&z)))
        }
        "recognize_log_derivative" => {
            let b = risch::recognize_log_derivative(&q(1), &q(2), &de(), Some(&z));
            Value::Bool(b)
        }
        _ => v.unknown_op(),
    }
}

#[test]
fn core_risch_vectors() {
    // (rational integrands wait for ratint)
    run_partial("risch", 16, call);
}
