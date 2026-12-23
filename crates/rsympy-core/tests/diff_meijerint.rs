//! Differential tests against SymPy: replays
//! `oracle/diff/core_meijerint.json` (see `oracle/gen_diff_meijerint.py`).

mod common;

use common::{Value, Vector, run_partial};
use rsympy_core::Expr;
use rsympy_core::basic::Pattern;
use rsympy_core::compare::sorted_default;
use rsympy_core::integrals::meijerint::{self as m, Cond, Definite, Term};

fn cond(c: Cond) -> Value {
    match c {
        Cond::Py(b) => Value::Bool(b),
        Cond::Expr(e) => Value::Expr(e),
    }
}

fn exprs(l: Vec<Expr>) -> Vec<Value> {
    l.into_iter().map(Value::Expr).collect()
}

fn pair((a, b): (Expr, Expr)) -> Value {
    Value::Tuple(exprs(vec![a, b]))
}

fn sorted(mut l: Vec<Expr>) -> Value {
    sorted_default(&mut l);
    Value::List(exprs(l))
}

fn optional(e: Option<Expr>) -> Value {
    e.map_or(Value::None, Value::Expr)
}

fn definite(r: Option<Definite>) -> Value {
    r.map_or(Value::None, |(e, c)| {
        Value::Tuple(vec![Value::Expr(e), cond(c)])
    })
}

/// `[(C, s, G), ...]`.
fn terms(l: Vec<Term>) -> Value {
    let number = |e: Expr, python: bool| match e.as_int() {
        Some(i) if python => Value::Int(i.clone()),
        _ => Value::Expr(e),
    };
    let term = |t: Term| {
        Value::Tuple(vec![
            number(t.c, t.ints.0),
            number(t.s, t.ints.1),
            Value::Expr(t.g),
        ])
    };
    Value::List(l.into_iter().map(term).collect())
}

fn names(l: Vec<Pattern>) -> Vec<Value> {
    let name = |p: Pattern| match p {
        Pattern::Class(c) => Value::Str(rsympy_core::functions::head(c).name().to_string()),
        Pattern::Undef(u) => Value::Str(u.name.to_string()),
        _ => panic!("not a class"),
    };
    l.into_iter().map(name).collect()
}

fn dispatch(v: &Vector) -> Value {
    let e = |i: usize| v.expr(i);
    let flag = |i: usize| v.args.get(i) == Some(&Value::Bool(true));
    match v.op.as_str() {
        "_mytype" => Value::List(names(m::mytype(&e(0), &e(1)))),
        "_exponents" => sorted(m::exponents(&e(0), &e(1))),
        "_functions" => {
            let mut l = names(m::functions(&e(0), &e(1)));
            l.sort_by_key(|n| match n {
                Value::Str(s) => s.clone(),
                _ => unreachable!(),
            });
            Value::List(l)
        }
        "_find_splitting_points" => sorted(m::find_splitting_points(&e(0), &e(1))),
        "_split_mul" => {
            let (a, b, c) = m::split_mul(&e(0), &e(1));
            Value::Tuple(exprs(vec![a, b, c]))
        }
        "_mul_args" => Value::List(exprs(m::mul_args(&e(0)))),
        "_is_analytic" => Value::Bool(m::is_analytic(&e(0), &e(1))),
        "_get_coeff_exp" => pair(m::get_coeff_exp(&e(0), &e(1))),
        "_condsimp" => Value::Expr(m::condsimp(&e(0))),
        "_eval_cond" => Value::Expr(m::eval_cond(&e(0))),
        "_flip_g" => Value::Expr(m::flip_g(&e(0))),
        "_inflate_g" => pair(m::inflate_g(&e(0), &v.int(1))),
        "_inflate_fox_h" => pair(m::inflate_fox_h(&e(0), &e(1))),
        "_my_principal_branch" => Value::Expr(m::my_principal_branch(&e(0), &e(1), flag(2))),
        "_check_antecedents_1" => Value::Expr(m::check_antecedents_1(&e(0), &e(1), flag(2))),
        "_check_antecedents" => Value::Expr(m::check_antecedents(&e(0), &e(1), &e(2))),
        "_check_antecedents_inversion" => cond(m::check_antecedents_inversion(&e(0), &e(1))),
        "_rewrite_saxena_1" => pair(m::rewrite_saxena_1(&e(0), &e(1), &e(2), &e(3))),
        "_rewrite_saxena" => match m::rewrite_saxena(&e(0), &e(1), &e(2), &e(3), &e(4), flag(5)) {
            Some((c, f, g)) => Value::Tuple(exprs(vec![c, f, g])),
            None => Value::None,
        },
        "_int0oo_1" => Value::Expr(m::int0oo_1(&e(0), &e(1))),
        "_int0oo" => Value::Expr(m::int0oo(&e(0), &e(1), &e(2))),
        "_rewrite_inversion" => pair(m::rewrite_inversion(&e(0), &e(1), &e(2), &e(3))),
        "_int_inversion" => Value::Expr(m::int_inversion(&e(0), &e(1), &e(2))),
        "_rewrite_single" => {
            let recursive = v.args.len() < 3 || flag(2);
            match m::rewrite_single(&e(0), &e(1), recursive) {
                Some((l, c)) => Value::Tuple(vec![terms(l), cond(c)]),
                None => Value::None,
            }
        }
        "_rewrite1" => match m::rewrite1(&e(0), &e(1), true) {
            Some((fac, po, l, c)) => {
                Value::Tuple(vec![Value::Expr(fac), Value::Expr(po), terms(l), cond(c)])
            }
            None => Value::None,
        },
        "_rewrite2" => match m::rewrite2(&e(0), &e(1)) {
            Some((fac, po, g1, g2, c)) => Value::Tuple(vec![
                Value::Expr(fac),
                Value::Expr(po),
                terms(g1),
                terms(g2),
                cond(c),
            ]),
            None => Value::None,
        },
        "indefinite" => optional(m::meijerint_indefinite(&e(0), &e(1))),
        "definite" => definite(m::meijerint_definite_cond(&e(0), &e(1), &e(2), &e(3))),
        "inversion" => optional(m::meijerint_inversion(&e(0), &e(1), &e(2))),
        _ => v.unknown_op(),
    }
}

#[test]
fn meijerint_matches_sympy() {
    run_partial("meijerint", 237, dispatch);
}
