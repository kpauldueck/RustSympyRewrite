//! Differential tests against SymPy: replays `oracle/diff/core_match.json`
//! (`Basic.match`, `matches`, `replace`, `find`, `count`,
//! `_combine_inverse`, `signsimp`, `collect`, `count_ops`, `as_coeff_*` and
//! `extract_*`; see `oracle/gen_diff_match.py`).

mod common;

use std::sync::Arc;

use common::{Value, Vector, run_partial};
use rsympy_core::basic::Pattern;
use rsympy_core::functions::application::FunctionClass;
use rsympy_core::matching::{self, Repl, ReplaceOptions, ReplaceQuery, ReplaceValue};
use rsympy_core::numbers::s;
use rsympy_core::py::PyDict;
use rsympy_core::{ClassId as C, Expr, Tag, ops, simplify, simptools};
use rsympy_num::Int;

fn dict(d: Repl) -> Value {
    Value::Dict(
        d.into_iter()
            .map(|(k, v)| (Value::Expr(k), Value::Expr(v)))
            .collect(),
    )
}

fn opt_dict(d: Option<Repl>) -> Value {
    d.map_or(Value::None, dict)
}

fn counts(d: PyDict<Expr, usize>) -> Value {
    Value::Dict(
        d.into_iter()
            .map(|(k, n)| (Value::Expr(k), Value::Int(Int::from(n as i64))))
            .collect(),
    )
}

fn opt(e: Option<Expr>) -> Value {
    e.map_or(Value::None, Value::Expr)
}

fn opt_bool(v: &Vector, i: usize) -> Option<bool> {
    match &v.args[i] {
        Value::Bool(b) => Some(*b),
        Value::None => None,
        other => panic!("argument {i} is not a bool or None: {other:?}"),
    }
}

fn flag(v: &Vector, i: usize) -> bool {
    opt_bool(v, i).expect("a bool")
}

fn exprs(v: &Vector, i: usize) -> Vec<Expr> {
    match &v.args[i] {
        Value::List(items) => items
            .iter()
            .map(|x| match x {
                Value::Expr(e) => e.clone(),
                other => panic!("not an expression: {other:?}"),
            })
            .collect(),
        other => panic!("argument {i} is not a list: {other:?}"),
    }
}

fn patterns(v: &Vector, i: usize) -> Vec<Pattern> {
    exprs(v, i).into_iter().map(Pattern::Expr).collect()
}

/// `CLASSES` in the generator, as a query.
fn class(name: &str) -> Pattern {
    match name {
        "Add" => Pattern::Class(C::Add),
        "Mul" => Pattern::Class(C::Mul),
        "Pow" => Pattern::Class(C::Pow),
        "Symbol" => Pattern::Tag(Tag::Symbol),
        "Integer" => Pattern::Tag(Tag::Integer),
        "Rational" => Pattern::Tag(Tag::Rational),
        "sin" => Pattern::Class(C::Sin),
        "cos" => Pattern::Class(C::Cos),
        "exp" => Pattern::Class(C::Exp),
        "log" => Pattern::Class(C::Log),
        "AppliedUndef" => Pattern::Tag(Tag::AppliedUndef),
        "Tuple" => Pattern::Class(C::Tuple),
        "Wild" => Pattern::Class(C::Wild),
        _ => panic!("no class {name}"),
    }
}

/// `CLASSES` in the generator, as a value to call.
fn callable_class(name: &str) -> FunctionClass {
    match class(name) {
        Pattern::Class(c) => FunctionClass::Defined(c),
        other => panic!("not callable: {other:?}"),
    }
}

/// `QUERIES` in the generator.
fn query(name: &str, e: &Expr) -> bool {
    match name {
        "is_Pow" => e.is_Pow(),
        "is_Add" => e.is_Add(),
        "is_Mul" => e.is_Mul(),
        "is_Symbol" => e.is_Symbol(),
        "is_Rational" => e.is_Rational(),
        "all" => true,
        _ => panic!("no query {name}"),
    }
}

/// `VALUES` in the generator.
fn value(name: &str, e: &Expr) -> Option<Expr> {
    match name {
        "neg" => Some(ops::neg(e)),
        "double" => Some(ops::reflected::mul(&Expr::integer(2), e)),
        "square" => Some(ops::pow(e, &Expr::integer(2))),
        "first_arg" => Some(e.args().first().unwrap_or(e).clone()),
        "one" => Some(s::one()),
        "none" => None,
        _ => panic!("no value {name}"),
    }
}

/// `ARGS` in the generator.
fn args_value(name: &str, args: &[Expr]) -> Option<Expr> {
    match name {
        "sum" => Some(rsympy_core::add::add(args.to_vec())),
        "product" => Some(rsympy_core::mul::mul(args.to_vec())),
        // a[-1] of an empty tuple
        "last" => Some(args.last().cloned().unwrap_or_else(|| {
            rsympy_core::error::raise(rsympy_core::ErrorKind::IndexError, "tuple index")
        })),
        "none" => None,
        _ => panic!("no args value {name}"),
    }
}

/// `KEYWORDS` in the generator.
fn keywords_value(name: &str, kw: &PyDict<Arc<str>, Expr>) -> Option<Expr> {
    match name {
        "sum" => Some(rsympy_core::add::add(kw.values().cloned().collect())),
        "names" => Some(rsympy_core::mul::mul(
            kw.iter()
                .map(|(n, v)| ops::pow(&rsympy_core::symbol::symbol(n), v))
                .collect(),
        )),
        "none" => None,
        _ => panic!("no keywords value {name}"),
    }
}

/// A `replace` vector: `(e, query, value, exact, simultaneous)`.
fn replace(v: &Vector, q: &ReplaceQuery<'_>, new: &ReplaceValue<'_>) -> Value {
    let options = ReplaceOptions {
        exact: opt_bool(v, 3),
        simultaneous: flag(v, 4),
    };
    let (rv, mapping) = matching::replace(&v.expr(0), q, new, options);
    Value::Tuple(vec![Value::Expr(rv), dict(mapping)])
}

fn dispatch(v: &Vector) -> Value {
    let int = |n: i64| Value::Int(Int::from(n));
    let pair = |(c, l): (Expr, Vec<Expr>)| {
        Value::Tuple(vec![
            Value::Expr(c),
            Value::Tuple(l.into_iter().map(Value::Expr).collect()),
        ])
    };
    match v.op.as_str() {
        "match" => opt_dict(v.expr(0).match_with(&v.expr(1), flag(v, 2))),
        "matches" => {
            let d: Option<Repl> = match &v.args[2] {
                Value::None => None,
                Value::Dict(items) => Some(
                    items
                        .iter()
                        .map(|(k, x)| match (k, x) {
                            (Value::Expr(k), Value::Expr(x)) => (k.clone(), x.clone()),
                            other => panic!("not expressions: {other:?}"),
                        })
                        .collect(),
                ),
                other => panic!("not a dict: {other:?}"),
            };
            opt_dict(matching::matches(&v.expr(0), &v.expr(1), d.as_ref(), false))
        }
        "find" => counts(matching::find_group(
            &v.expr(0),
            &ReplaceQuery::Expr(v.expr(1)),
        )),
        "find_class" => counts(matching::find_group(
            &v.expr(0),
            &ReplaceQuery::Type(class(v.str(1))),
        )),
        "find_call" => counts(matching::find_group(
            &v.expr(0),
            &ReplaceQuery::Callable(&|e| query(v.str(1), e)),
        )),
        "count" => int(v.expr(0).count(&ReplaceQuery::Expr(v.expr(1))) as i64),
        "count_class" => int(v.expr(0).count(&ReplaceQuery::Type(class(v.str(1)))) as i64),
        "replace_expr" => replace(
            v,
            &ReplaceQuery::Expr(v.expr(1)),
            &ReplaceValue::Expr(v.expr(2)),
        ),
        "replace_keywords" => replace(
            v,
            &ReplaceQuery::Expr(v.expr(1)),
            &ReplaceValue::Keywords(&|kw| keywords_value(v.str(2), kw)),
        ),
        "replace_class" => replace(
            v,
            &ReplaceQuery::Type(class(v.str(1))),
            &ReplaceValue::Type(callable_class(v.str(2))),
        ),
        "replace_args" => replace(
            v,
            &ReplaceQuery::Type(class(v.str(1))),
            &ReplaceValue::Args(&|a| args_value(v.str(2), a)),
        ),
        "replace_call" => replace(
            v,
            &ReplaceQuery::Callable(&|e| query(v.str(1), e)),
            &ReplaceValue::Callable(&|e| value(v.str(2), e)),
        ),
        "replace_class_expr" => replace(
            v,
            &ReplaceQuery::Type(class(v.str(1))),
            &ReplaceValue::Expr(v.expr(2)),
        ),
        "replace_call_expr" => replace(
            v,
            &ReplaceQuery::Callable(&|e| query(v.str(1), e)),
            &ReplaceValue::Expr(v.expr(2)),
        ),
        "add_combine_inverse" => Value::Expr(matching::add_combine_inverse(&v.expr(0), &v.expr(1))),
        "mul_combine_inverse" => Value::Expr(matching::mul_combine_inverse(&v.expr(0), &v.expr(1))),
        "signsimp" => Value::Expr(match opt_bool(v, 1) {
            None => simplify::signsimp(&v.expr(0), None),
            Some(evaluate) => simplify::signsimp(&v.expr(0), Some(evaluate)),
        }),
        "count_ops" => int(simptools::count_ops(&v.expr(0))),
        "count_ops_visual" => Value::Expr(simptools::count_ops_visual(&v.expr(0))),
        "collect" => Value::Expr(simptools::collect(
            &v.expr(0),
            &exprs(v, 1),
            None,
            flag(v, 2),
        )),
        "collect_dict" => dict(simptools::collect_dict(
            &v.expr(0),
            &exprs(v, 1),
            flag(v, 2),
        )),
        "as_coeff_mul" => pair(v.expr(0).as_coeff_mul_deps(&patterns(v, 1))),
        "as_coeff_add" => pair(v.expr(0).as_coeff_add_deps(&patterns(v, 1))),
        "as_coefficient" => opt(v.expr(0).as_coefficient(&v.expr(1))),
        "as_coefficients_dict" => dict(v.expr(0).as_coefficients_dict(&patterns(v, 1))),
        "as_coeff_exponent" => {
            let (c, e) = v.expr(0).as_coeff_exponent(&v.expr(1));
            Value::Tuple(vec![Value::Expr(c), Value::Expr(e)])
        }
        "extract_multiplicatively" => opt(v.expr(0).extract_multiplicatively(&v.expr(1))),
        "extract_additively" => opt(v.expr(0).extract_additively(&v.expr(1))),
        "extract_branch_factor" => {
            let (z, n) = v.expr(0).extract_branch_factor();
            Value::Tuple(vec![Value::Expr(z), Value::Expr(n)])
        }
        _ => v.unknown_op(),
    }
}

#[test]
fn match_matches_sympy() {
    run_partial("match", 23, dispatch);
}
