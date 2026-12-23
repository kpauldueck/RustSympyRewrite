//! Differential tests against SymPy: replays `oracle/diff/core_piece.json`
//! (`Min`, `Max`, `Rem`, the roots, `Piecewise` and the Boolean functions;
//! see `oracle/gen_diff_piece.py`).

mod common;

use common::{Value, Vector, run_partial};
use rsympy_core::basic::SubsArgs;
use rsympy_core::evalf::{self, EvalfOptions};
use rsympy_core::functions::{self, FunctionClass, Hints, head_of, misc, piecewise};
use rsympy_core::logic::boolalg::{simplify_logic_dontcare, to_nnf};
use rsympy_core::logic::boolmap::{BoolMap, bool_map, truth_table};
use rsympy_core::logic::simplify::simplify;
use rsympy_core::printing::{latex::latex, repr::srepr, str::sstr};
use rsympy_core::py::PyDict;
use rsympy_core::subs_class::{self, SubsItem};
use rsympy_core::{ClassId, Expr, Fact, basic, ctx, linear, ops, testing};
use rsympy_num::Int;

fn opt(e: Option<Expr>) -> Value {
    e.map_or(Value::None, Value::Expr)
}

fn int(i: i64) -> Value {
    Value::Int(Int::from(i))
}

/// A boolean setting of the vector.
fn flag(v: &Vector, name: &str) -> Option<bool> {
    v.params.get(name).and_then(|b| b.as_bool())
}

fn bool_arg(v: &Vector, i: usize) -> bool {
    match v.args[i] {
        Value::Bool(b) => b,
        ref other => panic!("not a bool: {other:?}"),
    }
}

fn class(name: &str) -> ClassId {
    testing::class_by_name(name).unwrap_or_else(|| panic!("no class {name}"))
}

fn exprs(v: &Vector, from: usize) -> Vec<Expr> {
    (from..v.args.len()).map(|i| v.expr(i)).collect()
}

fn call(v: &Vector) -> Expr {
    let args = exprs(v, 0);
    match class(v.param_str("cls")) {
        ClassId::ExprCondPair => match &args[..] {
            [e, c] => piecewise::expr_cond_pair(e, c),
            _ => panic!("ExprCondPair of {args:?}"),
        },
        cls => functions::call_with(cls, args, flag(v, "evaluate")),
    }
}

fn root(v: &Vector) -> Expr {
    let (e, evaluate) = (v.expr(0), flag(v, "evaluate"));
    let n = (v.args.len() > 1).then(|| v.expr(1));
    match v.param_str("name") {
        "sqrt" => misc::sqrt(&e, evaluate),
        "cbrt" => misc::cbrt(&e, evaluate),
        "real_root" => misc::real_root(&e, n.as_ref(), evaluate),
        _ => {
            let k = if v.args.len() > 2 {
                v.expr(2)
            } else {
                Expr::integer(0)
            };
            misc::root(&e, &n.expect("n"), &k, evaluate)
        }
    }
}

fn dispatch(v: &Vector) -> Value {
    let e = || v.expr(0);
    let ex = Value::Expr;
    let list = |es: Vec<Expr>| Value::List(es.into_iter().map(ex).collect());
    match v.op.as_str() {
        "call" => match flag(v, "globl") {
            Some(g) => ex(ctx::with_evaluate(g, || call(v))),
            None => ex(call(v)),
        },
        "root" => ex(root(v)),
        "is" => Value::fuzzy(e().is(Fact::from_name(v.str(1)).expect("a fact name"))),
        "fdiff" => {
            let i = v.int(1).as_i64().expect("a small index");
            let e = e();
            ex(head_of(&e).fdiff(&e, i as usize))
        }
        "derivative" => {
            let e = e();
            opt(head_of(&e).eval_derivative(&e, &v.expr(1)))
        }
        "subs" => ex(e().subs(&v.expr(1), &v.expr(2))),
        "subs2" => {
            let pairs = vec![(v.expr(1), v.expr(2)), (v.expr(3), v.expr(4))];
            let simultaneous = flag(v, "simultaneous").expect("simultaneous");
            ex(basic::subs(&e(), SubsArgs::Sequence(pairs), simultaneous))
        }
        "subs_class" => {
            let cls = |i| SubsItem::Class(FunctionClass::Defined(class(v.str(i))));
            match subs_class::subs(&e(), vec![(cls(1), cls(2))], false, false) {
                SubsItem::Expr(e) => ex(e),
                SubsItem::Class(c) => panic!("the class {}", c.head().name()),
            }
        }
        "xreplace" => {
            let rule: PyDict<Expr, Expr> = [(v.expr(1), v.expr(2))].into_iter().collect();
            ex(e().xreplace(&rule))
        }
        "evalf" => {
            let subs = (v.args.len() > 2).then(|| vec![(v.expr(2), v.expr(3))]);
            let options = EvalfOptions {
                subs,
                ..Default::default()
            };
            let n = v.int(1).as_i64().expect("digits");
            ex(evalf::evalf_with(&e(), n, &options))
        }
        "rewrite_as" => {
            let (e, target) = (e(), v.str(1));
            let rv = functions::eval_rewrite_as_of(&e, target, e.args(), &Hints::default());
            opt(rv.unwrap_or_else(|| panic!("no _eval_rewrite_as_{target}")))
        }
        "rewrite" => ex(e().rewrite(v.str(1))),
        "conjugate" => opt(functions::eval_conjugate_of(&e())),
        "transpose" => opt(functions::eval_transpose_of(&e())),
        "adjoint" => opt(functions::eval_adjoint_of(&e())),
        "pow" => ex(ops::pow(&e(), &v.expr(1))),
        "add" => ex(ops::add(&e(), &v.expr(1))),
        "mul" => ex(ops::mul(&e(), &v.expr(1))),
        "rebuild" => {
            let e = e();
            ex(e.func(e.args().to_vec()))
        }
        "str" => Value::Str(sstr(&e())),
        "latex" => Value::Str(latex(&e())),
        "srepr" => Value::Str(srepr(&e())),
        "fold" => ex(piecewise::piecewise_fold(
            &e(),
            flag(v, "evaluate").or(Some(true)),
        )),
        "exclusive" => ex(piecewise::piecewise_exclusive(
            &e(),
            flag(v, "skip_nan").expect("skip_nan"),
            flag(v, "deep").expect("deep"),
        )),
        "intervals" => match piecewise::intervals(&e(), &v.expr(1), bool_arg(v, 2)) {
            None => Value::None,
            Some(rows) => Value::List(
                rows.into_iter()
                    .map(|(a, b, e, i)| Value::Tuple(vec![ex(a), ex(b), ex(e), int(i as i64)]))
                    .collect(),
            ),
        },
        "clip" => {
            let (a, b, c, d) = (e(), v.expr(1), v.expr(2), v.expr(3));
            let k = v.int(4).as_i64().expect("k");
            let rows = piecewise::clip((&a, &b), (&c, &d), k);
            Value::List(
                rows.into_iter()
                    .map(|(a, b, k)| Value::Tuple(vec![ex(a), ex(b), int(k)]))
                    .collect(),
            )
        }
        "simplify" => ex(simplify(&e())),
        "simplify_logic" => {
            let form = v.params.get("form").and_then(|f| f.as_str());
            let deep = flag(v, "deep").unwrap_or(true);
            let dontcare = (v.args.len() > 1).then(|| v.expr(1));
            ex(simplify_logic_dontcare(
                &e(),
                form,
                deep,
                false,
                dontcare.as_ref(),
            ))
        }
        "to_nnf" => ex(to_nnf(&e(), flag(v, "simplify").expect("simplify"))),
        "bool_map" => match bool_map(&e(), &v.expr(1)) {
            BoolMap::None => Value::None,
            BoolMap::False => Value::Bool(false),
            BoolMap::Empty => Value::Dict(Vec::new()),
            BoolMap::Map(e, map) => {
                let mut map: Vec<_> = map.iter().map(|(k, x)| (k.clone(), x.clone())).collect();
                map.sort_by_key(|(k, _)| testing::encode(k));
                let map = map.into_iter().map(|(k, x)| (ex(k), ex(x))).collect();
                Value::Tuple(vec![ex(e), Value::Dict(map)])
            }
        },
        "truth_table" => Value::List(
            truth_table(&e(), &exprs(v, 1))
                .into_iter()
                .map(|(t, r)| {
                    let t = t.into_iter().map(int).collect();
                    Value::Tuple(vec![Value::List(t), ex(r)])
                })
                .collect(),
        ),
        "linear_coeffs" => match linear::linear_coeffs(&e(), &exprs(v, 1)) {
            Some(cs) => list(cs),
            None => Value::Error("NonlinearError".into()),
        },
        _ => v.unknown_op(),
    }
}

#[test]
fn piece_matches_sympy() {
    run_partial("piece", 447, dispatch);
}
