//! Replays `oracle/diff/core_liealgebras.json`
//! (`oracle/gen_diff_liealgebras.py`).

use crate::common::{Value, Vector};
use rsympy_core::liealgebras::cartan_type::{CartanType, Count, cartan_type_str};
use rsympy_core::liealgebras::weyl_group::{self, ElementOrder, GroupOrder, Matrix};
use rsympy_core::liealgebras::{Coef, Root, root_system};
use rsympy_core::{ErrorKind, Expr, error};
use rsympy_num::Int;

fn int(i: i64) -> Value {
    Value::Int(Int::from(i))
}

fn float(x: f64) -> Value {
    Value::Float(format!("{x:?}"))
}

fn text(s: &str) -> Value {
    Value::Str(s.to_string())
}

fn root(r: &Root) -> Value {
    let coef = |c: &Coef| match c {
        Coef::Int(i) => Value::Int(i.clone()),
        Coef::Float(x) => float(*x),
        Coef::Expr(e) => Value::Expr(e.clone()),
    };
    Value::List(r.iter().map(coef).collect())
}

fn numbered(roots: &[Root]) -> Value {
    Value::Dict((1..).map(int).zip(roots.iter().map(root)).collect())
}

fn root_arg(v: &Value) -> Root {
    let Value::List(v) = v else {
        panic!("not a root: {v:?}")
    };
    let coef = |c: &Value| match c {
        Value::Int(i) => Coef::Int(i.clone()),
        Value::Float(x) => Coef::Float(x.parse().expect("a float")),
        Value::Expr(e) => Coef::Expr(e.clone()),
        c => panic!("not an entry: {c:?}"),
    };
    v.iter().map(coef).collect()
}

fn cartan_matrix(t: &CartanType) -> Value {
    let row = |r: Vec<i64>| {
        r.into_iter()
            .map(|i| Value::Expr(Expr::integer(i)))
            .collect()
    };
    Value::List(
        t.cartan_matrix()
            .into_iter()
            .map(|r| Value::List(row(r)))
            .collect(),
    )
}

fn matrix(m: Matrix) -> Value {
    let entry = |x| Value::Expr(Expr::from_rational(&x));
    let row = |r: Vec<_>| Value::List(r.into_iter().map(entry).collect());
    Value::List(m.into_iter().map(row).collect())
}

fn call(v: &Vector) -> Value {
    let small = |i: usize| v.int(i).as_i64().expect("small");
    let none = |what: &str| -> ! {
        error::raise(
            ErrorKind::AttributeError,
            format!("'NoneType' object has no attribute '{what}'"),
        )
    };
    let t = cartan_type_str(v.str(1)).unwrap_or_else(|| none(v.str(2)));
    match (v.str(0), v.str(2)) {
        (_, "cartan_matrix") => cartan_matrix(&t),
        (_, "dynkin_diagram") => text(&t.dynkin_diagram()),
        ("type", "rank") => int(t.rank()),
        ("type", "dimension") => int(t.dimension()),
        ("type", "roots") => int(t.roots()),
        ("type", "basis") => match t.basis() {
            Count::Int(i) => int(i),
            Count::Float(x) => float(x),
        },
        ("type", "positive_roots") => numbered(&t.positive_roots()),
        ("type", "highest_root") => root(&t.highest_root()),
        ("type", "lie_algebra") => text(&t.lie_algebra()),
        ("type", "simple_root") => t.simple_root(small(3)).map_or(Value::None, |r| root(&r)),
        ("type", "basic_root") => root(&t.basic_root(small(3), small(4))),
        ("roots", "simple_roots") => numbered(&root_system::simple_roots(&t)),
        ("roots", "all_roots") => numbered(&root_system::all_roots(&t)),
        ("roots", "root_space") => text(&root_system::root_space(&t)),
        ("roots", "add_simple_roots") => {
            root(&root_system::add_simple_roots(&t, small(3), small(4)))
        }
        ("roots", "add_as_roots") => {
            let sum = root_system::add_as_roots(&t, &root_arg(&v.args[3]), &root_arg(&v.args[4]));
            sum.map_or_else(
                || text("The sum of these two roots is not a root"),
                |r| root(&r),
            )
        }
        ("weyl", "generators") => {
            let names = weyl_group::generators(&t);
            Value::List(names.iter().map(|n| text(n)).collect())
        }
        ("weyl", "group_order") => match weyl_group::group_order(&t) {
            GroupOrder::Int(i) => int(i),
            GroupOrder::Mpf(x) => Value::List(vec![
                int(i64::from(x.sign)),
                Value::Int(x.man.clone()),
                int(x.e()),
                int(x.bc),
            ]),
        },
        ("weyl", "group_name") => text(&weyl_group::group_name(&t)),
        ("weyl", "coxeter_diagram") => text(&weyl_group::coxeter_diagram(&t)),
        ("weyl", "matrix_form") => matrix(weyl_group::matrix_form(&t, v.str(3))),
        ("weyl", "element_order") => match weyl_group::element_order(&t, v.str(3)) {
            ElementOrder::Int(n) => Value::Int(Int::from(n)),
            ElementOrder::Float(x) => float(x),
        },
        _ => v.unknown_op(),
    }
}

#[test]
fn liealgebras_match_sympy() {
    crate::common::run("liealgebras", |v| match v.op.as_str() {
        "new" => cartan_type_str(v.str(0)).map_or(Value::None, |t| {
            Value::List(vec![text(t.series.letter()), int(t.n)])
        }),
        "call" => call(v),
        _ => v.unknown_op(),
    });
}
