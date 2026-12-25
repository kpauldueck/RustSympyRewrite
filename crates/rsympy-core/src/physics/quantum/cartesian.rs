//! `sympy.physics.quantum.cartesian`: position and momentum in one and
//! three dimensions.

use super::constants::hbar;
use super::{
    Module, Options, call, class_id, class_obj, construct, construct_with, expr, option,
    pop_option, qexpr,
};
use crate::error::not_ported;
use crate::expr::Expr;
use crate::functions::misc::sqrt;
use crate::functions::{call as apply, exp};
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::parsing::Obj;
use crate::parsing::eval::{Args, type_error};
use crate::printing::str::sstr;

pub(super) static MODULE: Module = Module {
    name: "cartesian",
    method,
    class_method,
    ..Module::NONE
};

/// `L2(Interval(S.NegativeInfinity, S.Infinity))`
pub(crate) fn whole_line() -> Expr {
    crate::construct::raw(C::L2, vec![crate::sets::whole_interval()])
}

fn delta(x: &Expr) -> Expr {
    apply(C::DiracDelta, vec![x.clone()])
}

/// `exp(sign*I*x*p/hbar)/sqrt(2*pi*hbar)`
fn plane_wave(sign: i64, x: &Expr, p: &Expr) -> Expr {
    let i = if sign < 0 {
        ops::neg(&s::imaginary_unit())
    } else {
        s::imaginary_unit()
    };
    let e = ops::div(&ops::mul(&ops::mul(&i, x), p), &hbar());
    let two_pi_hbar = ops::mul(&ops::mul(&Expr::integer(2), &s::pi()), &hbar());
    ops::div(&exp(&e), &sqrt(&two_pi_hbar, None))
}

fn method(class: &str, name: &str, e: &Expr, a: &Args) -> Option<Obj> {
    let label = |i: usize| qexpr::label(e)[i].clone();
    let get = |x: &Expr, name: &str| expr(call(x, name, vec![], &vec![]));
    let arg = || expr(a.pos[0].clone());
    // ket.<coordinate>*ket
    let times = |name: &str| {
        let ket = arg();
        ops::mul(&get(&ket, name), &ket)
    };
    // the operator that is the derivative in the other basis
    let derivative = |sign: &Expr, coordinate: &str| {
        let index = option(&a.kw, "index")
            .cloned()
            .unwrap_or(Obj::Int(1.into()));
        let states = call(
            &arg(),
            "_enumerate_state",
            vec![Obj::Int(2.into())],
            &vec![("start_index".into(), index)],
        );
        let v: Vec<Expr> = super::items(&states)
            .into_iter()
            .map(|k| get(&expr(k), coordinate))
            .collect();
        let d = construct(C::DifferentialOperator, &[v[0].clone()]);
        let d = ops::mul(&d, &delta(&ops::sub(&v[0], &v[1])));
        ops::mul(&ops::mul(sign, &hbar()), &d)
    };
    Some(Obj::Expr(match (class, name) {
        ("XOp", "_eval_commutator_PxOp") => {
            a.no_more_keywords();
            ops::mul(&s::imaginary_unit(), &hbar())
        }
        ("XOp", "_apply_operator_XKet") => times("position"),
        ("XOp", "_apply_operator_PositionKet3D") => times("position_x"),
        ("YOp", "_apply_operator_PositionKet3D") => times("position_y"),
        ("ZOp", "_apply_operator_PositionKet3D") => times("position_z"),
        ("PxOp", "_apply_operator_PxKet") => times("momentum"),
        ("XOp", "_represent_PxKet") => derivative(&s::imaginary_unit(), "momentum"),
        ("PxOp", "_represent_XKet") => derivative(&ops::neg(&s::imaginary_unit()), "position"),

        ("XKet" | "PositionState3D" | "PxKet", "_state_to_operators") => {
            let Some(cls) = class_id(&a.pos[0]) else {
                type_error("object.__new__(X): X is not a type object")
            };
            let labels = vec![Obj::str(&uppercase(&label(0)))];
            return Some(construct_with(cls, &super::args(labels, &a.kw)));
        }
        ("XKet" | "XBra", "position") => label(0),
        ("PxKet" | "PxBra", "momentum") => label(0),
        ("PositionState3D", "position_x") => label(0),
        ("PositionState3D", "position_y") => label(1),
        ("PositionState3D", "position_z") => label(2),
        ("XKet" | "PxKet", "_enumerate_state") => {
            return Some(Obj::list(enumerate(e, &a.pos[0], &a.kw)));
        }
        ("XKet", "_eval_innerproduct_XBra") => {
            delta(&ops::sub(&label(0), &get(&arg(), "position")))
        }
        ("XKet", "_eval_innerproduct_PxBra") => plane_wave(-1, &label(0), &get(&arg(), "momentum")),
        ("PxKet", "_eval_innerproduct_XBra") => plane_wave(1, &label(0), &get(&arg(), "position")),
        ("PxKet", "_eval_innerproduct_PxBra") => {
            delta(&ops::sub(&label(0), &get(&arg(), "momentum")))
        }
        ("PositionKet3D", "_eval_innerproduct_PositionBra3D") => {
            let bra = arg();
            ["position_x", "position_y", "position_z"]
                .iter()
                .map(|n| delta(&ops::sub(&get(e, n), &get(&bra, n))))
                .reduce(|x, y| ops::mul(&x, &y))?
        }
        _ => return None,
    }))
}

/// `_enumerate_continuous_1D(state, num_states, **options)`: the state with
/// `_1`, `_2`, ... after its label.
fn enumerate(state: &Expr, num: &Obj, options: &Options) -> Vec<Obj> {
    let mut options = options.clone();
    let int = |o: &Obj| {
        crate::parsing::eval::index(o)
            .and_then(|i| i.as_i64())
            .unwrap_or_else(|| not_ported("_enumerate_continuous_1D with this number"))
    };
    let mut list: Vec<i64> = pop_option(&mut options, "index_list")
        .map(|l| super::items(&l).iter().map(int).collect())
        .unwrap_or_default();
    if list.is_empty() {
        let start = pop_option(&mut options, "start_index").map_or(1, |o| int(&o));
        list = (start..start + int(num)).collect();
    }
    let label = sstr(state.arg(0));
    list.iter()
        .map(|i| {
            let name = Obj::str(&format!("{label}_{i}"));
            construct_with(state.cls(), &super::args(vec![name], &options))
        })
        .collect()
}

/// `_uppercase_labels(e)[0]`: only the first letter.
fn uppercase(label: &Expr) -> String {
    let s = sstr(label);
    let mut c = s.chars();
    let first: String = c.next().expect("not empty").to_uppercase().collect();
    first + c.as_str()
}

fn class_method(class: &str, name: &str, cls: C, a: &Args) -> Option<Obj> {
    let default = |v: &[&str]| Obj::tuple(v.iter().map(|x| Obj::str(x)).collect());
    Some(match (class, name) {
        ("XOp" | "YOp" | "ZOp" | "PxOp", "_eval_hilbert_space") => Obj::Expr(whole_line()),
        ("XOp", "default_args") => default(&["X"]),
        ("YOp", "default_args") => default(&["Y"]),
        ("ZOp", "default_args") => default(&["Z"]),
        ("PxOp", "default_args") => default(&["Px"]),
        ("XKet" | "XBra", "default_args") => default(&["x"]),
        ("PxKet" | "PxBra", "default_args") => default(&["px"]),
        ("PositionState3D", "default_args") => default(&["x", "y", "z"]),
        ("XKet", "dual_class") => class_obj(C::XBra),
        ("XBra", "dual_class") => class_obj(C::XKet),
        ("PxKet", "dual_class") => class_obj(C::PxBra),
        ("PxBra", "dual_class") => class_obj(C::PxKet),
        ("PositionKet3D", "dual_class") => class_obj(C::PositionBra3D),
        ("PositionBra3D", "dual_class") => class_obj(C::PositionKet3D),
        ("XKet" | "PositionState3D" | "PxKet", "_operators_to_state") => {
            let ops = match &a.pos[0] {
                Obj::Set(v) if v.len() == 1 => v.to_vec().remove(0),
                // (the labels come in the order of a Python set)
                Obj::Set(_) => not_ported("_lowercase_labels of a set"),
                o => o.clone(),
            };
            let label = qexpr::label(&expr(ops))[0].clone();
            let labels = vec![Obj::str(&sstr(&label).to_lowercase())];
            construct_with(cls, &super::args(labels, &a.kw))
        }
        _ => return None,
    })
}

/// `XOp('X')` and the like: the module's `X`, `Px`.
pub(crate) fn op(cls: C, label: &str) -> Expr {
    crate::construct::raw(cls, vec![crate::symbol::symbol(label)])
}
