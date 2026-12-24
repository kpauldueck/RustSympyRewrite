//! `sympy.physics.quantum.anticommutator`: `AntiCommutator`.

use std::cmp::Ordering;

use super::commutator::{commutes, evaluate, pair_kind, pull_out, two_args};
use super::{Module, Printer, construct, doit};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::parsing::Obj;
use crate::parsing::eval::Args;
use crate::physics::quantum::dagger::dagger;

pub(super) static MODULE: Module = Module {
    name: "anticommutator",
    method,
    class_method,
    print: printing,
    ..Module::NONE
};

fn class_method(class: &str, name: &str, cls: C, a: &Args) -> Option<Obj> {
    if (class, name) != ("AntiCommutator", "__new__") {
        return None;
    }
    let Some((x, y)) = two_args(class, a) else {
        return Some(Obj::Expr(s::zero()));
    };
    let two = Expr::integer(2);
    Some(Obj::Expr(if x == y {
        ops::mul(&two, &ops::pow(&x, &two))
    } else if commutes(&x, &y) {
        ops::mul(&ops::mul(&two, &x), &y)
    } else if let Some(v) = pull_out(cls, &x, &y) {
        // [xA,yB]  ->  xy*[A,B]
        v
    } else if crate::compare::compare_method(&x, &y) == Ordering::Greater {
        // Canonical ordering of arguments
        construct(cls, &[y, x])
    } else {
        crate::construct::raw(cls, vec![x, y])
    }))
}

fn method(class: &str, name: &str, e: &Expr, a: &Args) -> Option<Obj> {
    if class != "AntiCommutator" {
        return None;
    }
    let (x, y) = (e.arg(0), e.arg(1));
    Some(match name {
        "kind" => pair_kind(e).to_obj(),
        "doit" => Obj::Expr(
            evaluate("_eval_anticommutator", x, y, 1, &a.kw)
                .unwrap_or_else(|| doit(&ops::add(&ops::mul(x, y), &ops::mul(y, x)), &a.kw)),
        ),
        "_eval_adjoint" => Obj::Expr(construct(C::AntiCommutator, &[dagger(x), dagger(y)])),
        _ => return None,
    })
}

fn printing(class: &str, name: &str, e: &Expr, p: &Printer) -> Option<String> {
    if class != "AntiCommutator" {
        return None;
    }
    let (x, y) = (p.print(e.arg(0)), p.print(e.arg(1)));
    Some(match name {
        "_sympyrepr" => format!("{}({x},{y})", e.class_name()),
        "_sympystr" => format!("{{{x},{y}}}"),
        "_latex" => format!(r"\left\{{{x},{y}\right\}}"),
        _ => return None,
    })
}
