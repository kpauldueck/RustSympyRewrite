//! The functions, methods and attributes of `sympy.integrals`,
//! `sympy.concrete`, `sympy.holonomic`, `hyperexpand` and `gammasimp` by
//! name: [`super::routes`] for those packages, one module for each area.
//!
//! In each area, `call_function` gives the arguments back when the name is
//! not one of its own, and `METHODS` lists the methods it adds with a test
//! for the objects that have them.

use crate::expr::Expr;

use super::eval::Args;
use super::pyobj::Obj;

mod concrete;
mod holonomic;
mod hyper;
mod integrals;
mod manual;
mod meijer;
mod quad;
mod risch;
mod transforms;

/// A method: its name and the objects that have it here.
type Method = (&'static str, fn(&Expr) -> bool);

/// An area: its functions, methods and attributes.
struct Area {
    functions: fn(&str, Args) -> Result<Obj, Args>,
    methods: &'static [Method],
    call_method: fn(&Expr, &str, Args) -> Obj,
    attribute: fn(&Expr, &str) -> Option<Obj>,
}

const AREAS: &[Area] = &[
    Area {
        functions: concrete::call_function,
        methods: concrete::METHODS,
        call_method: concrete::call_method,
        attribute: concrete::attribute,
    },
    Area {
        functions: holonomic::call_function,
        methods: holonomic::METHODS,
        call_method: holonomic::call_method,
        attribute: holonomic::attribute,
    },
    Area {
        functions: hyper::call_function,
        methods: hyper::METHODS,
        call_method: hyper::call_method,
        attribute: hyper::attribute,
    },
    Area {
        functions: integrals::call_function,
        methods: integrals::METHODS,
        call_method: integrals::call_method,
        attribute: integrals::attribute,
    },
    Area {
        functions: manual::call_function,
        methods: manual::METHODS,
        call_method: manual::call_method,
        attribute: manual::attribute,
    },
    Area {
        functions: meijer::call_function,
        methods: meijer::METHODS,
        call_method: meijer::call_method,
        attribute: meijer::attribute,
    },
    Area {
        functions: quad::call_function,
        methods: quad::METHODS,
        call_method: quad::call_method,
        attribute: quad::attribute,
    },
    Area {
        functions: risch::call_function,
        methods: risch::METHODS,
        call_method: risch::call_method,
        attribute: risch::attribute,
    },
    Area {
        functions: transforms::call_function,
        methods: transforms::METHODS,
        call_method: transforms::call_method,
        attribute: transforms::attribute,
    },
];

pub(super) fn call_function(target: &str, mut args: Args) -> Result<Obj, Args> {
    for area in AREAS {
        args = match (area.functions)(target, args) {
            Ok(o) => return Ok(o),
            Err(args) => args,
        };
    }
    Err(args)
}

fn area_of(e: &Expr, name: &str) -> Option<&'static Area> {
    AREAS
        .iter()
        .find(|a| a.methods.iter().any(|(n, has)| *n == name && has(e)))
}

/// Whether some object has the method `name` here.
pub(super) fn has_method(name: &str) -> bool {
    AREAS
        .iter()
        .any(|a| a.methods.iter().any(|(n, _)| *n == name))
}

/// Whether [`call_method`] knows the method `name` of `e`.
pub(super) fn is_method_of(e: &Expr, name: &str) -> bool {
    area_of(e, name).is_some()
}

pub(super) fn call_method(e: &Expr, name: &str, args: Args) -> Obj {
    let area = area_of(e, name).expect("is_method_of");
    (area.call_method)(e, name, args)
}

pub(super) fn attribute(e: &Expr, name: &str) -> Option<Obj> {
    AREAS.iter().find_map(|a| (a.attribute)(e, name))
}

/// `e(*args)`, for the instances here that can be called.
pub(super) fn call_object(e: &Expr, args: &Args) -> Option<Obj> {
    hyper::call_object(e, args)
}

/// `cls.name` for a class method.
pub(super) fn class_method(target: &str, name: &str) -> Option<Obj> {
    hyper::class_method(target, name)
}
