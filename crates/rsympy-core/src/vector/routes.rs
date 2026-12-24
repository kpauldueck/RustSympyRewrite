//! The names, methods and operators of `sympy.vector` (see
//! `parsing::areas`): those of the classes are in `routes_core`, those of
//! the regions, operators, field functions and integrals in
//! `routes_fields`.

use crate::parsing::areas::Area;

use super::{routes_core, routes_fields};

pub(crate) static AREA: Area = Area {
    call: |target, args| {
        routes_fields::call(target, args).or_else(|args| (routes_core::AREA.call)(target, args))
    },
    method: |obj, name, args| {
        routes_fields::method(obj, name, args)
            .or_else(|args| (routes_core::AREA.method)(obj, name, args))
    },
    attribute: |obj, name| {
        routes_fields::attribute(obj, name).or_else(|| (routes_core::AREA.attribute)(obj, name))
    },
    binop: |op, a, b| (routes_core::AREA.binop)(op, a, b),
    unary: |op, a| (routes_core::AREA.unary)(op, a),
    eq: |a, b| (routes_core::AREA.eq)(a, b),
    subscript: |obj, index| (routes_core::AREA.subscript)(obj, index),
    contains: |obj, item| (routes_core::AREA.contains)(obj, item),
    iterate: |obj| (routes_core::AREA.iterate)(obj),
    call_object: |obj, args| (routes_core::AREA.call_object)(obj, args),
    ..Area::NONE
};
