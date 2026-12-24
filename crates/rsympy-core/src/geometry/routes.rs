//! The names, methods and operators of `sympy.geometry` (see
//! `parsing::areas`): [`super::routes_a`] has those of entity, point, line,
//! plane and util, [`super::routes_b`] those of ellipse, polygon, parabola
//! and curve.

use super::{routes_a as a, routes_b as b};
use crate::parsing::areas::Area;

pub(crate) static AREA: Area = Area {
    call: |t, args| (b::AREA.call)(t, args).or_else(|args| (a::AREA.call)(t, args)),
    method: |o, n, args| (b::AREA.method)(o, n, args).or_else(|args| (a::AREA.method)(o, n, args)),
    attribute: |o, n| (b::AREA.attribute)(o, n).or_else(|| (a::AREA.attribute)(o, n)),
    binop: |k, x, y| (b::AREA.binop)(k, x, y).or_else(|| (a::AREA.binop)(k, x, y)),
    unary: |k, x| (b::AREA.unary)(k, x).or_else(|| (a::AREA.unary)(k, x)),
    eq: |x, y| (b::AREA.eq)(x, y).or_else(|| (a::AREA.eq)(x, y)),
    subscript: |x, y| (b::AREA.subscript)(x, y).or_else(|| (a::AREA.subscript)(x, y)),
    contains: |x, y| (b::AREA.contains)(x, y).or_else(|| (a::AREA.contains)(x, y)),
    iterate: |x| (b::AREA.iterate)(x).or_else(|| (a::AREA.iterate)(x)),
    call_object: |o, args| {
        (b::AREA.call_object)(o, args).or_else(|args| (a::AREA.call_object)(o, args))
    },
    len: |o| (a::AREA.len)(o).or_else(|| (b::AREA.len)(o)),
    ..Area::NONE
};
