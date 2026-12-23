//! The names, methods and operators of `sympy.stats` (see
//! `parsing::areas`).

use crate::parsing::areas::Area;

pub(crate) static AREA: Area = Area {
    call: |target, args| (super::routes_symbolic::AREA.call)(target, args),
    method: |obj, name, args| (super::routes_symbolic::AREA.method)(obj, name, args),
    attribute: |obj, name| (super::routes_symbolic::AREA.attribute)(obj, name),
    ..Area::NONE
};
