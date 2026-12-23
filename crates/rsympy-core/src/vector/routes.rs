//! The names, methods and operators of `sympy.vector` (see
//! `parsing::areas`).

use crate::parsing::areas::Area;

use super::routes_fields;

pub(crate) static AREA: Area = Area {
    call: routes_fields::call,
    method: routes_fields::method,
    attribute: routes_fields::attribute,
    ..Area::NONE
};
