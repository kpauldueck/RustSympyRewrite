//! What the evaluator asks `sympy.physics` for its `Basic` classes and its
//! functions (see [`crate::parsing::areas`]).

use crate::parsing::areas::Area;

pub(crate) static AREA: Area = Area { ..Area::NONE };
