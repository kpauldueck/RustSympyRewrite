//! `sympy.physics.vector`: reference frames, vectors and points.

pub(crate) mod functions;

use crate::parsing::areas::Area;
use crate::parsing::protocol::ObjectArea;

/// The `Basic` classes and the functions.
pub(crate) static AREA: Area = Area { ..Area::NONE };

/// The classes that are not `Basic`.
pub(crate) static OBJECTS: ObjectArea = ObjectArea {
    prefix: "sympy.physics.vector.",
    function: |path, args| match path {
        "sympy.physics.vector.functions.dynamicsymbols" => {
            Some(functions::call_dynamicsymbols(args))
        }
        _ => None,
    },
    ..ObjectArea::NONE
};
