//! `sympy.physics.hep`: gamma matrices.

use crate::parsing::areas::Area;
use crate::parsing::protocol::ObjectArea;

/// The `Basic` classes and the functions.
pub(crate) static AREA: Area = Area { ..Area::NONE };

/// The classes that are not `Basic`.
pub(crate) static OBJECTS: ObjectArea = ObjectArea {
    prefix: "sympy.physics.hep.",
    ..ObjectArea::NONE
};
