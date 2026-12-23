//! `sympy.physics.mechanics`: classical mechanics.

pub(crate) mod wrapping_geometry;

use crate::parsing::areas::Area;
use crate::parsing::objects::ObjectArea;

/// The `Basic` classes and the functions.
pub(crate) static AREA: Area = Area { ..Area::NONE };

/// The classes that are not `Basic`.
pub(crate) static OBJECTS: ObjectArea = ObjectArea {
    prefix: "sympy.physics.mechanics.",
    method: wrapping_geometry::method,
    property: wrapping_geometry::property,
    set_property: wrapping_geometry::set_property,
    ..ObjectArea::NONE
};
