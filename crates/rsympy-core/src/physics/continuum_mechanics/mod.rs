//! `sympy.physics.continuum_mechanics`: beams, trusses, cables and arches.

use crate::parsing::areas::Area;
use crate::parsing::objects::ObjectArea;

/// The `Basic` classes and the functions.
pub(crate) static AREA: Area = Area { ..Area::NONE };

/// The classes that are not `Basic`.
pub(crate) static OBJECTS: ObjectArea = ObjectArea {
    prefix: "sympy.physics.continuum_mechanics.",
    ..ObjectArea::NONE
};
