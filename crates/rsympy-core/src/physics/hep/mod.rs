//! `sympy.physics.hep`: gamma matrices.

mod gamma_matrices;

use crate::parsing::areas::Area;
use crate::parsing::protocol::ObjectArea;

/// The `Basic` classes and the functions.
pub(crate) static AREA: Area = Area {
    call: |target, args| match target.strip_prefix("sympy.physics.hep.gamma_matrices.") {
        Some(name) => gamma_matrices::call(name, args),
        None => Err(args),
    },
    ..Area::NONE
};

/// The classes that are not `Basic`.
pub(crate) static OBJECTS: ObjectArea = ObjectArea {
    prefix: "sympy.physics.hep.",
    ..ObjectArea::NONE
};
