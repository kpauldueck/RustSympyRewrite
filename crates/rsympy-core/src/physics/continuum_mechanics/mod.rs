//! `sympy.physics.continuum_mechanics`: beams, trusses, cables and arches.
//!
//! The classes keep Python's attributes (`_loads`, ...) in the order Python
//! sets them. What they compute goes through `solve`, `linsolve`, `limit`
//! and `integrate` by name.

mod arch;
mod beam;
mod beam3d;
mod cable;
mod drawing;
mod truss;

use crate::parsing::areas::Area;
use crate::parsing::protocol::ObjectArea;
use crate::parsing::pyobj::Obj;
use crate::physics::pyval::v;

/// The `Basic` classes and the functions.
pub(crate) static AREA: Area = Area { ..Area::NONE };

const PATH: &str = "sympy.physics.continuum_mechanics.";

/// The classes that are not `Basic`.
pub(crate) static OBJECTS: ObjectArea = ObjectArea {
    prefix: PATH,
    method: |owner, name, obj, args| {
        let me = v(Obj::Inst(obj.clone()));
        let class = owner.strip_prefix(PATH)?;
        if let Some(x) = drawing::method(class, &me, name, args) {
            return Some(x.0);
        }
        match class {
            "arch.Arch" => arch::method(&me, name, args),
            "beam.Beam" => beam::method(&me, name, args),
            "beam.Beam3D" => beam3d::method(&me, name, args),
            "cable.Cable" => cable::method(&me, name, args),
            "truss.Truss" => truss::method(&me, name, args),
            _ => None,
        }
        .map(|x| x.0)
    },
    property: |owner, name, obj| {
        let me = v(Obj::Inst(obj.clone()));
        match owner.strip_prefix(PATH)? {
            "arch.Arch" => arch::property(&me, name),
            "beam.Beam" | "beam.Beam3D" => beam::property(&me, name),
            "cable.Cable" | "truss.Truss" => Some(me.attr(&format!("_{name}"))),
            _ => None,
        }
        .map(|x| x.0)
    },
    set_property: |owner, name, obj, value| {
        let me = v(Obj::Inst(obj.clone()));
        beam::set_property(owner.strip_prefix(PATH)?, &me, name, &v(value))
    },
    ..ObjectArea::NONE
};
