//! `sympy.physics.vector`: reference frames, vectors and points.

pub(crate) mod dyadic;
pub(crate) mod functions;
pub(crate) mod printing;
mod text;
pub(crate) mod vector;

use crate::parsing::areas::Area;
use crate::parsing::protocol::ObjectArea;
use crate::parsing::pyobj::Obj;

/// The `Basic` classes and the functions.
pub(crate) static AREA: Area = Area { ..Area::NONE };

/// The classes that are not `Basic`, each ported in the module of its name.
pub(crate) static OBJECTS: ObjectArea = ObjectArea {
    prefix: "sympy.physics.vector.",
    method: |owner, name, obj, args| match owner {
        vector::VECTOR => vector::method(name, obj, args),
        dyadic::DYADIC => dyadic::method(name, obj, args),
        _ => None,
    },
    property: |owner, name, _| match owner {
        vector::VECTOR => vector::property(name),
        dyadic::DYADIC => dyadic::property(name),
        _ => None,
    },
    function: |path, args| {
        let (module, name) = path.rsplit_once('.')?;
        match module {
            "sympy.physics.vector.functions" => functions::function(name, args),
            "sympy.physics.vector.printing" => printing::function(name, args),
            _ => None,
        }
    },
    print: |owner, name, obj, print| match (owner, name) {
        (vector::VECTOR, "_sympystr") => Some(vector::sympystr(obj, print, true)),
        (vector::VECTOR, "_latex") => Some(vector::latex(obj, print)),
        (dyadic::DYADIC, "_sympystr") => Some(dyadic::sympystr(obj, print)),
        (dyadic::DYADIC, "_latex") => Some(dyadic::latex(obj, print)),
        _ => None,
    },
    pretty: |owner, obj, printer| (owner == vector::VECTOR).then(|| vector::pretty(obj, printer)),
    ..ObjectArea::NONE
};

/// `prec_to_dps(prec)`.
fn dps(prec: &Obj) -> i64 {
    match crate::parsing::eval::index(prec).and_then(|p| p.as_i64()) {
        Some(p) => rsympy_mpf::prec_to_dps(p),
        None => crate::error::not_ported("a precision of this type"),
    }
}
