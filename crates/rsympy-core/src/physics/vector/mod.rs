//! `sympy.physics.vector`: reference frames, vectors and points.

pub(crate) mod fieldfunctions;
pub(crate) mod frame;
pub(crate) mod functions;
pub(crate) mod point;

use crate::parsing::areas::Area;
use crate::parsing::instance::obj_by_id;
use crate::parsing::protocol::ObjectArea;
use crate::parsing::pyobj::Obj;

/// The `Basic` classes and the functions.
pub(crate) static AREA: Area = Area {
    call: |path, args| match path {
        frame::COORDINATE => Ok(frame::new_coordinate(args)),
        _ => Err(args),
    },
    attribute: |o, name| match o {
        Obj::Expr(e) if name == "frame" => {
            frame::coordinate_id(e).map(|(frame, _)| obj_by_id(frame))
        }
        _ => None,
    },
    eq: |a, b| {
        let id = |o: &Obj| o.as_expr().and_then(|e| frame::coordinate_id(&e));
        match (id(a), id(b)) {
            (None, None) => None,
            (a, b) => Some(a == b),
        }
    },
    ..Area::NONE
};

/// The classes that are not `Basic`.
pub(crate) static OBJECTS: ObjectArea = ObjectArea {
    prefix: "sympy.physics.vector.",
    method: |owner, name, obj, args| match owner {
        frame::FRAME => frame::method(name, obj, args),
        point::POINT => point::method(name, obj, args),
        _ => None,
    },
    property: |owner, name, obj| match owner {
        frame::FRAME => frame::property(name, obj),
        _ => None,
    },
    function: |path, args| {
        let (module, name) = path.rsplit_once('.')?;
        match module {
            "sympy.physics.vector.fieldfunctions" => fieldfunctions::function(name, args),
            "sympy.physics.vector.functions" if name == "dynamicsymbols" => {
                Some(functions::call_dynamicsymbols(args))
            }
            _ => None,
        }
    },
    ..ObjectArea::NONE
};
