//! `sympy.physics.vector`: reference frames, vectors and points.

pub(crate) mod dyadic;
pub(crate) mod fieldfunctions;
pub(crate) mod frame;
pub(crate) mod functions;
pub(crate) mod point;
pub(crate) mod printing;
mod text;
// (SymPy's name)
#[allow(clippy::module_inception)]
pub(crate) mod vector;

use crate::parsing::areas::Area;
use crate::parsing::protocol::ObjectArea;
use crate::parsing::pyobj::Obj;

/// The `Basic` classes and the functions.
pub(crate) static AREA: Area = Area {
    call: |path, args| match path {
        frame::COORDINATE => Ok(frame::new_coordinate(args)),
        _ => Err(args),
    },
    attribute: |o, name| match o {
        Obj::Expr(e) => frame::coordinate_attribute(e, name),
        Obj::Entry(e) if e.target == functions::DYNAMICSYMBOLS => match name {
            "_t" => Some(functions::time()),
            "_str" => Some(Obj::str(&functions::mark())),
            _ => None,
        },
        _ => None,
    },
    eq: |a, b| {
        let id = |o: &Obj| o.as_expr().and_then(frame::coordinate_id);
        match (id(a), id(b)) {
            (None, None) => None,
            (a, b) => Some(a == b),
        }
    },
    ..Area::NONE
};

/// The classes that are not `Basic`, each ported in the module of its name.
pub(crate) static OBJECTS: ObjectArea = ObjectArea {
    prefix: "sympy.physics.vector.",
    method: |owner, name, obj, args| match owner {
        frame::FRAME => frame::method(name, obj, args),
        point::POINT => point::method(name, obj, args),
        vector::VECTOR => vector::method(name, obj, args),
        dyadic::DYADIC => dyadic::method(name, obj, args),
        _ => None,
    },
    property: |owner, name, obj| match owner {
        frame::FRAME => frame::property(name, obj),
        vector::VECTOR => vector::property(name),
        dyadic::DYADIC => dyadic::property(name),
        _ => None,
    },
    function: |path, args| {
        let (module, name) = path.rsplit_once('.')?;
        match module {
            "sympy.physics.vector.functions" => functions::function(name, args),
            "sympy.physics.vector.dyadic" => dyadic::function(name, args),
            "sympy.physics.vector.vector" => vector::function(name, args),
            "sympy.physics.vector.printing" => printing::function(name, args),
            "sympy.physics.vector.frame" if name == "_check_frame" => {
                let [other] = args.bind(["other"], 1);
                frame::check_frame(&other?);
                Some(Obj::None)
            }
            "sympy.physics.vector.fieldfunctions" => fieldfunctions::function(name, args),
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
    pretty: |owner, obj, printer| match owner {
        vector::VECTOR => Some(vector::pretty(obj, printer)),
        // (its `_pretty` gives an object that only has a `render`, which
        // `PrettyPrinter.doprint` asks for)
        dyadic::DYADIC => crate::error::raise(
            crate::error::ErrorKind::AttributeError,
            "'Fake' object has no attribute 'height'",
        ),
        _ => None,
    },
    ..ObjectArea::NONE
};

/// `prec_to_dps(prec)`.
fn dps(prec: &Obj) -> i64 {
    match crate::parsing::eval::index(prec).and_then(|p| p.as_i64()) {
        Some(p) => rsympy_mpf::prec_to_dps(p),
        None => crate::error::not_ported("a precision of this type"),
    }
}
