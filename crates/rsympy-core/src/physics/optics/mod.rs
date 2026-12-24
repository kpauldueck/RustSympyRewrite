//! `sympy.physics.optics`: optics.

mod gaussopt;
mod medium;
mod polarization;
mod ray_matrix;
mod utils;
mod waves;

use crate::generated::ClassId as C;
use crate::parsing::areas::Area;
use crate::parsing::ast::Kind;
use crate::parsing::eval::Args;
use crate::parsing::protocol::ObjectArea;
use crate::parsing::pyobj::Obj;
use crate::physics::pyval::v;

/// The `Basic` classes and the functions.
pub(crate) static AREA: Area = Area {
    call,
    method: |obj, name, args| match obj {
        Obj::Expr(e) if e.is_cls(C::TWave) && name == "rewrite" => Ok(waves::rewrite(e, args)),
        _ => Err(args),
    },
    attribute: |obj, name| {
        let e = obj.as_expr()?;
        match e.cls() {
            C::MediumN | C::MediumPP => medium::attribute(e, name),
            C::TWave => waves::attribute(e, name),
            C::BeamParameter => gaussopt::attribute(e, name),
            _ => None,
        }
    },
    binop: waves::binop,
    unary: |op, obj| match obj {
        Obj::Expr(e) if e.is_cls(C::TWave) && op == Kind::USub => Some(waves::neg(e)),
        _ => None,
    },
    text: |e, _| e.is_cls(C::TWave).then(|| waves::text(e)),
    ..Area::NONE
};

/// The classes that are not `Basic`.
pub(crate) static OBJECTS: ObjectArea = ObjectArea {
    prefix: "sympy.physics.optics.",
    class_method: ray_matrix::class_method,
    property: |_, name, obj| ray_matrix::property(name, &v(Obj::Inst(obj.clone()))),
    method: |_, name, obj, args| match (name, args.pos.as_slice()) {
        ("__mul__", [other]) => Some(ray_matrix::mul(&v(Obj::Inst(obj.clone())), &v(other)).0),
        _ => None,
    },
    ..ObjectArea::NONE
};

fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    let Some(path) = target.strip_prefix("sympy.physics.optics.") else {
        return Err(args);
    };
    Ok(match path.split_once('.') {
        Some(("medium", "Medium")) => medium::new(args),
        Some(("medium", "MediumN")) => {
            let [name, n] = args.bind(["name", "n"], 2);
            medium::raw(C::MediumN, [name, n])
        }
        Some(("medium", "MediumPP")) => {
            let [name, e, mu] = args.bind(["name", "permittivity", "permeability"], 3);
            medium::raw(C::MediumPP, [name, e, mu])
        }
        Some(("waves", "TWave")) => waves::new(args),
        Some(("gaussopt", "BeamParameter")) => gaussopt::new_beam(args),
        Some(("gaussopt", name)) => return gaussopt::function(name, args),
        Some(("utils", name)) => return utils::function(name, args),
        Some(("polarization", name)) => return polarization::function(name, args),
        _ => return Err(args),
    })
}
