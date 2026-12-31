//! `sympy.physics.mechanics.loads`: `Force`, `Torque` and `gravity`.

use std::rc::Rc;

use crate::error::{ErrorKind, raise};
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, type_error, type_name};
use crate::parsing::instance::Inst;
use crate::parsing::protocol::{getattr, isinstance};
use crate::parsing::pyobj::Obj;
use crate::physics::py;

const BASE: &str = "sympy.physics.mechanics.loads.LoadBase";
/// The namedtuple that `LoadBase` is made from.
const NAMED: &str = "sympy.physics.mechanics.loads.LoadBase#tuple";
pub(crate) const FORCE: &str = "sympy.physics.mechanics.loads.Force";
pub(crate) const TORQUE: &str = "sympy.physics.mechanics.loads.Torque";
pub(crate) const BODY: &str = "sympy.physics.mechanics.body_base.BodyBase";
pub(crate) const POINT: &str = "sympy.physics.vector.point.Point";
pub(crate) const FRAME: &str = "sympy.physics.vector.frame.ReferenceFrame";
pub(crate) const VECTOR: &str = "sympy.physics.vector.vector.Vector";

/// `Force.__new__` and `Torque.__new__`.
pub(crate) fn class_method(owner: &str, name: &str, cls: &str, args: &mut Args) -> Option<Obj> {
    let (names, body_attribute, location_class) = match (owner, name) {
        (NAMED, "__new__") => {
            let fields = args.bind(["location", "vector"], 2);
            let fields = fields.map(|v| v.expect("required")).to_vec();
            return Some(Obj::Inst(Inst::with_base(cls, Obj::tuple(fields))));
        }
        (FORCE, "__new__") => (["point", "force"], "masscenter", POINT),
        (TORQUE, "__new__") => (["frame", "torque"], "frame", FRAME),
        _ => return None,
    };
    let [location, vector] = args.bind(names, 2).map(|v| v.expect("required"));
    let location = match &location {
        Obj::Inst(i) if i.is_instance(BODY) => getattr(i, body_attribute),
        _ => location,
    };
    if !isinstance(&location, location_class) {
        type_error(format!("the location should be a {location_class}."));
    }
    if !isinstance(&vector, VECTOR) {
        type_error("the load's vector should be a Vector.");
    }
    Some(Obj::Inst(Inst::with_base(
        cls,
        Obj::tuple(vec![location, vector]),
    )))
}

/// The methods of the three classes.
pub(crate) fn method(owner: &str, name: &str, obj: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    let show = |a: &str, b: &str| {
        Obj::str(&format!(
            "{}({a}={}, {b}={})",
            obj.class.name(),
            py::str(&getattr(obj, a)),
            py::str(&getattr(obj, b))
        ))
    };
    Some(match (owner, name) {
        (BASE, "__add__" | "__radd__" | "__mul__" | "__rmul__") => {
            let [other] = args.bind(["other"], 1);
            type_error(format!(
                "unsupported operand type(s): '{}' and '{}'",
                obj.class.name(),
                type_name(&other.expect("required"))
            ))
        }
        (NAMED, "__repr__") => show("location", "vector"),
        (FORCE, "__repr__") => show("point", "force"),
        (TORQUE, "__repr__") => show("frame", "torque"),
        _ => return None,
    })
}

pub(crate) fn property(owner: &str, name: &str, obj: &Rc<Inst>) -> Option<Obj> {
    let field = match (owner, name) {
        (FORCE, "point") | (TORQUE, "frame") => "location",
        (FORCE, "force") | (TORQUE, "torque") => "vector",
        _ => return None,
    };
    Some(getattr(obj, field))
}

/// `gravity(acceleration, *bodies)`.
fn gravity(args: &mut Args) -> Obj {
    let mut pos = std::mem::take(&mut args.pos);
    args.no_more_keywords();
    if pos.is_empty() {
        type_error("gravity() missing 1 required positional argument: 'acceleration'");
    }
    let acceleration = pos.remove(0);
    let force = |body: &Obj| {
        if !isinstance(body, BODY) {
            type_error(format!("{} is not a body type", type_name(body)));
        }
        let weight = dispatch::binary("*", &dispatch::attribute(body, "mass"), &acceleration);
        py::new(FORCE, [&dispatch::attribute(body, "masscenter"), &weight])
    };
    Obj::list(pos.iter().map(force).collect())
}

/// `_parse_load(load)`: a load, or a tuple that stands for one.
pub(crate) fn parse_load(load: &Obj) -> Obj {
    if isinstance(load, BASE) {
        return load.clone();
    }
    let Obj::Tuple(t) = load else {
        type_error(format!(
            "Load type {} not recognized as a load. It should be a Force, Torque or tuple.",
            type_name(load)
        ))
    };
    let [location, vector] = &t[..] else {
        raise(ErrorKind::ValueError, "a load should have a length of 2.")
    };
    if isinstance(location, POINT) {
        py::new(FORCE, [location, vector])
    } else if isinstance(location, FRAME) {
        py::new(TORQUE, [location, vector])
    } else {
        raise(
            ErrorKind::ValueError,
            "Load not recognized. The load location should either be a Point or a \
             ReferenceFrame.",
        )
    }
}

pub(crate) fn function(path: &str, args: &mut Args) -> Option<Obj> {
    Some(match path {
        "sympy.physics.mechanics.loads.gravity" => gravity(args),
        "sympy.physics.mechanics.loads._parse_load" => {
            let [load] = args.bind(["load"], 1);
            parse_load(&load.expect("required"))
        }
        _ => return None,
    })
}
