//! `sympy.physics.mechanics.body`: `Body`, a rigid body or a particle with
//! the loads on it.

use std::rc::Rc;

use crate::error::{ErrorKind, raise};
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, type_error};
use crate::parsing::instance::Inst;
use crate::parsing::protocol::{getattr, setattr};
use crate::parsing::pyobj::Obj;
use crate::physics::mechanics::body_base;
use crate::physics::mechanics::inertia::{DYADIC, INERTIA};
use crate::physics::mechanics::joint::given;
use crate::physics::mechanics::loads::{FRAME, POINT, VECTOR};
use crate::physics::mechanics::particle::{self, PARTICLE};
use crate::physics::mechanics::rigidbody::{self, RIGID_BODY};
use crate::physics::pyval::{V, args, call, tup, v};

pub(crate) const BODY_CLASS: &str = "sympy.physics.mechanics.body.Body";

/// `Body.__init__`.
fn init(obj: &Rc<Inst>, args: &mut Args) {
    let [name, masscenter, mass, frame, central_inertia] = args.bind(
        ["name", "masscenter", "mass", "frame", "central_inertia"],
        1,
    );
    let name = name.expect("required");
    crate::ctx::warn_deprecated();
    obj.set("_loads", Obj::list(vec![]));
    let text = match &name {
        Obj::Str(s) => s.to_string(),
        _ => type_error("unsupported operand type(s) for +"),
    };
    let frame = given(frame).map_or_else(|| call(FRAME, args![format!("{text}_frame")], vec![]), V);
    let masscenter = given(masscenter).map_or_else(
        || call(POINT, args![format!("{text}_masscenter")], vec![]),
        V,
    );
    let (mass, central_inertia) = (given(mass), given(central_inertia));
    let inertia = if central_inertia.is_none() && mass.is_none() {
        let mut args = args![masscenter, frame];
        let moments = ["ixx", "iyy", "izz", "ixy", "iyz", "izx"];
        args.extend(moments.map(|i| body_base::named(&text, i)));
        let class = dispatch::object(INERTIA, true);
        V(class).m("from_inertia_scalars", args)
    } else {
        tup(args![
            central_inertia.clone().unwrap_or(Obj::None),
            masscenter
        ])
    };
    masscenter.m("set_vel", args![frame, 0]);
    // If user passes masscenter and mass then a particle is created
    // otherwise a rigidbody. As a result a body may or may not have inertia.
    let is_particle = central_inertia.is_none() && mass.is_some();
    let mass = mass.unwrap_or_else(|| body_base::named(&text, "mass"));
    body_base::init(obj, name, Some(masscenter.0), Some(mass));
    setattr(obj, "frame", frame.0);
    if is_particle {
        obj.set("_central_inertia", call(DYADIC, args![0], vec![]).0);
    } else {
        setattr(obj, "inertia", inertia.0);
    }
}

fn is_rigidbody(obj: &Rc<Inst>) -> bool {
    obj.find("_inertia").is_some()
}

/// The frame that a `ReferenceFrame` or a `Body` stands for.
fn frame_of(args: &mut Args) -> V {
    let [body] = args.bind(["body"], 1);
    let body = V(body.expect("required"));
    if body.is_a(FRAME) {
        body
    } else if body.is_a(BODY_CLASS) {
        body.attr("frame")
    } else {
        raise(
            ErrorKind::UnboundLocalError,
            "cannot access local variable 'frame' where it is not associated with a value",
        )
    }
}

/// Takes the first load on `place` out of `self._loads`.
fn take_load(obj: &Rc<Inst>, place: &V) -> Option<V> {
    let loads = V(obj.attr("_loads"));
    let at = loads.items().iter().position(|load| load.has(place))?;
    Some(V(loads.0.as_list().borrow_mut().remove(at)))
}

/// Adds a load, to the one that is on `place` already if there is one.
fn add_load(obj: &Rc<Inst>, place: &V, mut value: V) {
    if let Some(load) = take_load(obj, place) {
        value = value + load.at(1);
    }
    V(obj.attr("_loads")).push(tup(args![place, value]));
}

pub(crate) fn method(_owner: &str, name: &str, obj: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    let get = |n: &str| V(getattr(obj, n));
    // the method of the class it behaves as
    let as_its_kind = |args: &mut Args| {
        if is_rigidbody(obj) {
            rigidbody::method(RIGID_BODY, name, obj, args)
        } else if name == "__repr__" {
            body_base::method(PARTICLE, name, obj, args)
        } else {
            particle::method(PARTICLE, name, obj, args)
        }
    };
    match name {
        "__init__" => init(obj, args),
        "__repr__" => return as_its_kind(args),
        "parallel_axis" => {
            let [point, frame] = args.bind(["point", "frame"], 1);
            args.pos = vec![point?, frame.unwrap_or(Obj::None)];
            return as_its_kind(args);
        }
        "kinetic_energy" => {
            let [frame] = args.bind(["frame"], 1);
            let frame = V(frame?);
            if frame.is_a(BODY_CLASS) {
                // `frame = Body.frame` is a property object, no frame
                raise(
                    ErrorKind::VectorTypeError,
                    "Expected an instance of ReferenceFrame, but received a property",
                );
            }
            let body = if is_rigidbody(obj) {
                let inertia = tup(args![get("central_inertia"), get("masscenter")]);
                let parts = args![
                    get("name"),
                    get("masscenter"),
                    get("frame"),
                    get("mass"),
                    inertia
                ];
                call(RIGID_BODY, parts, vec![])
            } else {
                let parts = args![get("name"), get("masscenter"), get("mass")];
                call(PARTICLE, parts, vec![])
            };
            return Some(body.m("kinetic_energy", args![frame]).0);
        }
        "apply_force" => {
            let [force, point, reaction_body, reaction_point] =
                args.bind(["force", "point", "reaction_body", "reaction_point"], 1);
            let point = given(point).map_or_else(|| get("masscenter"), V);
            if !point.is_a(POINT) {
                type_error("Force must be applied to a point on the body.");
            }
            let force = V(force?);
            if !force.is_a(VECTOR) {
                type_error("Force must be a vector.");
            }
            if let Some(body) = given(reaction_body) {
                let kwargs = vec![("point", reaction_point.unwrap_or(Obj::None))];
                V(body).mk("apply_force", args![-&force], kwargs);
            }
            add_load(obj, &point, force);
        }
        "apply_torque" => {
            let [torque, reaction_body] = args.bind(["torque", "reaction_body"], 1);
            let torque = V(torque?);
            if !torque.is_a(VECTOR) {
                type_error("A Vector must be supplied to add torque.");
            }
            if let Some(body) = given(reaction_body) {
                V(body).m("apply_torque", args![-&torque]);
            }
            add_load(obj, &get("frame"), torque);
        }
        "clear_loads" => obj.set("_loads", Obj::list(vec![])),
        "remove_load" => {
            let [about] = args.bind(["about"], 0);
            let about = given(about).map_or_else(
                || (get("frame"), true),
                |a| {
                    let a = V(a);
                    let valid = a.is_a(POINT);
                    (a, valid)
                },
            );
            if !about.1 {
                type_error("Load is applied about Point or ReferenceFrame.");
            }
            take_load(obj, &about.0);
        }
        "masscenter_vel" => {
            let frame = frame_of(args);
            return Some(get("masscenter").m("vel", args![frame]).0);
        }
        "ang_vel_in" | "dcm" => {
            let frame = frame_of(args);
            return Some(get("frame").m(name, args![frame]).0);
        }
        _ => return None,
    }
    Some(Obj::None)
}

pub(crate) fn property(_owner: &str, name: &str, obj: &Rc<Inst>) -> Option<Obj> {
    let get = |n: &str| getattr(obj, n);
    Some(match name {
        "loads" => obj.attr("_loads"),
        "x" | "y" | "z" => v(get("frame")).attr(name).0,
        "inertia" if is_rigidbody(obj) => return rigidbody::property(RIGID_BODY, name, obj),
        "inertia" => Obj::tuple(vec![get("central_inertia"), get("masscenter")]),
        "is_rigidbody" => Obj::Bool(is_rigidbody(obj)),
        _ => return None,
    })
}

pub(crate) fn set_property(_owner: &str, name: &str, obj: &Rc<Inst>, value: &Obj) -> Option<()> {
    if name == "inertia" {
        return rigidbody::set_property(RIGID_BODY, name, obj, value);
    }
    body_base::no_setter(name, obj)
}
