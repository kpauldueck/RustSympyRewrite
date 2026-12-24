//! `sympy.physics.mechanics.particle`.

use std::rc::Rc;

use crate::numbers::s;
use crate::parsing::eval::Args;
use crate::parsing::instance::Inst;
use crate::parsing::protocol::{getattr, setattr};
use crate::parsing::pyobj::Obj;
use crate::physics::mechanics::{body_base, inertia::inertia_of_point_mass};
use crate::physics::py::{self, V};

pub(crate) const PARTICLE: &str = "sympy.physics.mechanics.particle.Particle";

pub(crate) fn method(_owner: &str, name: &str, obj: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    let mass = || V(getattr(obj, "mass"));
    let velocity = |frame: &Obj| V(py::method(&getattr(obj, "point"), "vel", [frame]));
    let from = |point: &Obj| py::method(&getattr(obj, "point"), "pos_from", [point]);
    Some(match name {
        "__init__" => {
            let [name, point, mass] = args.bind(["name", "point", "mass"], 1);
            body_base::init(obj, name.expect("required"), point, mass);
            Obj::None
        }
        "linear_momentum" => {
            let [frame] = args.bind(["frame"], 1);
            (mass() * velocity(&frame.expect("required"))).0
        }
        "angular_momentum" => {
            let [point, frame] = args.bind(["point", "frame"], 2);
            let momentum = mass() * velocity(&frame.expect("required"));
            py::method(&from(&point.expect("required")), "cross", [&momentum.0])
        }
        "kinetic_energy" => {
            let [frame] = args.bind(["frame"], 1);
            let v = velocity(&frame.expect("required"));
            let half = V(Obj::Expr(s::half()));
            (half * mass() * V(py::method(&v.0, "dot", [&v.0]))).0
        }
        "set_potential_energy" => {
            crate::ctx::warn_deprecated();
            let [scalar] = args.bind(["scalar"], 1);
            setattr(obj, "potential_energy", scalar.expect("required"));
            Obj::None
        }
        "parallel_axis" => {
            let [point, frame] = args.bind(["point", "frame"], 2);
            let position = from(&point.expect("required"));
            inertia_of_point_mass(&mass().0, &position, &frame.expect("required"))
        }
        _ => return None,
    })
}

/// `Particle.point` is `BodyBase.masscenter`.
pub(crate) fn property(_owner: &str, name: &str, obj: &Rc<Inst>) -> Option<Obj> {
    (name == "point").then(|| obj.attr("_masscenter"))
}

pub(crate) fn set_property(owner: &str, name: &str, obj: &Rc<Inst>, value: &Obj) -> Option<()> {
    let name = if name == "point" { "masscenter" } else { name };
    body_base::set_property(owner, name, obj, value)
}
