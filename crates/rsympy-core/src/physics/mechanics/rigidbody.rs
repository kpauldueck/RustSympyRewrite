//! `sympy.physics.mechanics.rigidbody`.

use std::rc::Rc;

use crate::numbers::s;
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, type_error};
use crate::parsing::instance::{Inst, int};
use crate::parsing::protocol::{getattr, isinstance, setattr};
use crate::parsing::pyobj::Obj;
use crate::physics::mechanics::body_base;
use crate::physics::mechanics::inertia::{DYADIC, INERTIA, inertia_of_point_mass};
use crate::physics::mechanics::loads::{FRAME, POINT};
use crate::physics::py::{self, V};

pub(crate) const RIGID_BODY: &str = "sympy.physics.mechanics.rigidbody.RigidBody";

/// `RigidBody.__init__`.
pub(crate) fn init(
    obj: &Rc<Inst>,
    name: Obj,
    masscenter: Option<Obj>,
    frame: Option<Obj>,
    mass: Option<Obj>,
    inertia: Option<Obj>,
) {
    let given = |v: Option<Obj>| v.filter(|v| !matches!(v, Obj::None));
    body_base::init(obj, name.clone(), masscenter, mass);
    let name = py::str(&name);
    let frame =
        given(frame).unwrap_or_else(|| py::new(FRAME, [&Obj::str(&format!("{name}_frame"))]));
    setattr(obj, "frame", frame);
    let inertia = given(inertia).unwrap_or_else(|| {
        let moments = ["ixx", "iyy", "izz", "ixy", "iyz", "izx"];
        let mut args = vec![getattr(obj, "masscenter"), getattr(obj, "frame")];
        args.extend(moments.map(|i| body_base::named(&name, i)));
        let class = dispatch::object(INERTIA, true);
        dispatch::method(&class, "from_inertia_scalars", args, vec![])
    });
    setattr(obj, "inertia", inertia);
}

pub(crate) fn method(_owner: &str, name: &str, obj: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    let get = |n: &str| V(getattr(obj, n));
    let velocity = |frame: &Obj| V(py::method(&getattr(obj, "masscenter"), "vel", [frame]));
    let spin = |frame: &Obj| py::method(&getattr(obj, "frame"), "ang_vel_in", [frame]);
    let from = |point: &Obj| py::method(&getattr(obj, "masscenter"), "pos_from", [point]);
    let dot = |a: &Obj, b: &Obj| V(py::method(a, "dot", [b]));
    let show = |n: &str| py::repr(&getattr(obj, n));
    Some(match name {
        "__init__" => {
            let [name, masscenter, frame, mass, inertia] =
                args.bind(["name", "masscenter", "frame", "mass", "inertia"], 1);
            init(
                obj,
                name.expect("required"),
                masscenter,
                frame,
                mass,
                inertia,
            );
            Obj::None
        }
        "__repr__" => Obj::str(&format!(
            "{}({}, masscenter={}, frame={}, mass={}, inertia={})",
            obj.class.name(),
            show("name"),
            show("masscenter"),
            show("frame"),
            show("mass"),
            show("inertia")
        )),
        "linear_momentum" => {
            let [frame] = args.bind(["frame"], 1);
            (get("mass") * velocity(&frame.expect("required"))).0
        }
        "angular_momentum" => {
            let [point, frame] = args.bind(["point", "frame"], 2);
            let frame = frame.expect("required");
            let w = spin(&frame);
            let r = from(&point.expect("required"));
            let v = velocity(&frame);
            let momentum = get("mass") * v;
            let orbital = V(py::method(&r, "cross", [&momentum.0]));
            (dot(&getattr(obj, "central_inertia"), &w) + orbital).0
        }
        "kinetic_energy" => {
            let [frame] = args.bind(["frame"], 1);
            let frame = frame.expect("required");
            let half = V(Obj::Expr(s::half()));
            let w = spin(&frame);
            let rotational = &half * dot(&w, &dot(&getattr(obj, "central_inertia"), &w).0);
            let v = velocity(&frame);
            let translational = &half * get("mass") * dot(&v.0, &v.0);
            (rotational + translational).0
        }
        "set_potential_energy" => {
            crate::ctx::warn_deprecated();
            let [scalar] = args.bind(["scalar"], 1);
            setattr(obj, "potential_energy", scalar.expect("required"));
            Obj::None
        }
        "parallel_axis" => {
            let [point, frame] = args.bind(["point", "frame"], 1);
            let frame = frame
                .filter(|f| !matches!(f, Obj::None))
                .unwrap_or_else(|| getattr(obj, "frame"));
            let position = from(&point.expect("required"));
            let moved = inertia_of_point_mass(&getattr(obj, "mass"), &position, &frame);
            (get("central_inertia") + V(moved)).0
        }
        _ => return None,
    })
}

pub(crate) fn property(_owner: &str, name: &str, obj: &Rc<Inst>) -> Option<Obj> {
    Some(match name {
        "frame" => obj.attr("_frame"),
        "x" | "y" | "z" => dispatch::attribute(&getattr(obj, "frame"), name),
        "inertia" => obj.attr("_inertia"),
        "central_inertia" => obj.attr("_central_inertia"),
        _ => return None,
    })
}

pub(crate) fn set_property(_owner: &str, name: &str, obj: &Rc<Inst>, value: &Obj) -> Option<()> {
    match name {
        "frame" => {
            if !isinstance(value, FRAME) {
                type_error("RigidBody frame must be a ReferenceFrame object.");
            }
            obj.set("_frame", value.clone());
        }
        "inertia" => {
            let wrong = || -> ! {
                type_error("RigidBody inertia must be a tuple of the form (Dyadic, Point).")
            };
            let len = dispatch::call(
                &dispatch::object("builtins.len", false),
                vec![value.clone()],
                vec![],
            );
            if !crate::parsing::eval::py_eq(&len, &int(2)) {
                wrong();
            }
            let dyadic = dispatch::subscript(value, &int(0));
            if !isinstance(&dyadic, DYADIC) {
                wrong();
            }
            let point = dispatch::subscript(value, &int(1));
            if !isinstance(&point, POINT) {
                wrong();
            }
            obj.set("_inertia", py::new(INERTIA, [&dyadic, &point]));
            // have I S/O, want I S/S*
            // I S/O = I S/S* + I S*/O; I S/S* = I S/O - I S*/O
            let position = py::method(&getattr(obj, "masscenter"), "pos_from", [&point]);
            let moved =
                inertia_of_point_mass(&getattr(obj, "mass"), &position, &getattr(obj, "frame"));
            obj.set("_central_inertia", (V(dyadic) - V(moved)).0);
        }
        "central_inertia" => {
            if !isinstance(value, DYADIC) {
                type_error("RigidBody inertia must be a Dyadic object.");
            }
            let inertia = py::new(INERTIA, [value, &getattr(obj, "masscenter")]);
            setattr(obj, "inertia", inertia);
        }
        _ => return None,
    }
    Some(())
}
