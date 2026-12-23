//! `sympy.physics.mechanics.actuator`: what applies forces along pathways
//! and torques about axes.

use std::rc::Rc;

use crate::error::{ErrorKind, raise};
use crate::numbers::s;
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, py_eq, sympify_strict, type_error, type_name};
use crate::parsing::instance::{Inst, int};
use crate::parsing::objects::{getattr, isinstance, setattr};
use crate::parsing::pyobj::Obj;
use crate::physics::mechanics::loads::{FRAME, TORQUE, VECTOR};
use crate::physics::mechanics::pathway::BASE as PATHWAY;
use crate::physics::py::{self, V};

const BASE: &str = "sympy.physics.mechanics.actuator.ActuatorBase";
pub(crate) const FORCE_ACTUATOR: &str = "sympy.physics.mechanics.actuator.ForceActuator";
const SPRING: &str = "sympy.physics.mechanics.actuator.LinearSpring";
const DAMPER: &str = "sympy.physics.mechanics.actuator.LinearDamper";
const TORQUE_ACTUATOR: &str = "sympy.physics.mechanics.actuator.TorqueActuator";
const DUFFING: &str = "sympy.physics.mechanics.actuator.DuffingSpring";
const COULOMB: &str = "sympy.physics.mechanics.actuator.CoulombKineticFriction";
const PIN_JOINT: &str = "sympy.physics.mechanics.joint.PinJoint";
const RIGID_BODY: &str = "sympy.physics.mechanics.rigidbody.RigidBody";

/// `sympify(o, strict=True)`.
fn strict(o: &Obj) -> Obj {
    Obj::Expr(sympify_strict(o))
}

/// Takes the arguments of an `__init__` and sets each as a property.
fn set_all<const K: usize>(
    obj: &Rc<Inst>,
    args: &mut Args,
    names: [&str; K],
    required: usize,
    default: &Obj,
) {
    let values = args.bind(names, required);
    for (n, v) in names.iter().zip(values) {
        setattr(obj, n, v.unwrap_or_else(|| default.clone()));
    }
}

/// The methods of the classes.
pub(crate) fn method(owner: &str, name: &str, obj: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    let zero = Obj::Expr(s::zero());
    let show = |n: &str| py::str(&getattr(obj, n));
    let class = obj.class.name();
    Some(match (owner, name) {
        (_, "__init__") => {
            match owner {
                BASE => {
                    args.bind::<0>([], 0);
                }
                FORCE_ACTUATOR => set_all(obj, args, ["force", "pathway"], 2, &Obj::None),
                SPRING => set_all(
                    obj,
                    args,
                    ["stiffness", "pathway", "equilibrium_length"],
                    2,
                    &zero,
                ),
                DAMPER => set_all(obj, args, ["damping", "pathway"], 2, &Obj::None),
                TORQUE_ACTUATOR => set_all(
                    obj,
                    args,
                    ["torque", "axis", "target_frame", "reaction_frame"],
                    3,
                    &Obj::None,
                ),
                DUFFING => duffing_init(obj, args),
                COULOMB => coulomb_init(obj, args),
                _ => return None,
            }
            Obj::None
        }
        (BASE, "__repr__") => Obj::str(&format!("{class}()")),
        (FORCE_ACTUATOR, "__repr__") => {
            Obj::str(&format!("{class}({}, {})", show("force"), show("pathway")))
        }
        (SPRING, "__repr__") => {
            let start = format!("{class}({}, {}", show("stiffness"), show("pathway"));
            Obj::str(&if py_eq(&getattr(obj, "equilibrium_length"), &zero) {
                format!("{start})")
            } else {
                format!(
                    "{start}, equilibrium_length={})",
                    show("equilibrium_length")
                )
            })
        }
        (DAMPER, "__repr__") => Obj::str(&format!(
            "{class}({}, {})",
            show("damping"),
            show("pathway")
        )),
        (TORQUE_ACTUATOR, "__repr__") => {
            let start = format!(
                "{class}({}, axis={}, target_frame={}",
                show("torque"),
                show("axis"),
                show("target_frame")
            );
            Obj::str(&match getattr(obj, "reaction_frame") {
                Obj::None => format!("{start})"),
                f => format!("{start}, reaction_frame={})", py::str(&f)),
            })
        }
        (DUFFING, "__repr__") => Obj::str(&format!(
            "{class}({}, {}, {}, equilibrium_length={})",
            show("linear_stiffness"),
            show("nonlinear_stiffness"),
            show("pathway"),
            show("equilibrium_length")
        )),
        (COULOMB, "__repr__") => Obj::str(&format!(
            "{class}({}, {} {}, {}, {}, {})",
            show("_mu_k"),
            show("_mu_s"),
            show("_f_n"),
            show("pathway"),
            show("_v_s"),
            show("_sigma")
        )),
        (FORCE_ACTUATOR, "to_loads") => {
            args.bind::<0>([], 0);
            py::method(
                &getattr(obj, "pathway"),
                "to_loads",
                [&getattr(obj, "force")],
            )
        }
        (TORQUE_ACTUATOR, "to_loads") => {
            args.bind::<0>([], 0);
            let get = |n: &str| V(getattr(obj, n));
            let load = |frame: &Obj, torque: V| py::new(TORQUE, [frame, &(torque * get("axis")).0]);
            let mut loads = vec![load(&getattr(obj, "target_frame"), get("torque"))];
            let reaction_frame = getattr(obj, "reaction_frame");
            if !matches!(reaction_frame, Obj::None) {
                loads.push(load(&reaction_frame, get("torque").neg()));
            }
            Obj::list(loads)
        }
        _ => return None,
    })
}

/// `DuffingSpring.__init__`.
fn duffing_init(obj: &Rc<Inst>, args: &mut Args) {
    let [linear, nonlinear, pathway, length] = args.bind(
        [
            "linear_stiffness",
            "nonlinear_stiffness",
            "pathway",
            "equilibrium_length",
        ],
        3,
    );
    let length = length.unwrap_or_else(|| Obj::Expr(s::zero()));
    setattr(obj, "linear_stiffness", linear.expect("required"));
    setattr(obj, "nonlinear_stiffness", nonlinear.expect("required"));
    setattr(obj, "equilibrium_length", length);
    let pathway = pathway.expect("required");
    if !isinstance(&pathway, PATHWAY) {
        type_error("pathway must be an instance of PathwayBase.");
    }
    obj.set("_pathway", pathway);
}

/// `CoulombKineticFriction.__init__`.
fn coulomb_init(obj: &Rc<Inst>, args: &mut Args) {
    let given = |v: Option<Obj>| v.filter(|v| !matches!(v, Obj::None));
    let [v_s, sigma, mu_s] = ["v_s", "sigma", "mu_s"].map(|n| given(args.take(n)));
    let [mu_k, f_n, pathway] = args
        .bind(["mu_k", "f_n", "pathway"], 3)
        .map(|v| v.expect("required"));
    let mu_k = given(Some(mu_k)).map_or(int(1), |v| strict(&v));
    obj.set("_mu_k", mu_k.clone());
    obj.set("_mu_s", mu_s.map_or(mu_k, |v| strict(&v)));
    obj.set("_f_n", strict(&f_n));
    obj.set("_sigma", sigma.map_or(int(0), |v| strict(&v)));
    obj.set("_v_s", v_s.map_or(Obj::Float(0.01), |v| strict(&v)));
    setattr(obj, "pathway", pathway);
}

/// `TorqueActuator.at_pin_joint(torque, pin_joint)`.
pub(crate) fn class_method(owner: &str, name: &str, cls: &str, args: &mut Args) -> Option<Obj> {
    if (owner, name) != (TORQUE_ACTUATOR, "at_pin_joint") {
        return None;
    }
    let [torque, joint] = args
        .bind(["torque", "pin_joint"], 2)
        .map(|v| v.expect("required"));
    if !isinstance(&joint, PIN_JOINT) {
        type_error(format!(
            "the value passed to `pin_joint` was of type {}, must be PinJoint.",
            type_name(&joint)
        ));
    }
    let get = |n: &str| dispatch::attribute(&joint, n);
    Some(py::new(
        cls,
        [
            &torque,
            &get("joint_axis"),
            &get("child_interframe"),
            &get("parent_interframe"),
        ],
    ))
}

/// The attribute that a property of these classes reads, if it only reads
/// one.
fn slot(owner: &str, name: &str) -> Option<&'static str> {
    Some(match (owner, name) {
        (FORCE_ACTUATOR, "force") => "_force",
        (FORCE_ACTUATOR | DUFFING, "pathway") => "_pathway",
        (SPRING, "stiffness") => "_stiffness",
        (SPRING | DUFFING, "equilibrium_length") => "_equilibrium_length",
        (DAMPER, "damping") => "_damping",
        (DUFFING, "linear_stiffness") => "_linear_stiffness",
        (DUFFING, "nonlinear_stiffness") => "_nonlinear_stiffness",
        (TORQUE_ACTUATOR, "torque") => "_torque",
        (TORQUE_ACTUATOR, "axis") => "_axis",
        (TORQUE_ACTUATOR, "target_frame") => "_target_frame",
        (TORQUE_ACTUATOR, "reaction_frame") => "_reaction_frame",
        (COULOMB, "mu_k") => "_mu_k",
        (COULOMB, "mu_s") => "_mu_s",
        (COULOMB, "f_n") => "_f_n",
        (COULOMB, "sigma") => "_sigma",
        (COULOMB, "v_s") => "_v_s",
        _ => return None,
    })
}

/// The properties of the classes.
pub(crate) fn property(owner: &str, name: &str, obj: &Rc<Inst>) -> Option<Obj> {
    if let Some(slot) = slot(owner, name) {
        return Some(obj.attr(slot));
    }
    let get = |n: &str| V(getattr(obj, n));
    let of_pathway = |n: &str| V(dispatch::attribute(&getattr(obj, "pathway"), n));
    if name != "force" {
        return None;
    }
    Some(match owner {
        SPRING => (get("stiffness").neg() * (of_pathway("length") - get("equilibrium_length"))).0,
        DAMPER => (get("damping").neg() * of_pathway("extension_velocity")).0,
        DUFFING => {
            let displacement = of_pathway("length") - get("equilibrium_length");
            let cube = V(dispatch::binary("**", &displacement.0, &int(3)));
            (get("linear_stiffness").neg() * &displacement - get("nonlinear_stiffness") * cube).0
        }
        COULOMB => {
            let v = of_pathway("extension_velocity");
            let f_c = get("mu_k") * get("f_n");
            let f_max = get("mu_s") * get("f_n");
            // (v_s and sigma are never None)
            let exponent = (&v / get("v_s")).squared().neg();
            let stribeck_term = (&f_max - &f_c) * V(py::call_global("exp", vec![exponent.0]));
            let viscous_term = get("sigma") * &v;
            let sign = V(py::call_global("sign", vec![v.0])).neg();
            ((f_c + stribeck_term) * sign - viscous_term).0
        }
        _ => return None,
    })
}

/// `value`, or the frame of a rigid body.
fn frame(name: &str, value: &Obj) -> Obj {
    if isinstance(value, RIGID_BODY) {
        dispatch::attribute(value, "frame")
    } else if isinstance(value, FRAME) || name == "reaction_frame" && matches!(value, Obj::None) {
        value.clone()
    } else {
        type_error(format!(
            "the value passed to `{name}` was of type {}, must be ReferenceFrame.",
            type_name(value)
        ))
    }
}

/// The setters: each works once.
pub(crate) fn set_property(owner: &str, name: &str, obj: &Rc<Inst>, value: &Obj) -> Option<()> {
    let computed = matches!(owner, SPRING | DAMPER | COULOMB) && name == "force";
    if computed || owner == COULOMB {
        raise(
            ErrorKind::AttributeError,
            format!("Can't set computed attribute `{name}`."),
        );
    }
    let slot = if owner == DUFFING && name == "force" {
        "_force"
    } else {
        slot(owner, name)?
    };
    py::check_unset(obj, name, slot);
    let value = match name {
        "pathway" | "axis" => {
            let class = if name == "axis" { VECTOR } else { PATHWAY };
            if !isinstance(value, class) {
                type_error(format!(
                    "the value passed to `{name}` was of type {}, must be {class}.",
                    type_name(value)
                ));
            }
            value.clone()
        }
        "target_frame" | "reaction_frame" => frame(name, value),
        _ => strict(value),
    };
    obj.set(slot, value);
    Some(())
}
