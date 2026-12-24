//! `sympy.physics.mechanics.body_base`: what `Particle` and `RigidBody`
//! share.

use std::rc::Rc;

use crate::error::{ErrorKind, raise};
use crate::parsing::eval::{Args, sympify, type_error};
use crate::parsing::instance::{Inst, int};
use crate::parsing::protocol::{getattr, isinstance, setattr};
use crate::parsing::pyobj::Obj;
use crate::physics::mechanics::loads::POINT;
use crate::physics::py;

/// `Symbol(f'{name}_{suffix}')`.
pub(crate) fn named(name: &str, suffix: &str) -> Obj {
    Obj::Expr(crate::symbol::symbol(&format!("{name}_{suffix}")))
}

/// The error of setting a property that has no setter.
pub(crate) fn no_setter(name: &str, obj: &Rc<Inst>) -> ! {
    raise(
        ErrorKind::AttributeError,
        format!(
            "property '{name}' of '{}' object has no setter",
            obj.class.name()
        ),
    )
}

/// `BodyBase.__init__`.
pub(crate) fn init(obj: &Rc<Inst>, name: Obj, masscenter: Option<Obj>, mass: Option<Obj>) {
    let Obj::Str(text) = &name else {
        type_error("Supply a valid name.")
    };
    let given = |v: Option<Obj>| v.filter(|v| !matches!(v, Obj::None));
    obj.set("_name", name.clone());
    let mass = given(mass).unwrap_or_else(|| named(text, "mass"));
    let masscenter = given(masscenter)
        .unwrap_or_else(|| py::new(POINT, [&Obj::str(&format!("{text}_masscenter"))]));
    setattr(obj, "mass", mass);
    setattr(obj, "masscenter", masscenter);
    setattr(obj, "potential_energy", int(0));
    obj.set("points", Obj::list(vec![]));
}

pub(crate) fn method(_owner: &str, name: &str, obj: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    let show = |n: &str| py::repr(&getattr(obj, n));
    Some(match name {
        "__init__" => {
            let [name, masscenter, mass] = args.bind(["name", "masscenter", "mass"], 1);
            init(obj, name.expect("required"), masscenter, mass);
            Obj::None
        }
        "__str__" => getattr(obj, "name"),
        "__repr__" => Obj::str(&format!(
            "{}({}, masscenter={}, mass={})",
            obj.class.name(),
            show("name"),
            show("masscenter"),
            show("mass")
        )),
        _ => return None,
    })
}

pub(crate) fn property(_owner: &str, name: &str, obj: &Rc<Inst>) -> Option<Obj> {
    Some(obj.attr(match name {
        "name" => "_name",
        "masscenter" => "_masscenter",
        "mass" => "_mass",
        "potential_energy" => "_potential_energy",
        _ => return None,
    }))
}

pub(crate) fn set_property(_owner: &str, name: &str, obj: &Rc<Inst>, value: &Obj) -> Option<()> {
    match name {
        "masscenter" => {
            if !isinstance(value, POINT) {
                type_error("The body's center of mass must be a Point object.");
            }
            obj.set("_masscenter", value.clone());
        }
        "mass" => obj.set("_mass", sympify(value)),
        "potential_energy" => obj.set("_potential_energy", sympify(value)),
        "name" => no_setter(name, obj),
        _ => return None,
    }
    Some(())
}
