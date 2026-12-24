//! `sympy.physics.mechanics.inertia`.

use std::rc::Rc;

use crate::parsing::dispatch;
use crate::parsing::eval::{Args, sympify, type_error, type_name};
use crate::parsing::instance::{Inst, int};
use crate::parsing::protocol::isinstance;
use crate::parsing::pyobj::Obj;
use crate::physics::mechanics::loads::{FRAME, POINT};
use crate::physics::py::{self, V};

pub(crate) const INERTIA: &str = "sympy.physics.mechanics.inertia.Inertia";
pub(crate) const DYADIC: &str = "sympy.physics.vector.dyadic.Dyadic";
const NAMES: [&str; 6] = ["ixx", "iyy", "izz", "ixy", "iyz", "izx"];

/// `outer(a, b)`.
fn outer(a: &Obj, b: &Obj) -> V {
    V(py::method(a, "outer", [b]))
}

fn axes(frame: &Obj) -> [Obj; 3] {
    ["x", "y", "z"].map(|n| dispatch::attribute(frame, n))
}

/// `inertia(frame, ixx, iyy, izz, ixy, iyz, izx)`.
fn inertia(frame: &Obj, scalars: [Obj; 6]) -> Obj {
    if !isinstance(frame, FRAME) {
        type_error("Need to define the inertia in a frame");
    }
    let [ixx, iyy, izz, ixy, iyz, izx] = scalars.map(|i| V(sympify(&i)));
    let [x, y, z] = &axes(frame);
    let sum = &ixx * outer(x, x)
        + &ixy * outer(x, y)
        + &izx * outer(x, z)
        + &ixy * outer(y, x)
        + &iyy * outer(y, y)
        + &iyz * outer(y, z)
        + &izx * outer(z, x)
        + &iyz * outer(z, y)
        + &izz * outer(z, z);
    sum.0
}

/// `inertia_of_point_mass(mass, pos_vec, frame)`.
pub(crate) fn inertia_of_point_mass(mass: &Obj, pos_vec: &Obj, frame: &Obj) -> Obj {
    let [x, y, z] = &axes(frame);
    let unit = outer(x, x) + outer(y, y) + outer(z, z);
    let squared = V(py::method(pos_vec, "dot", [pos_vec]));
    (V(mass.clone()) * (unit * squared - outer(pos_vec, pos_vec))).0
}

/// The six scalars, the last three 0 if not given.
fn scalars(given: &[Option<Obj>]) -> [Obj; 6] {
    std::array::from_fn(|i| given[i].clone().unwrap_or_else(|| int(0)))
}

pub(crate) fn function(path: &str, args: &mut Args) -> Option<Obj> {
    Some(match path {
        "sympy.physics.mechanics.inertia.inertia" => {
            let [a, b, c, d, e, f] = NAMES;
            let given = args.bind(["frame", a, b, c, d, e, f], 4);
            inertia(given[0].as_ref().expect("required"), scalars(&given[1..]))
        }
        "sympy.physics.mechanics.inertia.inertia_of_point_mass" => {
            let [mass, pos_vec, frame] = args
                .bind(["mass", "pos_vec", "frame"], 3)
                .map(|v| v.expect("required"));
            inertia_of_point_mass(&mass, &pos_vec, &frame)
        }
        _ => return None,
    })
}

/// `Inertia.__new__` and `Inertia.from_inertia_scalars`.
pub(crate) fn class_method(owner: &str, name: &str, cls: &str, args: &mut Args) -> Option<Obj> {
    if owner != INERTIA {
        return None;
    }
    Some(match name {
        "__new__" => {
            let [mut dyadic, mut point] = args
                .bind(["dyadic", "point"], 2)
                .map(|v| v.expect("required"));
            // Switch order if given in the wrong order
            if isinstance(&dyadic, POINT) && isinstance(&point, DYADIC) {
                std::mem::swap(&mut dyadic, &mut point);
            }
            if !isinstance(&point, POINT) {
                type_error("Reference point should be of type Point");
            }
            if !isinstance(&dyadic, DYADIC) {
                type_error("Inertia value should be expressed as a Dyadic");
            }
            Obj::Inst(Inst::with_base(cls, Obj::tuple(vec![dyadic, point])))
        }
        "from_inertia_scalars" => {
            let [a, b, c, d, e, f] = NAMES;
            let given = args.bind(["point", "frame", a, b, c, d, e, f], 5);
            let frame = given[1].as_ref().expect("required");
            let dyadic = inertia(frame, scalars(&given[2..]));
            py::new(cls, [&dyadic, given[0].as_ref().expect("required")])
        }
        _ => return None,
    })
}

pub(crate) fn method(owner: &str, name: &str, obj: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    match (owner, name) {
        (INERTIA, "__add__" | "__radd__" | "__mul__" | "__rmul__") => {
            let [other] = args.bind(["other"], 1);
            type_error(format!(
                "unsupported operand type(s): '{}' and '{}'",
                obj.class.name(),
                type_name(&other.expect("required"))
            ))
        }
        (_, "__repr__") => {
            // (the named tuple's)
            let Obj::Tuple(t) = obj.base() else {
                unreachable!("a named tuple holds a tuple")
            };
            Some(Obj::str(&format!(
                "{}(dyadic={}, point={})",
                obj.class.name(),
                py::repr(&t[0]),
                py::repr(&t[1])
            )))
        }
        _ => None,
    }
}
