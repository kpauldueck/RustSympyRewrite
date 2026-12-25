//! `sympy.physics.mechanics.pathway`: the ways forces act along, between
//! points.

use std::rc::Rc;

use crate::error::{ErrorKind, raise};
use crate::numbers::s;
use crate::parsing::eval::{Args, type_error, type_name};
use crate::parsing::instance::Inst;
use crate::parsing::protocol::{getattr, isinstance, setattr};
use crate::parsing::pyobj::Obj;
use crate::physics::mechanics::loads::{FORCE, POINT};
use crate::physics::py::{self, V};
use crate::physics::vector::functions::time;

pub(crate) const BASE: &str = "sympy.physics.mechanics.pathway.PathwayBase";
const LINEAR: &str = "sympy.physics.mechanics.pathway.LinearPathway";
const OBSTACLE: &str = "sympy.physics.mechanics.pathway.ObstacleSetPathway";
const WRAPPING: &str = "sympy.physics.mechanics.pathway.WrappingPathway";
const GEOMETRY: &str = "sympy.physics.mechanics.wrapping_geometry.WrappingGeometryBase";

/// `obj.attachments`.
fn attachments(obj: &Rc<Inst>) -> Vec<Obj> {
    match getattr(obj, "attachments") {
        Obj::Tuple(t) => t.to_vec(),
        _ => unreachable!("the setter makes a tuple"),
    }
}

/// `_point_pair_relative_position`.
fn relative_position(a: &Obj, b: &Obj) -> V {
    V(py::method(b, "pos_from", [a]))
}

/// `_point_pair_length`.
fn length(a: &Obj, b: &Obj) -> V {
    V(py::method(&relative_position(a, b).0, "magnitude", []))
}

/// `length.diff(dynamicsymbols._t)`.
fn velocity(length: &Obj) -> Obj {
    py::method(length, "diff", [&time()])
}

fn force(point: &Obj, vector: V) -> Obj {
    py::new(FORCE, [point, &vector.0])
}

/// The two forces that pull `a` and `b` together.
fn pair_loads(a: &Obj, b: &Obj, f: &V, length: &dyn Fn() -> V) -> [Obj; 2] {
    let relative_position = relative_position(a, b);
    [
        force(a, f.neg() * &relative_position / length()),
        force(b, f * &relative_position / length()),
    ]
}

/// The methods of the classes.
pub(crate) fn method(owner: &str, name: &str, obj: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    Some(match (owner, name) {
        (BASE | LINEAR | OBSTACLE, "__init__") => {
            args.no_more_keywords();
            setattr(
                obj,
                "attachments",
                Obj::tuple(std::mem::take(&mut args.pos)),
            );
            Obj::None
        }
        (WRAPPING, "__init__") => {
            let [a, b, geometry] = args
                .bind(["attachment_1", "attachment_2", "geometry"], 3)
                .map(|v| v.expect("required"));
            setattr(obj, "attachments", Obj::tuple(vec![a, b]));
            setattr(obj, "geometry", geometry);
            Obj::None
        }
        (BASE | WRAPPING, "__repr__") => {
            let points: Vec<String> = attachments(obj).iter().map(py::str).collect();
            let points = points.join(", ");
            let class = obj.class.name();
            Obj::str(&if owner == BASE {
                format!("{class}({points})")
            } else {
                let geometry = py::str(&getattr(obj, "geometry"));
                format!("{class}({points}, geometry={geometry})")
            })
        }
        (LINEAR | OBSTACLE | WRAPPING, "to_loads") => {
            let [f] = args.bind(["force"], 1);
            Obj::list(to_loads(owner, obj, &V(f.expect("required"))))
        }
        _ => return None,
    })
}

fn to_loads(owner: &str, obj: &Rc<Inst>, f: &V) -> Vec<Obj> {
    let points = attachments(obj);
    match owner {
        LINEAR => pair_loads(&points[0], &points[1], f, &|| V(getattr(obj, "length"))).to_vec(),
        OBSTACLE => points
            .windows(2)
            .flat_map(|p| {
                let length = length(&p[0], &p[1]);
                pair_loads(&p[0], &p[1], f, &|| length.clone())
            })
            .collect(),
        _ => {
            let (a, b) = (&points[0], &points[1]);
            let geometry = getattr(obj, "geometry");
            let center = crate::parsing::dispatch::attribute(&geometry, "point");
            let ends = py::method(&geometry, "geodesic_end_vectors", [a, b]);
            let ends = crate::parsing::dispatch::iterate(&ends);
            let [a_force, b_force] = &ends[..] else {
                raise(ErrorKind::ValueError, "expected two end vectors")
            };
            let (a_force, b_force) = (V(a_force.clone()), V(b_force.clone()));
            let center_force = (&a_force + &b_force).neg();
            vec![
                force(a, f * &a_force),
                force(b, f * &b_force),
                force(&center, f * &center_force),
            ]
        }
    }
}

/// The properties of the classes.
pub(crate) fn property(owner: &str, name: &str, obj: &Rc<Inst>) -> Option<Obj> {
    let sum = |term: &dyn Fn(&Obj, &Obj) -> V| {
        let zero = V(Obj::Expr(s::zero()));
        attachments(obj)
            .windows(2)
            .fold(zero, |acc, p| acc + term(&p[0], &p[1]))
            .0
    };
    let two = || {
        let points = attachments(obj);
        (points[0].clone(), points[1].clone())
    };
    Some(match (owner, name) {
        (BASE | OBSTACLE, "attachments") => obj.attr("_attachments"),
        (WRAPPING, "geometry") => obj.attr("_geometry"),
        (LINEAR, "length") => {
            let (a, b) = two();
            length(&a, &b).0
        }
        (LINEAR, "extension_velocity") => {
            let (a, b) = two();
            velocity(&length(&a, &b).0)
        }
        (OBSTACLE, "length") => sum(&length),
        (OBSTACLE, "extension_velocity") => sum(&|a, b| V(velocity(&length(a, b).0))),
        (WRAPPING, "length") => {
            let (a, b) = two();
            py::method(&getattr(obj, "geometry"), "geodesic_length", [&a, &b])
        }
        (WRAPPING, "extension_velocity") => velocity(&getattr(obj, "length")),
        _ => return None,
    })
}

/// The setters of `attachments` and `geometry`.
pub(crate) fn set_property(owner: &str, name: &str, obj: &Rc<Inst>, value: &Obj) -> Option<()> {
    match (owner, name) {
        (BASE | OBSTACLE, "attachments") => {
            py::check_unset(obj, name, "_attachments");
            let points = crate::parsing::dispatch::iterate(value);
            if if owner == BASE {
                points.len() != 2
            } else {
                points.len() <= 2
            } {
                raise(
                    ErrorKind::ValueError,
                    format!("{} is the wrong number of attachments", points.len()),
                );
            }
            for (i, p) in points.iter().enumerate() {
                if !isinstance(p, POINT) {
                    type_error(format!(
                        "the value passed to `attachments` at index {i} was of type {}, must \
                         be Point.",
                        type_name(p)
                    ));
                }
            }
            obj.set("_attachments", Obj::tuple(points));
        }
        (WRAPPING, "geometry") => {
            py::check_unset(obj, name, "_geometry");
            if !isinstance(value, GEOMETRY) {
                type_error(format!(
                    "the value passed to `geometry` was of type {}, must be \
                     WrappingGeometryBase.",
                    type_name(value)
                ));
            }
            obj.set("_geometry", value.clone());
        }
        _ => return None,
    }
    Some(())
}
