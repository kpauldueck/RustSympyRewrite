//! `sympy.physics.mechanics.wrapping_geometry`: the shortest way over a
//! sphere or a cylinder.
//!
//! The points and vectors belong to `sympy.physics.vector`, so their
//! methods and operators are called as Python calls them, by name.

use std::rc::Rc;

use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::functions::call;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, py_eq, sympify_expr};
use crate::parsing::instance::{Inst, int};
use crate::parsing::protocol::{getattr, isinstance, setattr};
use crate::parsing::pyobj::Obj;
use crate::physics::py;

const BASE: &str = "sympy.physics.mechanics.wrapping_geometry.WrappingGeometryBase";
const SPHERE: &str = "sympy.physics.mechanics.wrapping_geometry.WrappingSphere";
const CYLINDER: &str = "sympy.physics.mechanics.wrapping_geometry.WrappingCylinder";
const VECTOR: &str = "sympy.physics.vector.vector.Vector";

fn method1(o: &Obj, name: &str, arg: &Obj) -> Obj {
    dispatch::method(o, name, vec![arg.clone()], vec![])
}

fn method0(o: &Obj, name: &str) -> Obj {
    dispatch::method(o, name, vec![], vec![])
}

fn dot(a: &Obj, b: &Obj) -> Obj {
    method1(a, "dot", b)
}

fn cross(a: &Obj, b: &Obj) -> Obj {
    method1(a, "cross", b)
}

fn normalize(a: &Obj) -> Obj {
    method0(a, "normalize")
}

fn value_error(msg: impl Into<String>) -> ! {
    raise(ErrorKind::ValueError, msg)
}

/// The methods of the three classes.
pub(crate) fn method(owner: &str, name: &str, obj: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    let attr = |n: &str| py::str(&getattr(obj, n));
    Some(match (owner, name) {
        (SPHERE, "__init__") => {
            let [radius, point] = args.bind(["radius", "point"], 2);
            setattr(obj, "radius", radius.expect("required"));
            setattr(obj, "point", point.expect("required"));
            Obj::None
        }
        (CYLINDER, "__init__") => {
            let [radius, point, axis] = args.bind(["radius", "point", "axis"], 3);
            setattr(obj, "radius", radius.expect("required"));
            setattr(obj, "point", point.expect("required"));
            setattr(obj, "axis", axis.expect("required"));
            Obj::None
        }
        (BASE, "__repr__") => Obj::str(&format!("{}()", obj.class.name())),
        (SPHERE, "__repr__") => Obj::str(&format!(
            "{}(radius={}, point={})",
            obj.class.name(),
            attr("radius"),
            attr("point")
        )),
        (CYLINDER, "__repr__") => Obj::str(&format!(
            "{}(radius={}, point={}, axis={})",
            obj.class.name(),
            attr("radius"),
            attr("point"),
            attr("axis")
        )),
        (SPHERE | CYLINDER, "point_on_surface") => {
            let [point] = args.bind(["point"], 1);
            let point = point.expect("required");
            Obj::Bool(if owner == SPHERE {
                sphere_point_on_surface(obj, &point)
            } else {
                cylinder_point_on_surface(obj, &point)
            })
        }
        (SPHERE | CYLINDER, "geodesic_length" | "geodesic_end_vectors") => {
            let [a, b] = args.bind(["point_1", "point_2"], 2);
            let (a, b) = (a.expect("required"), b.expect("required"));
            match (owner, name) {
                (SPHERE, "geodesic_length") => sphere_geodesic_length(obj, &a, &b),
                (SPHERE, _) => sphere_geodesic_end_vectors(obj, &a, &b),
                (_, "geodesic_length") => cylinder_geodesic_length(obj, &a, &b),
                _ => cylinder_geodesic_end_vectors(obj, &a, &b),
            }
        }
        _ => return None,
    })
}

/// The properties `radius`, `point` and `axis`.
pub(crate) fn property(owner: &str, name: &str, obj: &Rc<Inst>) -> Option<Obj> {
    slot(owner, name).map(|n| obj.attr(n))
}

fn slot(owner: &str, name: &str) -> Option<&'static str> {
    match (owner, name) {
        (SPHERE | CYLINDER, "radius") => Some("_radius"),
        (SPHERE | CYLINDER, "point") => Some("_point"),
        (CYLINDER, "axis") => Some("_axis"),
        _ => None,
    }
}

/// The setters of `radius`, `point` and `axis`.
pub(crate) fn set_property(owner: &str, name: &str, obj: &Rc<Inst>, value: &Obj) -> Option<()> {
    let slot = slot(owner, name)?;
    let value = if name == "axis" {
        normalize(value)
    } else {
        value.clone()
    };
    obj.set(slot, value);
    Some(())
}

/// `dot(v, v)` for a Vector, `v**2` for the zero that `pos_from` may give.
fn squared(v: &Obj) -> Obj {
    if isinstance(v, VECTOR) {
        dot(v, v)
    } else {
        dispatch::binary("**", v, &int(2))
    }
}

/// `Eq(a, radius**2) == True`.
fn is_radius(obj: &Rc<Inst>, squared: &Obj) -> bool {
    let radius = dispatch::binary("**", &getattr(obj, "radius"), &int(2));
    let eq = py::call_global("Eq", vec![squared.clone(), radius]);
    py_eq(&eq, &Obj::Bool(true))
}

/// `WrappingSphere.point_on_surface`.
fn sphere_point_on_surface(obj: &Rc<Inst>, point: &Obj) -> bool {
    let vector = method1(point, "pos_from", &getattr(obj, "point"));
    is_radius(obj, &squared(&vector))
}

/// `WrappingSphere.geodesic_length`.
fn sphere_geodesic_length(obj: &Rc<Inst>, point_1: &Obj, point_2: &Obj) -> Obj {
    let me = Obj::Inst(obj.clone());
    for point in [point_1, point_2] {
        if !method1(&me, "point_on_surface", point).truthy() {
            not_on_surface(obj, "sphere", point);
        }
    }
    let center = getattr(obj, "point");
    let point_1_vector = normalize(&method1(point_1, "pos_from", &center));
    let point_2_vector = normalize(&method1(point_2, "pos_from", &center));
    let central_angle = py::call_global("acos", vec![dot(&point_2_vector, &point_1_vector)]);
    dispatch::binary("*", &getattr(obj, "radius"), &central_angle)
}

/// The `ValueError` for a point away from the surface of a `shape`.
fn not_on_surface(obj: &Rc<Inst>, shape: &str, point: &Obj) -> ! {
    let text = |o: &Obj| match py::call_global("str", vec![o.clone()]) {
        Obj::Str(s) => s.to_string(),
        _ => unreachable!("str() gives a string"),
    };
    let center = getattr(obj, "point");
    let distance = method0(&method1(point, "pos_from", &center), "magnitude");
    let axis = match shape {
        "cylinder" => format!(" and axis {}", text(&getattr(obj, "axis"))),
        _ => String::new(),
    };
    value_error(format!(
        "Geodesic length cannot be calculated as point {} with radius {} from the {shape}'s \
         center {} does not lie on the surface of {} with radius {}{axis}.",
        text(point),
        text(&distance),
        text(&center),
        text(&Obj::Inst(obj.clone())),
        text(&getattr(obj, "radius")),
    ))
}

/// `WrappingSphere.geodesic_end_vectors`.
fn sphere_geodesic_end_vectors(obj: &Rc<Inst>, a: &Obj, b: &Obj) -> Obj {
    let center = getattr(obj, "point");
    let a_vec = method1(a, "pos_from", &center);
    let b_vec = method1(b, "pos_from", &center);
    if py_eq(&cross(&a_vec, &b_vec), &int(0)) {
        value_error(
            "Can't compute geodesic end vectors for points on a sphere as they are \
             diametrically opposed, thus the geodesic is not defined.",
        );
    }
    let end = |from: &Obj, to: &Obj, vec: &Obj| {
        let way = method1(to, "pos_from", from);
        normalize(&cross(&cross(vec, &way), vec))
    };
    Obj::tuple(vec![end(a, b, &a_vec), end(b, a, &b_vec)])
}

/// `v - v.dot(axis)*axis`, the part of `v` across the axis.
fn across(v: &Obj, axis: &Obj) -> Obj {
    dispatch::binary("-", v, &dispatch::binary("*", &dot(v, axis), axis))
}

/// `WrappingCylinder.point_on_surface`.
fn cylinder_point_on_surface(obj: &Rc<Inst>, point: &Obj) -> bool {
    let relative_position = method1(point, "pos_from", &getattr(obj, "point"));
    let point_vector = across(&relative_position, &getattr(obj, "axis"));
    let squared = squared(&point_vector);
    is_radius(obj, &py::call_global("trigsimp", vec![squared]))
}

/// `WrappingCylinder.geodesic_length`.
fn cylinder_geodesic_length(obj: &Rc<Inst>, point_1: &Obj, point_2: &Obj) -> Obj {
    let me = Obj::Inst(obj.clone());
    for point in [point_1, point_2] {
        if !method1(&me, "point_on_surface", point).truthy() {
            not_on_surface(obj, "cylinder", point);
        }
    }
    let (center, axis) = (getattr(obj, "point"), getattr(obj, "axis"));
    let relative_position = method1(point_2, "pos_from", point_1);
    let parallel_length = dot(&relative_position, &axis);

    let perpendicular = |p: &Obj| normalize(&across(&method1(p, "pos_from", &center), &axis));
    let point_1_perpendicular = perpendicular(point_1);
    let point_2_perpendicular = perpendicular(point_2);

    let cancel = |o: Obj| sympify_expr(&py::call_global("cancel", vec![o]));
    let sine = cross(&point_1_perpendicular, &point_2_perpendicular);
    let central_angle = directional_atan(
        &cancel(dot(&sine, &axis)),
        &cancel(dot(&point_1_perpendicular, &point_2_perpendicular)),
    );

    let square = |o: &Obj| dispatch::binary("**", o, &int(2));
    let planar_arc_length =
        dispatch::binary("*", &getattr(obj, "radius"), &Obj::Expr(central_angle));
    sqrt(dispatch::binary(
        "+",
        &square(&parallel_length),
        &square(&planar_arc_length),
    ))
}

fn sqrt(o: Obj) -> Obj {
    py::call_global("sqrt", vec![o])
}

/// `WrappingCylinder.geodesic_end_vectors`.
fn cylinder_geodesic_end_vectors(obj: &Rc<Inst>, point_1: &Obj, point_2: &Obj) -> Obj {
    let (center, axis) = (getattr(obj, "point"), getattr(obj, "axis"));
    let point_1_from_origin = method1(point_1, "pos_from", &center);
    let point_2_from_origin = method1(point_2, "pos_from", &center);
    if py_eq(&point_1_from_origin, &point_2_from_origin) {
        value_error(
            "Cannot compute geodesic end vectors for coincident points as no geodesic exists.",
        );
    }
    let point_1_normal = across(&point_1_from_origin, &axis);
    let point_2_normal = across(&point_2_from_origin, &axis);

    let (point_1_perpendicular, point_2_perpendicular) = if py_eq(&point_1_normal, &point_2_normal)
    {
        let zero = || dispatch::call(&dispatch::object(VECTOR, true), vec![int(0)], vec![]);
        (zero(), zero())
    } else {
        (
            normalize(&cross(&axis, &point_1_normal)),
            // -axis.cross(...).normalize(): the minus comes last
            dispatch::unary("-", &normalize(&cross(&axis, &point_2_normal))),
        )
    };

    let me = Obj::Inst(obj.clone());
    let geodesic_length = dispatch::method(
        &me,
        "geodesic_length",
        vec![point_1.clone(), point_2.clone()],
        vec![],
    );
    let relative_position = method1(point_2, "pos_from", point_1);
    let parallel_length = dot(&relative_position, &axis);
    let square = |o: &Obj| dispatch::binary("**", o, &int(2));
    let planar_arc_length = sqrt(dispatch::binary(
        "-",
        &square(&geodesic_length),
        &square(&parallel_length),
    ));
    let end = |sign: &str, perpendicular: &Obj| {
        normalize(&dispatch::binary(
            sign,
            &dispatch::binary("*", &planar_arc_length, perpendicular),
            &dispatch::binary("*", &parallel_length, &axis),
        ))
    };
    Obj::tuple(vec![
        end("+", &point_1_perpendicular),
        end("-", &point_2_perpendicular),
    ])
}

/// `_directional_atan(numerator, denominator)`: the angle from 0 to
/// `2*pi`.
pub(crate) fn directional_atan(numerator: &Expr, denominator: &Expr) -> Expr {
    let two_pi = || Expr::integer(2) * s::pi();
    let unknown = |what: String| -> ! {
        raise(
            ErrorKind::NotImplementedError,
            format!("Cannot compute a directional atan {what}."),
        )
    };
    match (numerator.is_number(), denominator.is_number()) {
        (true, true) => {
            let angle = call(C::Atan2, vec![numerator.clone(), denominator.clone()]);
            // (a comparison that is not decided has no truth value)
            let negative = dispatch::binary("<", &Obj::Expr(angle.clone()), &int(0));
            if negative.truthy() {
                angle + two_pi()
            } else {
                angle
            }
        }
        (true, false) => unknown(format!(
            "when the numerator {numerator} is numeric and the denominator {denominator} is \
             symbolic"
        )),
        (false, true) => unknown(format!(
            "when the numerator {numerator} is symbolic and the denominator {denominator} is \
             numeric"
        )),
        (false, false) => {
            let ratio = Obj::Expr(ops::div(numerator, denominator));
            let ratio = sympify_expr(&py::call_global("trigsimp", vec![ratio]));
            if ratio.is_cls(C::Tan) {
                ratio.arg(0).clone()
            } else if ratio.is_cls(C::Mul)
                && ratio.arg(0).is_cls(C::NegativeOne)
                && ratio.arg(1).is_cls(C::Tan)
            {
                two_pi() - ratio.arg(1).arg(0)
            } else {
                unknown(format!("for the value {ratio}"))
            }
        }
    }
}
