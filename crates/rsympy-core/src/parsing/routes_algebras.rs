//! `sympy.algebras`: the constructor, methods and attributes of
//! `Quaternion` by name.

use std::rc::Rc;

use crate::algebras::quaternion::{self as q, Rotation, Rows};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::numbers::s;

use super::dispatch;
use super::eval::{Args, index, sympify_expr, type_name};
use super::namespace::{self, NsEntry};
use super::pyobj::Obj;

const CLASS: &str = "sympy.algebras.quaternion.Quaternion";

/// Quaternion's methods. [`CLASS_METHODS`] take no quaternion as `self`.
pub(super) const METHODS: &[&str] = &[
    "_eval_conjugate",
    "add",
    "angle",
    "arc_coplanar",
    "axis",
    "diff",
    "exp",
    "index_vector",
    "integrate",
    "inverse",
    "is_pure",
    "is_zero_quaternion",
    "log",
    "mensor",
    "mul",
    "norm",
    "normalize",
    "orthogonal",
    "parallel",
    "pow",
    "pow_cos_sin",
    "scalar_part",
    "set_norm",
    "to_Matrix",
    "to_axis_angle",
    "to_euler",
    "to_rotation_matrix",
    "vector_part",
];

/// The class methods and static methods.
const CLASS_METHODS: &[&str] = &[
    "_generic_mul",
    "from_Matrix",
    "from_axis_angle",
    "from_euler",
    "from_rotation_matrix",
    "rotate_point",
    "vector_coplanar",
];

fn is_method(name: &str) -> bool {
    METHODS.contains(&name) || CLASS_METHODS.contains(&name)
}

/// Whether [`method`] knows `e.name`.
pub(super) fn has_method(e: &Expr, name: &str) -> bool {
    e.is_cls(C::Quaternion) && is_method(name)
}

fn expr(e: Expr) -> Obj {
    Obj::Expr(e)
}

fn fuzzy(b: Option<bool>) -> Obj {
    b.map_or(Obj::None, Obj::Bool)
}

fn exprs(v: impl IntoIterator<Item = Expr>) -> Obj {
    Obj::tuple(v.into_iter().map(Obj::Expr).collect())
}

fn flag(o: Option<Obj>, default: bool) -> bool {
    o.map_or(default, |v| v.truthy())
}

fn matrix(_rows: Rows) -> Obj {
    not_ported("a Matrix made by a Quaternion")
}

/// The items of a vector: `(x, y, z) = vector`.
fn three(o: &Obj) -> [Obj; 3] {
    dispatch::iterate(o)
        .try_into()
        .unwrap_or_else(|_| raise(ErrorKind::ValueError, "not three values to unpack"))
}

fn three_exprs(o: &Obj) -> [Expr; 3] {
    three(o).each_ref().map(sympify_expr)
}

/// `Quaternion(a, b, c, d, real_field, norm)`.
pub(super) fn call(mut args: Args) -> Obj {
    let [a, b, c, d, real_field, norm] =
        args.bind(["a", "b", "c", "d", "real_field", "norm"], 0);
    let args = [a, b, c, d].map(|o| o.map_or_else(s::zero, |o| sympify_expr(&o)));
    let norm = norm
        .filter(|n| !matches!(n, Obj::None))
        .map(|n| sympify_expr(&n));
    expr(q::new(args, flag(real_field, true), norm))
}

/// `Quaternion.name`, a function of the class.
pub(super) fn class_attribute(e: &'static NsEntry, name: &str) -> Option<Obj> {
    (e.target == CLASS && is_method(name))
        .then(|| Obj::Method(Rc::new((Obj::Entry(e), name.to_string()))))
}

/// Calls what [`class_attribute`] gave.
pub(super) fn call_class_method(e: &NsEntry, name: &str, mut args: Args) -> Result<Obj, Args> {
    if e.target != CLASS {
        return Err(args);
    }
    args.name = name.to_string();
    if CLASS_METHODS.contains(&name) {
        return Ok(static_method(name, args));
    }
    // Quaternion.norm(q)
    if args.pos.is_empty() {
        super::eval::type_error(format!("{name}() missing the argument 'self'"));
    }
    Ok(match args.pos.remove(0) {
        Obj::Expr(e) if e.is_cls(C::Quaternion) => method(&e, name, args),
        o => not_ported(format!("Quaternion.{name} of a {}", type_name(&o))),
    })
}

fn static_method(name: &str, mut args: Args) -> Obj {
    match name {
        "_generic_mul" => {
            let [a, b] = args.bind(["q1", "q2"], 2).map(|o| o.expect("required"));
            match (a, b) {
                (Obj::Expr(a), Obj::Expr(b)) => expr(q::generic_mul(&a, &b)),
                _ => not_ported("_generic_mul of Python objects"),
            }
        }
        "from_Matrix" => {
            let [elements] = args.bind(["elements"], 1);
            let items = dispatch::iterate(&elements.expect("required"));
            expr(q::from_matrix(
                &items.iter().map(sympify_expr).collect::<Vec<_>>(),
            ))
        }
        "from_axis_angle" => {
            let [vector, angle] = args.bind(["vector", "angle"], 2);
            expr(from_axis_angle(
                &vector.expect("required"),
                &angle.expect("required"),
            ))
        }
        "from_euler" => {
            let [angles, seq] = args.bind(["angles", "seq"], 2);
            let angles = dispatch::iterate(&angles.expect("required"));
            let angles: Vec<Expr> = angles.iter().map(sympify_expr).collect();
            expr(q::from_euler(&angles, &sequence(&seq.expect("required"))))
        }
        "from_rotation_matrix" => {
            let [m] = args.bind(["M"], 1);
            not_ported(format!(
                "from_rotation_matrix of a {}",
                type_name(&m.expect("required"))
            ))
        }
        "rotate_point" => {
            let [pin, r] = args.bind(["pin", "r"], 2);
            let r = r.expect("required");
            // (a pin that is too short fails after r was used)
            let point = |o: &Obj| match dispatch::iterate(o).as_slice() {
                [x, y, z, ..] => [x, y, z].map(sympify_expr),
                _ => raise(ErrorKind::IndexError, "index out of range"),
            };
            let quaternion = match &r {
                Obj::Tuple(t) if t.len() == 2 => from_axis_angle(&t[0], &t[1]),
                Obj::Expr(r) => {
                    let pin = point(&pin.expect("required"));
                    return exprs(q::rotate_point(&pin, Rotation::Quaternion(r)));
                }
                _ => not_ported("rotate_point with this rotation"),
            };
            exprs(q::rotate_point_by(
                &point(&pin.expect("required")),
                &quaternion,
            ))
        }
        "vector_coplanar" => {
            let qs = args.bind(["q1", "q2", "q3"], 3);
            let [a, b, c] = qs.map(|o| quaternion(o, name));
            fuzzy(q::vector_coplanar(&a, &b, &c))
        }
        _ => unreachable!("one of CLASS_METHODS"),
    }
}

fn quaternion(o: Option<Obj>, what: &str) -> Expr {
    match o.expect("required") {
        Obj::Expr(e) => e,
        o => not_ported(format!("{what} with a {}", type_name(&o))),
    }
}

/// `seq` of the Euler angles.
fn sequence(o: &Obj) -> String {
    match o {
        Obj::Str(t) => t.to_string(),
        _ => raise(ErrorKind::ValueError, "Expected seq to be a string."),
    }
}

/// `Quaternion.from_axis_angle(vector, angle)`: Python numbers are squared
/// and added by Python's own operators.
fn from_axis_angle(vector: &Obj, angle: &Obj) -> Expr {
    let v = three(vector);
    let two = Obj::Int(2.into());
    let [x, y, z] = v.each_ref().map(|x| dispatch::binary("**", x, &two));
    let sum = dispatch::binary("+", &dispatch::binary("+", &x, &y), &z);
    let norm = expr(crate::functions::sqrt(&sympify_expr(&sum)));
    let unit = v
        .each_ref()
        .map(|x| sympify_expr(&dispatch::binary("/", x, &norm)));
    q::from_unit_axis_angle(&unit, &sympify_expr(angle))
}

/// `e.name(*args, **kwargs)` for a Quaternion's own methods.
pub(super) fn method(e: &Expr, name: &str, mut args: Args) -> Obj {
    if CLASS_METHODS.contains(&name) {
        return static_method(name, args);
    }
    let none = |args: &mut Args| {
        args.bind::<0>([], 0);
    };
    match name {
        "add" | "mul" => {
            let [other] = args.bind(["other"], 1);
            let other = sympify_expr(&other.expect("required"));
            expr(if name == "add" {
                q::quaternion_add(e, &other)
            } else {
                q::generic_mul(e, &other)
            })
        }
        "arc_coplanar" | "parallel" | "orthogonal" => {
            let [other] = args.bind(["other"], 1);
            let other = quaternion(other, name);
            fuzzy(match name {
                "arc_coplanar" => q::arc_coplanar(e, &other),
                "parallel" => q::parallel(e, &other),
                _ => q::orthogonal(e, &other),
            })
        }
        "diff" => {
            if args.kw.iter().any(|(k, _)| k != "evaluate") {
                not_ported("diff with these keywords");
            }
            if !flag(args.take("evaluate"), true) {
                not_ported("diff with evaluate=False");
            }
            expr(crate::derivative::diff(e, &args.sympify()))
        }
        "integrate" => not_ported("sympy.integrals.integrals.integrate"),
        "pow" => {
            let [p] = args.bind(["p"], 1);
            let p = p.expect("required");
            let p = match (&p, index(&p)) {
                (Obj::Bool(_), _) => None,
                (Obj::Expr(p), _) => Some(p.clone()),
                (_, i) => i.map(Expr::integer),
            };
            match p.and_then(|p| q::pow(e, &p)) {
                Some(v) => expr(v),
                None => {
                    Obj::from_entry(namespace::builtin("NotImplemented").expect("a builtin"))
                }
            }
        }
        "pow_cos_sin" => {
            let [p] = args.bind(["p"], 1);
            expr(q::pow_cos_sin(e, &sympify_expr(&p.expect("required"))))
        }
        // (it changes the object it is called on)
        "set_norm" => not_ported("Quaternion.set_norm"),
        "to_Matrix" => {
            let [vector_only] = args.bind(["vector_only"], 0);
            let from = usize::from(flag(vector_only, false));
            matrix(e.args()[from..].iter().map(|x| vec![x.clone()]).collect())
        }
        "to_euler" => {
            let [seq, angle_addition, avoid_square_root] =
                args.bind(["seq", "angle_addition", "avoid_square_root"], 1);
            exprs(q::to_euler(
                e,
                &sequence(&seq.expect("required")),
                flag(angle_addition, true),
                flag(avoid_square_root, false),
            ))
        }
        "to_rotation_matrix" => {
            let [v, homogeneous] = args.bind(["v", "homogeneous"], 0);
            let v = v.filter(Obj::truthy).map(|v| three_exprs(&v));
            matrix(q::to_rotation_matrix(
                e,
                v.as_ref(),
                flag(homogeneous, true),
            ))
        }
        "to_axis_angle" => {
            none(&mut args);
            let (v, angle) = q::to_axis_angle(e);
            Obj::tuple(vec![exprs(v), expr(angle)])
        }
        "is_pure" | "is_zero_quaternion" => {
            none(&mut args);
            fuzzy(if name == "is_pure" {
                q::is_pure(e)
            } else {
                q::is_zero_quaternion(e)
            })
        }
        _ => {
            none(&mut args);
            expr(match name {
                "_eval_conjugate" => q::conjugate(e),
                "angle" => q::angle(e),
                "axis" => q::axis(e),
                "exp" => q::exp(e),
                "index_vector" => q::index_vector(e),
                "inverse" => q::inverse(e),
                "log" => q::quaternion_log(e),
                "mensor" => q::mensor(e),
                "norm" => q::norm(e),
                "normalize" => q::normalize(e),
                "scalar_part" => e.arg(0).clone(),
                "vector_part" => q::vector_part(e),
                _ => not_ported(format!("Quaternion.{name}")),
            })
        }
    }
}

/// `e.name` for the attributes that Quaternion defines.
pub(super) fn attribute(e: &Expr, name: &str) -> Option<Obj> {
    if !e.is_cls(C::Quaternion) {
        return None;
    }
    Some(match name {
        "a" => expr(e.arg(0).clone()),
        "b" => expr(e.arg(1).clone()),
        "c" => expr(e.arg(2).clone()),
        "d" => expr(e.arg(3).clone()),
        "real_field" | "_real_field" => Obj::Bool(q::real_field(e)),
        "_norm" => q::fixed_norm(e).cloned().map_or(Obj::None, expr),
        "product_matrix_left" => matrix(q::product_matrix_left(e)),
        "product_matrix_right" => matrix(q::product_matrix_right(e)),
        _ if is_method(name) => Obj::Method(Rc::new((expr(e.clone()), name.to_string()))),
        _ => return None,
    })
}
