//! Routes of `sympy.geometry`, part a (see [`super::routes`]): `entity`,
//! `point`, `line`, `plane` and `util`, and what every entity inherits.

use std::rc::Rc;

use rsympy_num::Int;

use super::entity::{self, is_entity};
use super::line::{self, construct, is_linear, is_ray, is_segment};
use super::point::{self, OnMorph, is_point};
use super::{plane, svg, util};
use crate::containers::tuple;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::{Data, Expr};
use crate::generated::{ClassId as C, Tag};
use crate::matrices::{Mat, MatClass};
use crate::numbers::{self, s};
use crate::parsing::areas::Area;
use crate::parsing::ast::Kind;
use crate::parsing::eval::{self, Args, py_eq, sympify_expr, type_error, type_name};
use crate::parsing::matobj;
use crate::parsing::pyobj::Obj;
use crate::parsing::pyrepr::float_repr;
use crate::parsing::routes::{dict, expr, exprs, flag, fuzzy, given, small, sympified};
use crate::{construct, functions, ops, sets};

pub(crate) static AREA: Area = Area {
    call,
    method,
    attribute,
    binop,
    unary,
    eq,
    subscript,
    contains,
    iterate,
    len: |o| entity_of(o).filter(|e| is_point(e)).map(|e| e.args().len()),
    ..Area::NONE
};

/// What a function here takes for a Python object: a sequence becomes a
/// `Tuple`, and what is no SymPy object (a string, `None`) a `Str`, which is
/// no point either.
pub(crate) fn geo(o: &Obj) -> Expr {
    match o {
        Obj::Expr(e) => e.clone(),
        Obj::List(l) => tuple(l.borrow().iter().map(coordinate).collect()),
        Obj::Tuple(t) => tuple(t.iter().map(coordinate).collect()),
        Obj::Int(_) | Obj::Float(_) | Obj::Bool(_) | Obj::Complex(..) => sympify_expr(o),
        Obj::Str(t) => text(t),
        Obj::None => text("None"),
        Obj::Matrix(m) => tuple(m.borrow().flat()),
        _ => not_ported(format!("geometry with a {}", type_name(o))),
    }
}

/// `Str(t)`, which stands for a Python string.
pub(crate) fn text(t: &str) -> Expr {
    Expr::make(C::Str, Data::Str(t.into()), vec![])
}

/// A required argument.
fn need(o: Option<Obj>) -> Expr {
    geo(&o.expect("required"))
}

fn optional(o: Option<Obj>) -> Option<Expr> {
    given(o).map(|o| geo(&o))
}

/// `Plane.are_concurrent(*planes)`.
fn planes_concurrent(args: &Args) -> Obj {
    let plane = |o: &&Obj| !matches!(o, Obj::Expr(e) if e.is_cls(C::Plane));
    if let Some(o) = args.pos.iter().find(plane)
        && o.as_expr().is_none()
    {
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'func'", type_name(o)),
        );
    }
    Obj::Bool(plane::are_concurrent(&all(args)))
}

fn all(args: &Args) -> Vec<Expr> {
    args.pos.iter().map(geo).collect()
}

fn list(v: impl IntoIterator<Item = Expr>) -> Obj {
    Obj::list(v.into_iter().map(expr).collect())
}

fn tuple_of(v: impl IntoIterator<Item = Expr>) -> Obj {
    Obj::tuple(v.into_iter().map(expr).collect())
}

fn int(n: usize) -> Obj {
    Obj::Int(Int::from(n as i64))
}

fn eye3() -> Mat {
    crate::matrices::special::eye(MatClass::Dense, 3, 3)
}

/// `translate(x, y)` of `sympy.geometry.entity`.
fn translation(x: Expr, y: Expr) -> Mat {
    let mut rv = eye3();
    rv.set(2, 0, x);
    rv.set(2, 1, y);
    rv
}

/// `ordering_of_classes` of `sympy.geometry.entity`.
const ORDER: [&str; 20] = [
    "Point2D",
    "Point3D",
    "Point",
    "Segment2D",
    "Ray2D",
    "Line2D",
    "Segment3D",
    "Line3D",
    "Ray3D",
    "Segment",
    "Ray",
    "Line",
    "Plane",
    "Triangle",
    "RegularPolygon",
    "Polygon",
    "Circle",
    "Ellipse",
    "Curve",
    "Parabola",
];

/// `e.__cmp__(other)`.
fn compare(e: &Expr, other: &Expr) -> i64 {
    let by_name = e.class_name().cmp(other.class_name());
    // the first class of the MRO that has a place
    let place = |e: &Expr| {
        let name = |path: &str| path.rsplit('.').next().unwrap_or(path).to_string();
        let mro =
            std::iter::once(e.class_name().to_string()).chain(e.info().mro().iter().map(name));
        mro.filter_map(|n| ORDER.iter().position(|o| *o == n))
            .next()
    };
    let order = match (by_name, place(e), place(other)) {
        (std::cmp::Ordering::Equal, ..) => by_name,
        (_, Some(a), Some(b)) => a.cmp(&b),
        _ => by_name,
    };
    order as i64
}

// ---------------------------------------------------------------------------
// constructors and functions

fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    let Some(name) = target.strip_prefix("sympy.geometry.") else {
        return Err(args);
    };
    Ok(match name {
        "entity.GeometryEntity" => {
            // (sequences that are no Point become Tuples)
            expr(construct::raw(C::GeometryEntity, all(&args)))
        }
        "entity.translate" => {
            // (a Matrix gives sympify strings too)
            let [x, y] = (args.bind(["x", "y"], 2)).map(|v| sympify_expr(&v.expect("required")));
            matobj::wrap(translation(x, y))
        }
        "entity.scale" => {
            let [x, y, pt] = args.bind(["x", "y", "pt"], 2);
            let mut rv = eye3();
            rv.set(0, 0, sympify_expr(&x.expect("required")));
            rv.set(1, 1, sympify_expr(&y.expect("required")));
            if let Some(pt) = pt.filter(Obj::truthy) {
                let pt = point::new(&geo(&pt), Some(2), None);
                let [x, y] = [pt.arg(0), pt.arg(1)];
                rv = translation(-x, -y)
                    .matmul(&rv)
                    .matmul(&translation(x.clone(), y.clone()));
            }
            matobj::wrap(rv)
        }
        "entity.rotate" => {
            let [th] = args.bind(["th"], 1).map(need);
            let mut rv = eye3();
            let [s, c] = [C::Sin, C::Cos].map(|f| functions::call(f, vec![th.clone()]));
            rv.set(0, 0, c.clone());
            rv.set(1, 1, c);
            rv.set(0, 1, s.clone());
            rv.set(1, 0, -s);
            matobj::wrap(rv)
        }
        "point.Point" => new_point(C::Point, args),
        "point.Point2D" => new_point(C::Point2D, args),
        "point.Point3D" => new_point(C::Point3D, args),
        "line.Line" => new_line(args),
        "line.Line2D" => {
            let [p1, pt, slope] = bind(&mut args, ["p1", "pt", "slope"], 1);
            line2d(&need(p1), optional(pt), given(slope))
        }
        "line.Ray" => {
            let [p1, p2] = bind_some(&mut args, ["p1", "p2"], 1);
            let mut p1 = point::new(&need(p1), None, None);
            let mut p2 = optional(p2);
            if let Some(p) = p2 {
                let mut v = point::normalize_dimension(&[p1.clone(), point::new(&p, None, None)]);
                p2 = v.pop();
                p1 = v.remove(0);
            }
            match p1.args().len() {
                2 => ray2d(&p1, p2, args.take("angle")),
                3 => line3d(C::Ray3D, &p1, p2, args.take("direction_ratio")),
                _ => {
                    let p2 = p2.unwrap_or_else(|| text("None"));
                    expr(line::ray(&p1, &p2))
                }
            }
        }
        "line.Ray2D" => {
            let [p1, pt, angle] = bind(&mut args, ["p1", "pt", "angle"], 1);
            ray2d(&need(p1), optional(pt), given(angle))
        }
        "line.Line3D" | "line.Ray3D" => {
            let cls = if name == "line.Line3D" {
                C::Line3D
            } else {
                C::Ray3D
            };
            let [p1, pt, ratio] = bind(&mut args, ["p1", "pt", "direction_ratio"], 1);
            line3d(cls, &need(p1), optional(pt), ratio)
        }
        "line.Segment" | "line.Segment2D" | "line.Segment3D" => {
            let [p1, p2] = bind(&mut args, ["p1", "p2"], 2).map(need);
            expr(match name {
                "line.Segment" => line::segment(&p1, &p2),
                "line.Segment2D" => construct(C::Segment2D, &p1, &p2),
                _ => construct(C::Segment3D, &p1, &p2),
            })
        }
        "plane.Plane" => new_plane(args),
        "util.intersection" => {
            let pairwise = flag(args.take("pairwise"), false);
            list(util::intersection(&all(&args), pairwise))
        }
        "util.are_coplanar" => Obj::Bool(util::are_coplanar(&all(&args))),
        "util.are_similar" => {
            let [a, b] = args.bind(["e1", "e2"], 2).map(need);
            Obj::Bool(util::are_similar(&a, &b))
        }
        "util.centroid" => util::centroid(&all(&args)).map_or(Obj::None, expr),
        "util.closest_points" => pairs(util::closest_points(&all(&args))),
        "util.farthest_points" => pairs(util::farthest_points(&all(&args))),
        "util.convex_hull" => {
            if flag(args.take("polygon"), true) {
                return Ok(expr(util::convex_hull(&all(&args))));
            }
            match util::convex_hull_sides(&all(&args)) {
                util::Hull::One(e) => Obj::tuple(vec![expr(e), Obj::None]),
                util::Hull::Sides(u, l) => Obj::tuple(vec![list(u), list(l)]),
            }
        }
        "util.find" => {
            let [x, eq] = args.bind(["x", "equation"], 2).map(need);
            expr(util::find(&x, &eq))
        }
        "util._ordered_points" => {
            let [p] = args.bind(["p"], 1);
            let v = eval_items(&p.expect("required"));
            tuple_of(util::ordered_points(&v))
        }
        "util.idiff" => {
            let [eq, y, x, n] = args.bind(["eq", "y", "x", "n"], 3);
            let y = y.expect("required");
            let dep = matches!(y, Obj::Tuple(_) | Obj::List(_)).then(|| eval_items(&y));
            let y = match &dep {
                Some(dep) => match dep.first() {
                    Some(y) => y.clone(),
                    None => raise(ErrorKind::IndexError, "list index out of range"),
                },
                None => geo(&y),
            };
            let n = n.map_or(1, |n| small(&n, "idiff with n"));
            let v = util::idiff(&sympified(eq), &y, dep.as_deref(), &sympified(x), n);
            v.map_or(Obj::None, expr)
        }
        _ => return Err(args),
    })
}

fn eval_items(o: &Obj) -> Vec<Expr> {
    crate::parsing::dispatch::iterate(o)
        .iter()
        .map(geo)
        .collect()
}

fn pairs(v: Vec<(Expr, Expr)>) -> Obj {
    let v = v.into_iter().map(|(a, b)| tuple_of([a, b]));
    eval::new_set(v.collect())
}

/// [`Args::bind`] where the class ignores other keywords.
fn bind<const K: usize>(args: &mut Args, names: [&str; K], required: usize) -> [Option<Obj>; K] {
    args.kw.retain(|(k, _)| names.contains(&k.as_str()));
    args.bind(names, required)
}

/// [`Args::bind`], leaving the other keywords in `args`.
fn bind_some<const K: usize>(
    args: &mut Args,
    names: [&str; K],
    required: usize,
) -> [Option<Obj>; K] {
    let rest = args
        .kw
        .extract_if(.., |(k, _)| !names.contains(&k.as_str()))
        .collect();
    let bound = args.bind(names, required);
    args.kw = rest;
    bound
}

/// An item of the `Tuple(*coords)` a Point makes.
fn coordinate(o: &Obj) -> Expr {
    match o {
        Obj::Str(t) => crate::sympify::sympify_str(t, true),
        o => geo(o),
    }
}

fn new_point(cls: C, mut args: Args) -> Obj {
    let dim = given(args.take("dim")).map(|d| small(&d, "Point with a dim"));
    let dim = match dim {
        // (no coordinates and a negative dim: `(S.Zero,)*dim` is empty)
        Some(d) if d < 0 && args.pos.is_empty() => raise(
            ErrorKind::ValueError,
            "Point requires 2 or more coordinates or keyword `dim` > 1.",
        ),
        Some(d) if d < 0 => not_ported("a Point with a negative dim"),
        d => d.map(|d| d as usize),
    };
    let evaluate = args.take("evaluate").map(|e| e.truthy());
    let on_morph = match args.take("on_morph") {
        None => OnMorph::Ignore,
        Some(Obj::Str(t)) => match &*t {
            "ignore" => OnMorph::Ignore,
            "warn" => OnMorph::Warn,
            "error" => OnMorph::Error,
            _ => OnMorph::Invalid,
        },
        Some(_) => OnMorph::Invalid,
    };
    if cls != C::Point && args.take("_nocheck").is_some_and(|v| v.truthy()) {
        not_ported("Point2D with _nocheck");
    }
    let coords = match args.pos.as_slice() {
        [one] => geo(one),
        many => tuple(many.iter().map(coordinate).collect()),
    };
    let dim = match cls {
        C::Point2D => Some(2),
        C::Point3D => Some(3),
        _ => dim,
    };
    expr(point::new_morph(&coords, dim, evaluate, on_morph))
}

/// `Line(*args, **kwargs)`.
fn new_line(mut args: Args) -> Obj {
    let equation =
        |o: &Obj| matches!(o, Obj::Expr(e) if e.is_a(Tag::Expr) || e.is_cls(C::Equality));
    if let [o] = args.pos.as_slice()
        && equation(o)
    {
        let e = geo(o);
        let (x, y) = if args.kw.is_empty() {
            (Some(text("x")), Some(text("y")))
        } else {
            (
                args.take("x").map(|o| geo(&o)),
                args.take("y").map(|o| geo(&o)),
            )
        };
        if !args.kw.is_empty() {
            raise(ErrorKind::ValueError, "expecting only x and y as keywords");
        }
        return expr(line::line_equation(&e, x.as_ref(), y.as_ref()));
    }
    let Some(p1) = args.pos.first() else {
        return Obj::None;
    };
    let mut p1 = geo(p1);
    let mut p2 = given(args.pos.get(1).cloned()).map(|o| geo(&o));
    if is_linear(&p1) {
        if p2.as_ref().is_some_and(Expr::truthy) {
            raise(
                ErrorKind::ValueError,
                "If p1 is a LinearEntity, p2 must be None.",
            );
        }
        p2 = None;
    } else {
        p1 = point::new(&p1, None, None);
        p2 = p2.map(|p| point::new(&p, None, None));
    }
    match entity::ambient_dimension(&p1) {
        2 => line2d(&p1, p2, given(args.take("slope"))),
        3 => line3d(C::Line3D, &p1, p2, args.take("direction_ratio")),
        _ if is_linear(&p1) => expr(line::line_of(&p1)),
        _ => expr(line::line(&p1, &p2.unwrap_or_else(|| text("None")))),
    }
}

/// `Line2D(p1, pt, slope)`.
fn line2d(p1: &Expr, mut pt: Option<Expr>, slope: Option<Obj>) -> Obj {
    let mut p1 = p1.clone();
    if is_linear(&p1) {
        if pt.is_some() {
            raise(
                ErrorKind::ValueError,
                "When p1 is a LinearEntity, pt should be None",
            );
        }
        let mut v = point::normalize_dimension_to(p1.args(), Some(2));
        pt = v.pop();
        p1 = v.remove(0);
    } else {
        p1 = point::new(&p1, Some(2), None);
    }
    expr(match (pt, slope) {
        (Some(pt), None) => construct(C::Line2D, &p1, &pt),
        (None, Some(slope)) => line::line_slope(&p1, &sympify_expr(&slope)),
        _ => raise(
            ErrorKind::ValueError,
            "A 2nd Point or keyword \"slope\" must be used.",
        ),
    })
}

/// `Ray2D(p1, pt, angle)`.
fn ray2d(p1: &Expr, pt: Option<Expr>, angle: Option<Obj>) -> Obj {
    let p1 = point::new(p1, Some(2), None);
    expr(match (pt, given(angle)) {
        (Some(pt), None) => construct(C::Ray2D, &p1, &pt),
        (None, Some(angle)) => line::ray_angle(&p1, &sympify_expr(&angle)),
        _ => raise(
            ErrorKind::ValueError,
            "A 2nd point or keyword \"angle\" must be used.",
        ),
    })
}

/// `Line3D(p1, pt, direction_ratio)` and `Ray3D`.
fn line3d(cls: C, p1: &Expr, mut pt: Option<Expr>, ratio: Option<Obj>) -> Obj {
    let mut p1 = p1.clone();
    if p1.is_a(Tag::LinearEntity3D) {
        if pt.is_some() {
            raise(
                ErrorKind::ValueError,
                "if p1 is a LinearEntity, pt must be None.",
            );
        }
        pt = Some(p1.arg(1).clone());
        p1 = p1.arg(0).clone();
    } else {
        p1 = point::new(&p1, Some(3), None);
    }
    let ratio = ratio.map_or_else(Vec::new, |r| {
        let r = geo(&r);
        if !point::is_sequence(&r) {
            type_error(format!("object of type '{}' has no len()", r.class_name()));
        }
        r.args().to_vec()
    });
    expr(match (pt, ratio.len()) {
        (Some(pt), 0) => construct(cls, &p1, &pt),
        (None, 3) => line::with_direction_ratio(cls, &p1, &ratio),
        _ => raise(
            ErrorKind::ValueError,
            "A 2nd Point or keyword \"direction_ratio\" must be used.",
        ),
    })
}

fn new_plane(mut args: Args) -> Obj {
    let [p1, a, b] = bind_some(&mut args, ["p1", "a", "b"], 1);
    let p1 = need(p1);
    let (a, b) = (optional(a), optional(b));
    if let (Some(a), Some(b)) = (&a, &b)
        && a.truthy()
        && b.truthy()
    {
        return expr(plane::through(&p1, a, b));
    }
    let normal = args.take("normal_vector").map(|n| geo(&n)).or(a);
    let evaluate = flag(args.take("evaluate"), true);
    expr(plane::with_normal(
        &p1,
        &normal.unwrap_or_else(|| text("None")),
        evaluate,
    ))
}

// ---------------------------------------------------------------------------
// methods

/// The class of `sympy.geometry` that `o` is: `Point`, `Line3D`, ...
fn class_named(o: &Obj) -> Option<&'static str> {
    let Obj::Entry(e) = o else {
        return None;
    };
    let name = e.target.strip_prefix("sympy.geometry.")?;
    let (module, name) = name.split_once('.')?;
    (matches!(module, "point" | "line" | "plane" | "entity")
        && name.starts_with(|c: char| c.is_ascii_uppercase()))
    .then_some(name)
}

fn is_mine(e: &Expr) -> bool {
    is_point(e) || is_linear(e) || e.is_cls(C::Plane)
}

fn method(obj: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    if let Some(class) = class_named(obj) {
        // Class.method(self, ...), or one without a self
        let space = matches!(class, "Point3D");
        let dim = match class {
            "Point2D" => Some(2),
            "Point3D" => Some(3),
            _ => None,
        };
        if class.starts_with("Point") {
            match name {
                "_normalize_dimension" => {
                    let on_morph = args.take("on_morph");
                    let dim = given(args.take("dim"))
                        .map(|d| small(&d, "a dim") as usize)
                        .or(dim);
                    args.no_more_keywords();
                    let v = all(&args);
                    if matches!(&on_morph, Some(Obj::Str(t)) if &**t == "error") {
                        let n = |p: &Expr| entity::ambient_dimension(p);
                        let d = dim.or_else(|| v.iter().map(n).max());
                        if v.iter().any(|p| Some(n(p)) != d) {
                            raise(ErrorKind::ValueError, "Dimension needs to be changed");
                        }
                    }
                    return Ok(list(point::normalize_dimension_to(&v, dim)));
                }
                "affine_rank" => {
                    return Ok(Obj::Int(Int::from(point::affine_rank(&all(&args)))));
                }
                "are_coplanar" => {
                    return Ok(Obj::Bool(point::are_coplanar_in(&all(&args), dim)));
                }
                "project" => {
                    let [a, b] = args.bind(["a", "b"], 2).map(need);
                    return Ok(expr(point::project(&a, &b)));
                }
                // (`self` is only one more point here)
                "is_collinear" => return Ok(Obj::Bool(collinear(&all(&args)))),
                "are_collinear" if space => {
                    return Ok(Obj::Bool(collinear(&all(&args))));
                }
                _ => {}
            }
        }
        match (class, name) {
            ("Plane", "are_concurrent") => {
                return Ok(planes_concurrent(&args));
            }
            (_, "are_concurrent") => {
                return Ok(Obj::Bool(line::are_concurrent(&all(&args))));
            }
            _ => {}
        }
        if args.pos.is_empty() {
            not_ported(format!("{class}.{name} without a self"));
        }
        let module = match class {
            "GeometryEntity" => "entity",
            _ => "line",
        };
        let own = format!("sympy.geometry.{module}.{class}__{name}");
        if let Some(f) = crate::parsing::pyrun::library::python_object(&own) {
            return Ok(crate::parsing::dispatch::call(&f, args.pos, args.kw));
        }
        let slf = args.pos.remove(0);
        let ok = matches!(&slf, Obj::Expr(e) if match class {
            _ if class.starts_with("Point") => is_point(e),
            "Plane" => e.is_cls(C::Plane),
            "GeometryEntity" | "GeometrySet" => is_entity(e),
            _ => is_linear(e),
        });
        if !ok || name == "__new__" {
            not_ported(format!("{class}.{name} of a {}", type_name(&slf)));
        }
        if class == "Point" && name == "intersection" {
            let [o] = args.bind(["other"], 1).map(need);
            return Ok(list(point::intersection(&geo(&slf), &o)));
        }
        if class == "GeometryEntity" {
            let e = geo(&slf);
            let [o] = args.bind(["o"], 1).map(need);
            return Ok(match name {
                "encloses" => fuzzy(entity::default_encloses(&e, &o)),
                "equals" => Obj::Bool(e == o),
                _ => not_ported(format!("GeometryEntity.{name}")),
            });
        }
        return Ok(method(&slf, name, args)
            .unwrap_or_else(|_| not_ported(format!("{class}.{name} called on the class"))));
    }
    let Obj::Expr(e) = obj else {
        return Err(args);
    };
    if !is_entity(e) {
        return Err(args);
    }
    if is_point(e) {
        args = match point_method(e, name, args) {
            Ok(v) => return Ok(v),
            Err(args) => args,
        };
    } else if is_linear(e) {
        args = match line_method(e, name, args) {
            Ok(v) => return Ok(v),
            Err(args) => args,
        };
    } else if e.is_cls(C::Plane) {
        args = match plane_method(e, name, args) {
            Ok(v) => return Ok(v),
            Err(args) => args,
        };
    }
    entity_method(e, name, args)
}

/// `Point.is_collinear(*points)`: without points, `self` is missing.
fn collinear(points: &[Expr]) -> bool {
    if points.is_empty() {
        type_error("Point.is_collinear() missing 1 required positional argument: 'self'");
    }
    point::is_collinear(points)
}

/// The methods every entity has.
fn entity_method(e: &Expr, name: &str, mut args: Args) -> Result<Obj, Args> {
    let zero = || s::zero();
    let number = |o: Option<Obj>, default: fn() -> Expr| o.map_or_else(default, |o| geo(&o));
    let one = |args: &mut Args| {
        let [o] = args.bind(["o"], 1);
        need(o)
    };
    Ok(match name {
        "intersection" => list(entity::intersection(e, &one(&mut args))),
        "__cmp__" => Obj::Int(compare(e, &one(&mut args)).into()),
        "encloses" => fuzzy(entity::encloses(e, &one(&mut args))),
        "encloses_point" => fuzzy(entity::encloses_point(e, &one(&mut args))),
        "equals" => {
            let [o] = args.bind(["o"], 1);
            let o = o.expect("required");
            match &o {
                Obj::Expr(x) => fuzzy(entity::equals(e, x)),
                _ => Obj::Bool(false),
            }
        }
        "is_similar" => Obj::Bool(entity::is_similar(e, &one(&mut args))),
        "distance" => expr(entity::distance(e, &one(&mut args))),
        "reflect" => expr(entity::reflect(e, &one(&mut args))),
        "rotate" => {
            let [angle, pt] = args.bind(["angle", "pt"], 1);
            expr(entity::rotate(e, &need(angle), optional(pt).as_ref()))
        }
        "translate" => {
            let [x, y] = args.bind(["x", "y"], 0);
            expr(entity::translate(e, &number(x, zero), &number(y, zero)))
        }
        "scale" => {
            let [x, y, pt] = args.bind(["x", "y", "pt"], 0);
            let (x, y) = (number(x, s::one), number(y, s::one));
            expr(entity::scale(e, &x, &y, optional(pt).as_ref()))
        }
        "_repr_svg_" => {
            args.bind::<0>([], 0);
            svg::repr_svg(e).map_or(Obj::None, |t| Obj::str(&t))
        }
        "_svg" => {
            let [scale, color] = args.bind(["scale_factor", "fill_color"], 0);
            let scale = match scale {
                None => 1.0,
                Some(Obj::Float(x)) => x,
                Some(Obj::Int(i)) => i.to_f64().unwrap_or(f64::INFINITY),
                Some(_) => not_ported("_svg with this scale_factor"),
            };
            let color = match color {
                None => "#66cc99".to_string(),
                Some(Obj::Str(t)) => t.to_string(),
                Some(_) => not_ported("_svg with this fill_color"),
            };
            Obj::str(&svg::svg(e, &float_repr(2.0 * scale), &color))
        }
        "arbitrary_point" => {
            let [t] = args.bind(["parameter"], 0);
            let t = t.map_or_else(|| text("t"), |t| geo(&t));
            expr(entity::arbitrary_point(e, &t))
        }
        "parameter_value" => {
            let [other, t] = args.bind(["other", "t"], 2);
            let t = t.expect("required");
            let v = entity::parameter_value(e, &need(other), &geo(&t));
            dict(v.into_iter().map(|(_, v)| ((), expr(v))), |()| t.clone())
        }
        "is_disjoint" | "is_subset" | "is_superset" | "is_proper_subset" | "is_proper_superset"
        | "union" | "intersect"
            if e.is_a(Tag::GeometrySet) =>
        {
            if name.ends_with("set")
                && matches!(args.pos.as_slice(), [Obj::Tuple(t)] if t.len() != 1)
            {
                // ("Unknown argument '%s'" % other)
                type_error("not all arguments converted during string formatting");
            }
            if matches!(name, "intersect" | "is_disjoint")
                && matches!(args.pos.as_slice(), [Obj::None])
            {
                entity::no_attribute(&text("None"), "is_Union");
            }
            let o = one(&mut args);
            match name {
                "union" => expr(sets::union(vec![e.clone(), o])),
                "intersect" => expr(sets::intersection(vec![e.clone(), o])),
                "is_disjoint" => {
                    let v = sets::intersection(vec![e.clone(), o]);
                    Obj::Bool(v.is_cls(C::EmptySet))
                }
                "is_subset" => fuzzy(sets::is_subset(e, &o)),
                "is_superset" => fuzzy(sets::is_superset(e, &o)),
                "is_proper_subset" => fuzzy(sets::is_proper_subset(e, &o)),
                _ => fuzzy(sets::is_proper_superset(e, &o)),
            }
        }
        // (`Set.contains` gives a Boolean)
        "contains" if e.is_a(Tag::GeometrySet) => {
            let o = one(&mut args);
            expr(sets::boolean(entity::set_contains(e, &o)))
        }
        _ => return Err(args),
    })
}

fn point_method(e: &Expr, name: &str, mut args: Args) -> Result<Obj, Args> {
    let space = e.is_cls(C::Point3D);
    let p = |args: &mut Args| {
        let [p] = args.bind(["p"], 1);
        need(p)
    };
    Ok(match name {
        "__add__" | "__sub__" | "__mul__" | "__truediv__" => {
            let [o] = args.bind(["other"], 1);
            let op = match name {
                "__add__" => Kind::Add,
                "__sub__" => Kind::Sub,
                "__mul__" => Kind::Mult,
                _ => Kind::Div,
            };
            return Ok(binop(op, &expr(e.clone()), &o.expect("required")).expect("a point"));
        }
        "__rmul__" => expr(point::mul(e, &p(&mut args))),
        "__radd__" | "__rsub__" => {
            // a.__add__(self), a.__sub__(self)
            let a = p(&mut args);
            if !is_point(&a) {
                not_ported(format!("Point.{name} of no point"));
            }
            expr(if name == "__radd__" {
                point::add(&a, e)
            } else {
                point::sub(&a, e)
            })
        }
        "distance" => expr(point::distance(e, &p(&mut args))),
        "dot" => expr(point::dot(e, &p(&mut args))),
        "midpoint" => expr(point::midpoint(e, &p(&mut args))),
        "taxicab_distance" => expr(point::taxicab_distance(e, &p(&mut args))),
        "canberra_distance" => expr(point::canberra_distance(e, &p(&mut args))),
        "is_scalar_multiple" => Obj::Bool(point::is_scalar_multiple(e, &p(&mut args))),
        "is_collinear" | "is_concyclic" | "are_coplanar" | "affine_rank" => {
            args.no_more_keywords();
            let mut v = all(&args);
            if name == "are_coplanar" {
                let dim = (!e.is_cls(C::Point)).then_some(e.args().len());
                return Ok(Obj::Bool(point::are_coplanar_in(&v, dim)));
            } else if name == "affine_rank" {
                return Ok(Obj::Int(Int::from(point::affine_rank(&v))));
            }
            v.insert(0, e.clone());
            Obj::Bool(if name == "is_collinear" {
                point::is_collinear(&v)
            } else {
                point::is_concyclic(&v)
            })
        }
        "project" => {
            let [a, b] = args.bind(["a", "b"], 2).map(need);
            expr(point::project(&a, &b))
        }
        "are_collinear" if space => Obj::Bool(collinear(&all(&args))),
        "direction_ratio" if space => list(point::direction_ratio(e, &p(&mut args))),
        "direction_cosine" if space => list(point::direction_cosine(e, &p(&mut args))),
        "translate" if space => {
            let [x, y, z] = args
                .bind(["x", "y", "z"], 0)
                .map(|o| o.map_or_else(s::zero, |o| geo(&o)));
            expr(point::translate3(e, &x, &y, &z))
        }
        "scale" if space => {
            let [x, y, z, pt] = args.bind(["x", "y", "z", "pt"], 0);
            let [x, y, z] = [x, y, z].map(|o| o.map_or_else(s::one, |o| geo(&o)));
            expr(point::scale3(e, &x, &y, &z, optional(pt).as_ref()))
        }
        "transform" if !e.is_cls(C::Point) => {
            let [m] = args.bind(["matrix"], 1);
            let m = m.expect("required");
            let n = e.args().len() + 1;
            let m = match matobj::matrix(&m) {
                Some(m) if m.shape() == (n, n) => m,
                None if !matches!(&m, Obj::Expr(e) if !e.is_a(Tag::MatrixExpr)) => {
                    not_ported(format!("Point.transform by a {}", type_name(&m)))
                }
                _ => raise(
                    ErrorKind::ValueError,
                    format!("matrix must be a {n}x{n} matrix"),
                ),
            };
            let m = if space { m.transpose() } else { m };
            let mut row = e.args().to_vec();
            row.push(s::one());
            let mut v = Mat::new(MatClass::Dense, 1, n, row).matmul(&m).flat();
            v.pop();
            expr(point::new(&tuple(v), None, None))
        }
        _ => return Err(args),
    })
}

/// `contains`' answer as the object it is.
fn fuzzy_obj(v: crate::relational::Fuzzy) -> Obj {
    match v {
        crate::relational::Fuzzy::Py(b) => fuzzy(b),
        crate::relational::Fuzzy::Sym(e) => expr(e),
    }
}

fn line_method(e: &Expr, name: &str, mut args: Args) -> Result<Obj, Args> {
    let p = |args: &mut Args| {
        let [p] = args.bind(["p"], 1);
        need(p)
    };
    Ok(match name {
        "contains" => fuzzy_obj(line::contains_value(e, &p(&mut args))),
        "angle_between" => expr(line::angle_between(e, &p(&mut args))),
        "smallest_angle_between" => expr(line::smallest_angle_between(e, &p(&mut args))),
        "closing_angle" if e.is_cls(C::Ray2D) => expr(line::closing_angle(e, &p(&mut args))),
        "are_concurrent" => Obj::Bool(line::are_concurrent(&all(&args))),
        "is_parallel" => Obj::Bool(line::is_parallel(e, &p(&mut args))),
        "is_perpendicular" => fuzzy(line::is_perpendicular(e, &p(&mut args))),
        "parallel_line" => expr(line::parallel_line(e, &p(&mut args))),
        "perpendicular_line" => expr(line::perpendicular_line(e, &p(&mut args))),
        "perpendicular_segment" => expr(line::perpendicular_segment(e, &p(&mut args))),
        "projection" => expr(line::projection(e, &p(&mut args))),
        "bisectors" => list(line::bisectors(e, &p(&mut args))),
        "perpendicular_bisector" if is_segment(e) => {
            let [p] = args.bind(["p"], 0);
            expr(line::perpendicular_bisector(e, optional(p).as_ref()))
        }
        "equation" if e.is_cls(C::Line2D) => {
            let [x, y] = args.bind(["x", "y"], 0);
            let or = |o: Option<Obj>, name: &str| o.map_or_else(|| text(name), |o| geo(&o));
            expr(line::equation(e, &or(x, "x"), &or(y, "y")))
        }
        "equation" if e.is_cls(C::Line3D) => {
            let [x, y, z] = args.bind(["x", "y", "z"], 0);
            let or = |o: Option<Obj>, name: &str| o.map_or_else(|| text(name), |o| geo(&o));
            expr(line::equation3(e, &or(x, "x"), &or(y, "y"), &or(z, "z")))
        }
        "plot_interval" => {
            let [t] = args.bind(["parameter"], 0);
            let t = t.map_or_else(|| text("t"), |t| geo(&t));
            let (t, a, b) = line::plot_interval(e, &t);
            Obj::list(vec![expr(t), Obj::Int(a.into()), Obj::Int(b.into())])
        }
        "random_point" => {
            let [seed] = args.bind(["seed"], 0);
            expr(with_random(seed, |rng| line::random_point(e, rng)))
        }
        _ => return Err(args),
    })
}

/// Runs `f` on `random.Random(seed)`, or without a seed on Python's own
/// generator.
fn with_random<T>(seed: Option<Obj>, f: impl FnOnce(&mut rsympy_num::PyRandom) -> T) -> T {
    match given(seed) {
        None => crate::ctx::with_py_random(f),
        Some(Obj::Int(i)) if !i.is_negative() => f(&mut rsympy_num::PyRandom::new(&i)),
        Some(_) => not_ported("random_point with this seed"),
    }
}

fn plane_method(e: &Expr, name: &str, mut args: Args) -> Result<Obj, Args> {
    let p = |args: &mut Args| {
        let [p] = args.bind(["o"], 1);
        need(p)
    };
    Ok(match name {
        "angle_between" => plane::angle_between(e, &p(&mut args)).map_or(Obj::None, expr),
        "arbitrary_point" => {
            let [u, v] = args.bind(["u", "v"], 0).map(|o| {
                // `u or 't'`
                optional(o.filter(Obj::truthy))
            });
            if u.is_none() && v.is_some() {
                not_ported("Plane.arbitrary_point with v alone");
            }
            expr(plane::arbitrary_point(e, u.as_ref(), v.as_ref()))
        }
        "are_concurrent" => planes_concurrent(&args),
        "equation" => {
            let v = args.bind(["x", "y", "z"], 0);
            let names = ["x", "y", "z"];
            let xyz: [Expr; 3] = std::array::from_fn(|i| {
                optional(v[i].clone().filter(Obj::truthy)).unwrap_or_else(|| {
                    crate::symbol::symbol_with(names[i], &[(crate::Fact::Real, true)])
                })
            });
            expr(plane::equation(e, &xyz))
        }
        "is_coplanar" => fuzzy(plane::is_coplanar(e, &p(&mut args))),
        "is_parallel" => fuzzy(plane::is_parallel(e, &p(&mut args))),
        "is_perpendicular" => Obj::Bool(plane::is_perpendicular(e, &p(&mut args))),
        "parallel_plane" => expr(plane::parallel_plane(e, &p(&mut args))),
        "perpendicular_line" => expr(plane::perpendicular_line(e, &p(&mut args))),
        "perpendicular_plane" => {
            args.no_more_keywords();
            if let [o] = args.pos.as_slice() {
                // pts[0] + Point3D(*dir)
                let set = o
                    .as_expr()
                    .is_some_and(|o| o.is_a(Tag::Set) && !is_point(o));
                match o {
                    Obj::Tuple(_) | Obj::List(_) => type_error("can only concatenate tuple"),
                    _ if set => type_error("unsupported operand type(s) for +"),
                    Obj::None => entity::no_attribute(&text("None"), "__add__"),
                    Obj::Expr(o) if o.is_cls(C::Plane) => entity::no_attribute(o, "__add__"),
                    _ => {}
                }
            }
            expr(plane::perpendicular_plane(e, &all(&args)))
        }
        "parameter_value" => {
            let [other, u, v] = args.bind(["other", "u", "v"], 2);
            let (u, v) = (need(u), optional(v));
            match plane::parameter_value(e, &need(other), &u, v.as_ref()) {
                Ok(v) => dict(v.into_iter().map(|(k, v)| (k, expr(v))), expr),
                Err(p) => expr(p),
            }
        }
        "projection" => expr(plane::projection(e, &p(&mut args))),
        "projection_line" => expr(plane::projection_line(e, &p(&mut args))),
        "random_point" => {
            let [seed] = args.bind(["seed"], 0);
            expr(with_random(seed, |rng| plane::random_point(e, rng)))
        }
        _ => return Err(args),
    })
}

// ---------------------------------------------------------------------------
// attributes

/// The public methods of the entities.
static METHODS: [&str; 71] = [
    "_repr_svg_",
    "_svg",
    "__add__",
    "__sub__",
    "__mul__",
    "__truediv__",
    "intersect",
    "is_disjoint",
    "is_proper_subset",
    "is_proper_superset",
    "is_subset",
    "is_superset",
    "union",
    "affine_rank",
    "angle_between",
    "arbitrary_point",
    "are_collinear",
    "are_concurrent",
    "are_coplanar",
    "bisectors",
    "canberra_distance",
    "closing_angle",
    "contains",
    "direction_cosine",
    "direction_ratio",
    "distance",
    "dot",
    "encloses",
    "encloses_point",
    "equals",
    "equation",
    "intersection",
    "is_collinear",
    "is_concyclic",
    "is_coplanar",
    "is_parallel",
    "is_perpendicular",
    "is_scalar_multiple",
    "is_similar",
    "is_tangent",
    "midpoint",
    "normal_lines",
    "tangent_lines",
    "parallel_line",
    "parallel_plane",
    "parameter_value",
    "perpendicular_bisector",
    "perpendicular_line",
    "perpendicular_plane",
    "perpendicular_segment",
    "plot_interval",
    "project",
    "projection",
    "projection_line",
    "random_point",
    "reflect",
    "rotate",
    "scale",
    "smallest_angle_between",
    "spin",
    "taxicab_distance",
    "transform",
    "translate",
    "evolute",
    "auxiliary_circle",
    "director_circle",
    "second_moment_of_area",
    "polar_second_moment_of_area",
    "section_modulus",
    "cut_section",
    "first_moment_of_area",
];

/// The properties of `Set`.
const SET_ATTRIBUTES: [&str; 11] = [
    "is_empty",
    "is_finite_set",
    "is_open",
    "is_closed",
    "is_iterable",
    "inf",
    "sup",
    "boundary",
    "interior",
    "closure",
    "measure",
];

fn attribute(obj: &Obj, name: &str) -> Option<Obj> {
    if class_named(obj).is_some() && (METHODS.contains(&name) || name == "_normalize_dimension") {
        return Some(Obj::Method(Rc::new((obj.clone(), name.to_string()))));
    }
    let Obj::Expr(e) = obj else {
        return None;
    };
    if !is_entity(e) {
        return None;
    }
    Some(match name {
        "bounds" => tuple_of(entity::bounds(e)),
        "ambient_dimension" => int(entity::ambient_dimension(e)),
        "is_number" => Obj::Bool(false),
        _ if e.is_a(Tag::GeometrySet) && SET_ATTRIBUTES.contains(&name) => match name {
            "is_empty" => fuzzy(sets::is_empty(e)),
            "is_finite_set" => fuzzy(sets::is_finite_set(e)),
            "is_open" => fuzzy(sets::is_open(e)),
            "is_closed" => fuzzy(sets::is_closed(e)),
            "is_iterable" => Obj::Bool(false),
            "inf" => expr(sets::inf(e)),
            "sup" => expr(sets::sup(e)),
            "boundary" => expr(sets::boundary(e)),
            "interior" => expr(sets::interior(e)),
            "closure" => expr(sets::closure(e)),
            _ => expr(sets::measure(e)),
        },
        _ if METHODS.contains(&name)
            && !(is_linear(e)
                && matches!(name, "midpoint" | "direction_ratio" | "direction_cosine")) =>
        {
            crate::parsing::calls::check_attribute(e, name);
            Obj::Method(Rc::new((obj.clone(), name.to_string())))
        }
        _ if is_point(e) => return point_attribute(e, name),
        _ if is_linear(e) => return line_attribute(e, name),
        "p1" if e.is_cls(C::Plane) => expr(e.arg(0).clone()),
        "normal_vector" if e.is_cls(C::Plane) => expr(e.arg(1).clone()),
        _ => return None,
    })
}

fn point_attribute(e: &Expr, name: &str) -> Option<Obj> {
    let known = !e.is_cls(C::Point);
    Some(match name {
        "x" if known => expr(point::x(e)),
        "y" if known => expr(point::y(e)),
        "z" if e.is_cls(C::Point3D) => expr(point::z(e)),
        "coordinates" if known => tuple_of(e.args().to_vec()),
        "is_zero" => fuzzy(point::is_zero(e)),
        "is_nonzero" => fuzzy(point::is_zero(e).map(|b| !b)),
        "length" => expr(s::zero()),
        "origin" => expr(point::origin(e)),
        "orthogonal_direction" => expr(point::orthogonal_direction(e)),
        "unit" => expr(point::unit(e)),
        _ => return None,
    })
}

fn line_attribute(e: &Expr, name: &str) -> Option<Obj> {
    let flat = e.is_a(Tag::LinearEntity2D);
    let space = e.is_a(Tag::LinearEntity3D);
    Some(match name {
        "p1" => expr(line::p1(e).clone()),
        "p2" => expr(line::p2(e).clone()),
        "points" => tuple_of(e.args().to_vec()),
        "direction" => expr(line::direction(e)),
        "length" => expr(line::length(e)),
        "slope" if flat => expr(line::slope(e)),
        "coefficients" if e.is_cls(C::Line2D) => tuple_of(line::coefficients(e)),
        "source" if is_ray(e) => expr(line::p1(e).clone()),
        "xdirection" if is_ray(e) => expr(line::ray_direction(e, 0)),
        "ydirection" if is_ray(e) => expr(line::ray_direction(e, 1)),
        "zdirection" if e.is_cls(C::Ray3D) => expr(line::ray_direction(e, 2)),
        "midpoint" if is_segment(e) => expr(line::midpoint(e)),
        "direction_ratio" if space => list(line::direction_ratio(e)),
        "direction_cosine" if space => list(point::direction_cosine(line::p1(e), line::p2(e))),
        _ => return None,
    })
}

// ---------------------------------------------------------------------------
// operators

fn entity_of(o: &Obj) -> Option<&Expr> {
    o.as_expr().filter(|e| is_entity(e))
}

fn binop(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    let (x, y) = (entity_of(a), entity_of(b));
    if x.is_none() && y.is_none() {
        return None;
    }
    let unsupported = || -> ! {
        type_error(format!(
            "unsupported operand type(s) for {op:?}: '{}' and '{}'",
            type_name(a),
            type_name(b)
        ))
    };
    if let Some(x) = x
        && is_point(x)
    {
        return Some(expr(match op {
            Kind::Add => point::add(x, &geo(b)),
            Kind::Sub => point::sub(x, &subtrahend(b)),
            Kind::Mult => point::mul(x, &factor(b)),
            Kind::Div => point::div(x, &factor(b)),
            _ => unsupported(),
        }));
    }
    if let (Some(x), Some(y)) = (x, y)
        && x.cls() == y.cls()
        && !matches!(
            op,
            Kind::Add | Kind::Sub | Kind::Mult | Kind::BitOr | Kind::BitXor | Kind::BitAnd
        )
    {
        // (no reflected operator is asked of two objects of one class)
        unsupported();
    }
    // a.__truediv__(b)
    if op == Kind::Div && y.is_some() && a.as_expr().is_some_and(|e| e.is_a(Tag::Set)) {
        entity::no_attribute(a.as_expr()?, "__truediv__");
    }
    // two sets, and the powers of one
    let is_set = |o: &Obj| o.as_expr().is_some_and(|e| e.is_a(Tag::Set));
    if is_set(a) && is_set(b) {
        let (x, y) = (a.as_expr()?, b.as_expr()?);
        return Some(expr(match op {
            Kind::Add => ops::add(x, y),
            Kind::Sub => ops::sub(x, y),
            Kind::Mult => ops::mul(x, y),
            Kind::BitOr => ops::bitor(x, y),
            Kind::BitXor => ops::bitxor(x, y),
            Kind::BitAnd => ops::bitand(x, y),
            _ => unsupported(),
        }));
    }
    if op == Kind::Pow && is_set(a) {
        if !matches!(b, Obj::Int(_) | Obj::Float(_) | Obj::Expr(_)) {
            unsupported();
        }
        let b = sympify_expr(b);
        if !b.is_a(Tag::Expr) {
            unsupported();
        }
        return Some(expr(ops::pow(a.as_expr()?, &b)));
    }
    // The left operand has no such operator for an entity, and what
    // GeometryEntity's reflected ones do is to call it again.
    if y.is_some_and(is_point) && op == Kind::Mult {
        // Point.__rmul__
        match a {
            Obj::Expr(e) if e.is_cls(C::Tuple) => not_ported("a Tuple times a Point"),
            Obj::Tuple(_) | Obj::List(_) | Obj::Str(_) => {
                not_ported("a Python sequence times a Point")
            }
            _ => return Some(expr(point::mul(y?, &factor(a)))),
        }
    }
    // a.__sub__(b)
    let missing = match a {
        Obj::Tuple(_) | Obj::List(_) | Obj::Str(_) => matches!(op, Kind::Sub | Kind::Div),
        Obj::None => matches!(op, Kind::Add | Kind::Sub | Kind::Mult | Kind::Div),
        Obj::Expr(e) if e.is_cls(C::Tuple) => matches!(op, Kind::Sub | Kind::Div),
        Obj::Expr(e) if is_entity(e) && !e.is_a(Tag::Set) => {
            matches!(op, Kind::Add | Kind::Sub | Kind::Mult | Kind::Div)
        }
        _ => false,
    };
    if y.is_some() && missing {
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute", type_name(a)),
        );
    }
    unsupported()
}

/// What `[-x for x in other]` in `Point.__sub__` reads.
fn subtrahend(o: &Obj) -> Expr {
    match o {
        Obj::Set(_) | Obj::Dict(_) => not_ported("Point.__sub__ of this object"),
        Obj::Expr(e) if e.is_a(Tag::Set) && !is_entity(e) => {
            if !e.is_cls(C::EmptySet) && sets::is_iterable(e) != Some(true) {
                type_error(format!("'{}' object is not iterable", e.class_name()));
            }
            if !matches!(e.cls(), C::FiniteSet | C::EmptySet) {
                not_ported("Point.__sub__ of this set");
            }
            if e.args().iter().any(is_point) {
                // (-x is fine for a point, but it is no coordinate)
                raise(ErrorKind::GeometryError, "Don't know how to add");
            }
            tuple(e.args().to_vec())
        }
        o => geo(o),
    }
}

/// `sympify(factor)` of `Point.__mul__`.
fn factor(o: &Obj) -> Expr {
    let e = sympify_expr(o);
    if !e.is_a(Tag::Expr) && !is_entity(&e) {
        not_ported(format!("a Point times a {}", e.class_name()));
    }
    e
}

fn unary(op: Kind, a: &Obj) -> Option<Obj> {
    let e = entity_of(a)?;
    match op {
        Kind::USub if is_point(e) => Some(expr(point::neg(e))),
        Kind::USub | Kind::UAdd => type_error(format!(
            "bad operand type for unary {op:?}: '{}'",
            e.class_name()
        )),
        _ => None,
    }
}

fn eq(a: &Obj, b: &Obj) -> Option<bool> {
    let mine = |o: &Obj| o.as_expr().is_some_and(is_mine);
    if !mine(a) && !mine(b) {
        return None;
    }
    let (Obj::Expr(x), Obj::Expr(y)) = (a, b) else {
        // (whatever sympify makes of the other is no entity)
        return Some(false);
    };
    if x.cls() != y.cls() || x.args().len() != y.args().len() {
        return Some(false);
    }
    if is_point(x) {
        // self.args == other.args
        return Some(
            x.args()
                .iter()
                .zip(y.args())
                .all(|(a, b)| numbers::py_eq(a, b)),
        );
    }
    Some(x == y)
}

fn subscript(obj: &Obj, index: &Obj) -> Option<Obj> {
    let e = entity_of(obj)?;
    if is_point(e)
        && let Obj::Slice(by) = index
    {
        let end = |o: &Obj| given(Some(o.clone())).map(|i| small(&i, "a slice"));
        let items = crate::containers::tuple_slice(
            &tuple(e.args().to_vec()),
            end(&by.0),
            end(&by.1),
            end(&by.2),
        );
        return Some(tuple_of(items.args().to_vec()));
    }
    if is_point(e) {
        let args = Obj::tuple(exprs(e.args().to_vec()));
        return Some(eval::subscript(&args, index));
    }
    is_mine(e).then(|| type_error(format!("'{}' object is not subscriptable", e.class_name())))
}

fn contains(obj: &Obj, item: &Obj) -> Option<bool> {
    let e = entity_of(obj)?;
    if e.is_cls(C::Point) {
        let is = |x: &Expr| py_eq(&expr(x.clone()), item);
        return Some(e.args().iter().any(is));
    }
    if is_point(e) {
        return Some(py_eq(item, obj));
    }
    is_mine(e).then(|| entity::contains(e, &geo(item)))
}

fn iterate(obj: &Obj) -> Option<Vec<Obj>> {
    let e = entity_of(obj)?;
    if is_point(e) {
        return Some(exprs(e.args().to_vec()));
    }
    is_mine(e).then(|| type_error(format!("'{}' object is not iterable", e.class_name())))
}
