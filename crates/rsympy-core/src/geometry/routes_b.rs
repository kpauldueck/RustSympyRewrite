//! Routes of `sympy.geometry`, part b (see [`super::routes`]): ellipse,
//! polygon, parabola and curve.

use std::rc::Rc;

use rsympy_num::Int;

use super::{curve, ellipse, entity, helpers, parabola, polygon};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::parsing::areas::Area;
use crate::parsing::ast::Kind;
use crate::parsing::eval::{Args, binop, sympify_expr, type_error};
use crate::parsing::pyobj::Obj;
use crate::parsing::routes::{dict, expr, exprs, fuzzy, given, small, string};
use crate::py::PyDict;

pub(crate) static AREA: Area = Area {
    call,
    method,
    attribute,
    eq,
    contains: |obj, item| {
        if let (Obj::Expr(e), Obj::Expr(o)) = (obj, item)
            && e.is_cls(C::GeometryEntity)
        {
            return Some(entity::default_contains(e, o));
        }
        let e = ours(obj)?;
        Some(match item {
            Obj::Expr(o) => entity::contains(e, o),
            // Polygon and Ellipse: False; GeometryEntity.__contains__
            _ if is_polygon(e) || ellipse::is_ellipse(e) => false,
            _ => entity::not_implemented("__contains__"),
        })
    },
    call_object: |obj, mut args| match ours(obj) {
        Some(e) if e.is_cls(C::Curve) => {
            let [f] = args.bind(["f"], 1);
            Ok(expr(e.subs(curve::parameter(e), &argument(f))))
        }
        _ => Err(args),
    },
    ..Area::NONE
};

/// `obj` if it is of a class of these modules.
fn ours(obj: &Obj) -> Option<&Expr> {
    let e = obj.as_expr()?;
    let ours = is_polygon(e) || ellipse::is_ellipse(e) || matches!(e.cls(), C::Parabola | C::Curve);
    ours.then_some(e)
}

fn is_polygon(e: &Expr) -> bool {
    e.is_a(Tag::Polygon)
}

/// An argument that is a SymPy object, a number, or a sequence of
/// coordinates.
fn convert(o: &Obj) -> Expr {
    match o {
        Obj::List(l) => crate::containers::tuple(l.borrow().iter().map(sympify_expr).collect()),
        Obj::Str(_) => not_ported("a str as an argument in geometry"),
        o => sympify_expr(o),
    }
}

fn argument(o: Option<Obj>) -> Expr {
    convert(&o.expect("required"))
}

fn optional(o: Option<Obj>) -> Option<Expr> {
    given(o).map(|o| convert(&o))
}

/// `pt`, of which SymPy asks `if pt:`.
fn center(o: Option<Obj>) -> Option<Expr> {
    given(o).filter(Obj::truthy).map(|o| convert(&o))
}

/// A Symbol, or the name of one (by default `name`).
fn symbol(o: Option<Obj>, name: &str) -> Expr {
    match o {
        None => helpers::name(name),
        Some(Obj::Str(s)) => helpers::name(&s),
        Some(Obj::Expr(e)) => e,
        // _symbol of anything else
        Some(_) => raise(
            ErrorKind::ValueError,
            "symbol must be string for symbol name or Symbol",
        ),
    }
}

/// The `evaluate` keyword of Points, taken out.
fn evaluate(args: &mut Args) -> Option<bool> {
    args.take("evaluate").map(|v| v.truthy())
}

fn all(args: &Args) -> Vec<Expr> {
    args.pos.iter().map(convert).collect()
}

fn tuple<const N: usize>(v: [Expr; N]) -> Obj {
    Obj::tuple(exprs(v.to_vec()))
}

fn list(v: Vec<Expr>) -> Obj {
    Obj::list(exprs(v))
}

fn mapping(d: PyDict<Expr, Expr>) -> Obj {
    dict(d.into_iter().map(|(k, v)| (k, expr(v))), expr)
}

fn int(i: i64) -> Obj {
    Obj::Int(Int::from(i))
}

fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    if target == "builtins.abs"
        && let [Obj::Expr(p)] = args.pos.as_slice()
        && super::point::is_point(p)
    {
        return Ok(expr(super::point::abs(p)));
    }
    let Some(name) = target.strip_prefix("sympy.geometry.") else {
        return Err(args);
    };
    Ok(match name {
        "polygon.Polygon" => {
            let ev = evaluate(&mut args);
            let n = args.take("n");
            args.no_more_keywords();
            let mut v = all(&args);
            match n.filter(Obj::truthy) {
                None => expr(polygon::polygon_with(&v, ev)),
                Some(n) => {
                    // return a virtual polygon with n sides
                    let n = convert(&n);
                    match v.len() {
                        2 => v.push(n),
                        3 => v.insert(2, n),
                        _ => {}
                    }
                    let [c, r, n, rest @ ..] = v.as_slice() else {
                        type_error("RegularPolygon() takes 3 or 4 arguments")
                    };
                    if rest.len() > 1 {
                        type_error("RegularPolygon() takes 3 or 4 arguments");
                    }
                    expr(polygon::regular_polygon(c, r, n, rest.first(), ev))
                }
            }
        }
        "polygon._asa" => {
            let v = args.bind(["d1", "l", "d2"], 3).map(argument);
            // (`asa` simplifies, which leaves atoms alone)
            if v.iter().any(|e| !e.args().is_empty()) {
                not_ported("_asa of other than atoms");
            }
            expr(polygon::asa(&v))
        }
        "polygon.RegularPolygon" => {
            let ev = evaluate(&mut args);
            let [c, r, n, rot] = args.bind(["c", "r", "n", "rot"], 3);
            let (c, r, n) = (argument(c), argument(r), argument(n));
            expr(polygon::regular_polygon(
                &c,
                &r,
                &n,
                rot.map(|r| convert(&r)).as_ref(),
                ev,
            ))
        }
        "polygon.Triangle" => {
            let ev = evaluate(&mut args);
            if args.pos.len() == 3 {
                args.no_more_keywords();
                return Ok(expr(polygon::triangle(&all(&args), ev)));
            }
            for name in ["sss", "asa", "sas"] {
                let Some(v) = args.take(name) else { continue };
                let v = convert(&v);
                let Ok(v) = <[Expr; 3]>::try_from(v.args().to_vec()) else {
                    type_error(format!("_{name}() takes 3 arguments"))
                };
                return Ok(match name {
                    "sss" => polygon::sss(&v).map_or(Obj::None, expr),
                    "asa" => expr(polygon::asa(&v)),
                    _ => expr(polygon::sas(&v)),
                });
            }
            raise(
                ErrorKind::GeometryError,
                "Triangle instantiates with three points or a valid keyword.",
            )
        }
        // d*pi/180
        "polygon.rad" => {
            let [d] = args.bind(["d"], 1);
            let d = binop(Kind::Mult, &d.expect("required"), &expr(s::pi()));
            binop(Kind::Div, &d, &Obj::Int(180.into()))
        }
        // r/pi*180
        "polygon.deg" => {
            let [r] = args.bind(["r"], 1);
            let r = binop(Kind::Div, &r.expect("required"), &expr(s::pi()));
            binop(Kind::Mult, &r, &Obj::Int(180.into()))
        }
        "ellipse.Ellipse" => {
            let ev = evaluate(&mut args);
            let [c, h, v, e] = args.bind(["center", "hradius", "vradius", "eccentricity"], 0);
            let [c, h, v, e] = [c, h, v, e].map(optional);
            expr(ellipse::ellipse(
                c.as_ref(),
                h.as_ref(),
                v.as_ref(),
                e.as_ref(),
                ev,
            ))
        }
        "ellipse.Circle" => {
            let ev = evaluate(&mut args);
            let (x, y) = (args.take("x"), args.take("y"));
            args.no_more_keywords();
            let v = all(&args);
            match v.as_slice() {
                [eq] if eq.is_a(Tag::Expr) || eq.is_cls(C::Equality) => {
                    let (x, y) = (symbol(x, "x"), symbol(y, "y"));
                    expr(ellipse::circle_from_equation(eq, &x, &y, ev))
                }
                v => expr(ellipse::circle_args(v, ev)),
            }
        }
        "parabola.Parabola" => {
            let [f, d] = args.bind(["focus", "directrix"], 0);
            let d = given(d).unwrap_or_else(|| type_error("Expecting sequence of coordinates"));
            expr(parabola::parabola(center(f).as_ref(), &convert(&d)))
        }
        "curve.Curve" => {
            let [f, l] = args.bind(["function", "limits"], 2);
            expr(curve::curve(&argument(f), &argument(l)))
        }
        _ => return Err(args),
    })
}

fn method(obj: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    if name == "_is_clockwise"
        && (matches!(obj, Obj::Entry(e) if e.target == "sympy.geometry.polygon.Polygon")
            || ours(obj).is_some_and(|e| e.is_a(Tag::Polygon)))
    {
        // (static)
        let point = |p: Option<Obj>| sympify_expr(&p.expect("required"));
        let [a, b, c] = args.bind(["a", "b", "c"], 3).map(point);
        return Ok(Obj::Bool(polygon::is_clockwise(&a, &b, &c)));
    }
    let Some(e) = ours(obj) else {
        return Err(args);
    };
    let round = ellipse::is_ellipse(e);
    let triangle = e.is_cls(C::Triangle);
    let none = |args: &mut Args| {
        args.bind::<0>([], 0);
    };
    let fact = |mut args: Args, f: fn(&Expr) -> bool| {
        none(&mut args);
        Ok(Obj::Bool(f(e)))
    };
    let point = |args: &mut Args| {
        let [p] = args.bind(["point"], 0);
        optional(p)
    };
    Ok(match name {
        // ---------------------------------------------- ellipse and circle
        "equation" if round || e.is_cls(C::Parabola) => {
            let slope = match e.cls() {
                C::Ellipse => given(args.take("_slope")),
                _ => None,
            };
            if args.pos.len() > 2 {
                not_ported("equation with a positional _slope");
            }
            let [x, y] = args.bind(["x", "y"], 0);
            let (x, y) = (symbol(x, "x"), symbol(y, "y"));
            expr(match round {
                true => ellipse::equation(e, &x, &y, slope.map(|s| convert(&s)).as_ref()),
                false => parabola::equation(e, &x, &y),
            })
        }
        "evolute" if round => {
            let [x, y] = args.bind(["x", "y"], 0);
            expr(ellipse::evolute(e, &symbol(x, "x"), &symbol(y, "y")))
        }
        "intersection" if round => {
            let [o] = args.bind(["o"], 1);
            let o = argument(o);
            if ellipse::eq(&o, e) {
                return Ok(expr(e.clone())); // no list
            }
            list(entity::intersection(e, &o))
        }
        "is_tangent" if round => {
            let [o] = args.bind(["o"], 1);
            fuzzy(ellipse::is_tangent(e, &argument(o)))
        }
        "normal_lines" if round => {
            let [p, prec] = args.bind(["p", "prec"], 1);
            let prec = given(prec).map(|p| small(&p, "normal_lines with a prec"));
            list(ellipse::normal_lines(e, &argument(p), prec))
        }
        "tangent_lines" if round => {
            let [p] = args.bind(["p"], 1);
            list(ellipse::tangent_lines(e, &argument(p)))
        }
        "auxiliary_circle" if round => {
            none(&mut args);
            expr(ellipse::auxiliary_circle(e))
        }
        "director_circle" if round => {
            none(&mut args);
            expr(ellipse::director_circle(e))
        }
        "random_point" if round => {
            let [seed] = args.bind(["seed"], 0);
            let random = match given(seed) {
                Some(Obj::Int(i)) => rsympy_num::PyRandom::new(&i).random(),
                Some(_) => not_ported("random_point with this seed"),
                None => crate::ctx::with_py_random(|r| r.random()),
            };
            expr(ellipse::random_point(e, random))
        }
        "plot_interval" => {
            let [t] = args.bind(["parameter"], 0);
            let t = symbol(t, "t");
            if e.is_cls(C::Curve) {
                let mut v = vec![helpers::symbol(&t, Some(curve::parameter(e)))];
                v.extend_from_slice(&curve::limits(e).args()[1..]);
                return Ok(list(v));
            }
            let t = helpers::symbol(&t, None);
            if round {
                let pi = crate::numbers::s::pi();
                return Ok(list(vec![t, -&pi, pi]));
            }
            Obj::list(vec![expr(t), int(0), int(1)])
        }
        "second_moment_of_area" => {
            let p = point(&mut args);
            if round {
                let [a, b, c] = ellipse::second_moment_of_area(e, p.as_ref());
                // I_xy = 0, a Python int
                let c = if p.is_none() { int(0) } else { expr(c) };
                return Ok(Obj::tuple(vec![expr(a), expr(b), c]));
            }
            tuple(polygon::second_moment_of_area(e, p.as_ref()))
        }
        "polar_second_moment_of_area" => {
            none(&mut args);
            expr(match round {
                true => ellipse::polar_second_moment_of_area(e),
                false => polygon::polar_second_moment_of_area(e),
            })
        }
        "section_modulus" => {
            let p = point(&mut args);
            tuple(match round {
                true => ellipse::section_modulus(e, p.as_ref()),
                false => polygon::section_modulus(e, p.as_ref()),
            })
        }
        "_svg" if round || is_polygon(e) => {
            let [scale, fill] = args.bind(["scale_factor", "fill_color"], 0);
            let scale = scale.unwrap_or(Obj::Float(1.0));
            let width = crate::parsing::eval::binop(
                crate::parsing::ast::Kind::Mult,
                &Obj::Float(2.0),
                &scale,
            );
            let Obj::Float(width) = width else {
                not_ported("_svg with this scale_factor")
            };
            let width = crate::parsing::pyrepr::float_repr(width);
            let fill = fill.map_or("#66cc99".to_string(), |f| string(&f, "a fill_color"));
            Obj::str(&match round {
                true => ellipse::svg(e, &width, &fill),
                false => polygon::svg(e, &width, &fill),
            })
        }
        // --------------------------------------------------------- polygons
        "is_convex" if is_polygon(e) => return fact(args, polygon::is_convex),
        "first_moment_of_area" => {
            let p = center(args.bind(["point"], 0)[0].take());
            tuple(polygon::first_moment_of_area(e, p.as_ref()))
        }
        "cut_section" => {
            let [line] = args.bind(["line"], 1);
            let parts = polygon::cut_section(e, &argument(line));
            Obj::tuple(parts.map(|p| p.map_or(Obj::None, expr)).to_vec())
        }
        "_do_poly_distance" => {
            let [e2] = args.bind(["e2"], 1);
            expr(polygon::do_poly_distance(e, &argument(e2)))
        }
        "bisectors" if triangle => {
            none(&mut args);
            mapping(polygon::bisectors(e, None))
        }
        "bisectors" => {
            let [prec] = args.bind(["prec"], 0);
            let prec = given(prec).map(|p| small(&p, "bisectors with a prec"));
            mapping(polygon::bisectors(e, prec))
        }
        "spin" if e.is_cls(C::RegularPolygon) => {
            // (rsympy's objects do not change)
            let [angle] = args.bind(["angle"], 1);
            let _ = e.arg(3) + argument(angle);
            Obj::None
        }
        "is_equilateral" => return fact(args, polygon::is_equilateral),
        "is_isosceles" => return fact(args, polygon::is_isosceles),
        "is_scalene" => return fact(args, polygon::is_scalene),
        "is_right" => {
            none(&mut args);
            fuzzy(polygon::is_right(e))
        }
        // -------------------------------------------- what all entities have
        "arbitrary_point" => {
            let [t] = args.bind(["parameter"], 0);
            if e.is_cls(C::Curve) && matches!(t, Some(Obj::None)) {
                return Ok(expr(curve::arbitrary_point(e, None)));
            }
            expr(entity::arbitrary_point(e, &symbol(t, "t")))
        }
        "encloses_point" => {
            let [p] = args.bind(["p"], 1);
            fuzzy(entity::encloses_point(e, &argument(p)))
        }
        "distance" if is_polygon(e) => {
            let [o] = args.bind(["o"], 1);
            expr(entity::distance(e, &argument(o)))
        }
        "intersection" => {
            let [o] = args.bind(["o"], 1);
            list(entity::intersection(e, &argument(o)))
        }
        "is_similar" => {
            let [o] = args.bind(["other"], 1);
            Obj::Bool(entity::is_similar(e, &argument(o)))
        }
        "reflect" => {
            let [line] = args.bind(["line"], 1);
            expr(entity::reflect(e, &argument(line)))
        }
        "rotate" => {
            let [angle, pt] = args.bind(["angle", "pt"], 0);
            let angle = match angle {
                Some(a) => convert(&a),
                None if round || e.is_cls(C::Curve) => crate::numbers::s::zero(),
                None => type_error("rotate() missing 1 required positional argument: 'angle'"),
            };
            // (Point.rotate asks `pt is not None`, Curve.rotate `if pt`)
            let pt = if e.is_cls(C::Curve) {
                center(pt)
            } else {
                optional(pt)
            };
            expr(entity::rotate(e, &angle, pt.as_ref()))
        }
        "scale" => {
            let [x, y, pt] = args.bind(["x", "y", "pt"], 0);
            let [x, y] = [x, y].map(|v| v.map_or_else(crate::numbers::s::one, |v| convert(&v)));
            expr(entity::scale(e, &x, &y, center(pt).as_ref()))
        }
        "translate" => {
            let [x, y] = args.bind(["x", "y"], 0);
            let [x, y] = [x, y].map(|v| v.map_or_else(crate::numbers::s::zero, |v| convert(&v)));
            expr(entity::translate(e, &x, &y))
        }
        _ => return Err(args),
    })
}

fn attribute(obj: &Obj, name: &str) -> Option<Obj> {
    let e = ours(obj)?;
    let round = ellipse::is_ellipse(e);
    let regular = e.is_cls(C::RegularPolygon);
    let method = || Some(Obj::Method(Rc::new((obj.clone(), name.to_string()))));
    match name {
        "is_convex" if is_polygon(e) => return method(),
        "is_equilateral" | "is_isosceles" | "is_right" | "is_scalene" if e.is_cls(C::Triangle) => {
            return method();
        }
        "args" if regular => return Some(Obj::tuple(exprs(e.args().to_vec()))),
        "free_symbols" if e.is_cls(C::Curve) => {
            let v = e.free_symbols().into_iter().map(Obj::Expr);
            return Some(Obj::Set(Rc::new(v.collect())));
        }
        _ => {}
    }
    if name == "ambient_dimension" {
        return Some(int(entity::ambient_dimension(e) as i64));
    }
    if name == "bounds" && !e.is_cls(C::Curve) && !e.is_cls(C::Parabola) {
        return Some(tuple(entity::bounds(e)));
    }
    if round {
        return Some(match name {
            "foci" => return Some(ellipse::foci(e).map_or(Obj::None, tuple)),
            "is_tangent" | "tangent_lines" | "normal_lines" | "equation" => return method(),
            _ => expr(match name {
                "apoapsis" => ellipse::apoapsis(e),
                "area" => ellipse::area(e),
                "center" => ellipse::center(e).clone(),
                "circumference" => ellipse::circumference(e),
                "eccentricity" => ellipse::eccentricity(e),
                "focus_distance" => ellipse::focus_distance(e),
                "hradius" => ellipse::hradius(e),
                "major" => ellipse::major(e),
                "minor" => ellipse::minor(e),
                "periapsis" => ellipse::periapsis(e),
                "radius" if e.is_cls(C::Circle) => e.arg(1).clone(),
                "semilatus_rectum" => ellipse::semilatus_rectum(e),
                "vradius" => ellipse::vradius(e),
                _ => return None,
            }),
        });
    }
    if e.is_cls(C::Parabola) {
        return Some(expr(match name {
            "axis_of_symmetry" => parabola::axis_of_symmetry(e),
            "directrix" => parabola::directrix(e).clone(),
            "eccentricity" => crate::numbers::s::one(),
            "focal_length" => parabola::focal_length(e),
            "focus" => parabola::focus(e).clone(),
            "p_parameter" => parabola::p_parameter(e),
            "vertex" => parabola::vertex(e),
            _ => return None,
        }));
    }
    if e.is_cls(C::Curve) {
        return Some(expr(match name {
            "functions" => curve::functions(e).clone(),
            "limits" => curve::limits(e).clone(),
            "parameter" => curve::parameter(e).clone(),
            "length" => curve::length(e),
            _ => return None,
        }));
    }
    // polygons
    match name {
        "angles" => return Some(mapping(polygon::angles(e))),
        "sides" => return Some(list(polygon::sides(e))),
        // (Triangle.vertices is a tuple)
        "vertices" if e.is_cls(C::Triangle) => {
            return Some(Obj::tuple(exprs(polygon::vertices(e))));
        }
        "vertices" => return Some(list(polygon::vertices(e))),
        _ => {}
    }
    let v = match name {
        "area" => polygon::area(e),
        "centroid" => polygon::centroid(e),
        "perimeter" => polygon::perimeter(e),
        _ if regular => match name {
            "apothem" => polygon::apothem(e),
            "center" | "_center" => e.arg(0).clone(),
            "radius" | "_radius" => e.arg(1).clone(),
            "_n" => e.arg(2).clone(),
            "rotation" | "_rot" => e.arg(3).clone(),
            "circumcenter" => polygon::circumcenter(e),
            "circumcircle" => polygon::circumcircle(e),
            "circumradius" => polygon::circumradius(e),
            "exterior_angle" => polygon::exterior_angle(e),
            "incircle" => polygon::incircle(e),
            "inradius" => polygon::inradius(e),
            "interior_angle" => polygon::interior_angle(e),
            "length" => polygon::length(e),
            _ => return None,
        },
        _ if e.is_cls(C::Triangle) => match name {
            "altitudes" => return Some(mapping(polygon::altitudes(e))),
            "excenters" => return Some(mapping(polygon::excenters(e))),
            "exradii" => return Some(mapping(polygon::exradii(e))),
            "medians" => return Some(mapping(polygon::medians(e))),
            "circumcenter" => polygon::circumcenter(e),
            "circumcircle" => polygon::circumcircle(e),
            "circumradius" => polygon::circumradius(e),
            "eulerline" => polygon::eulerline(e),
            "incenter" => polygon::incenter(e),
            "incircle" => polygon::incircle(e),
            "inradius" => polygon::inradius(e),
            "medial" => polygon::medial(e),
            "nine_point_circle" => polygon::nine_point_circle(e),
            "orthocenter" => polygon::orthocenter(e),
            _ => return None,
        },
        _ => return None,
    };
    Some(expr(v))
}

/// `a == b` where one is of these classes.
fn eq(a: &Obj, b: &Obj) -> Option<bool> {
    ours(a).or_else(|| ours(b))?;
    match (a, b) {
        (Obj::Expr(a), Obj::Expr(b)) => Some(a == b || ellipse::eq(a, b)),
        (_, Obj::None | Obj::Str(_) | Obj::Tuple(_) | Obj::List(_) | Obj::Int(_))
        | (Obj::None | Obj::Str(_) | Obj::Tuple(_) | Obj::List(_) | Obj::Int(_), _) => Some(false),
        _ => None,
    }
}
