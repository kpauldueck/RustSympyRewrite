//! The routes of the regions, field functions, operators and integrals.

use rsympy_num::Int;

use crate::containers::tuple;
use crate::error::not_ported;
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::parsing::eval::{Args, sympify_expr, type_error, type_name};
use crate::parsing::pyobj::Obj;
use crate::parsing::routes::{basic, dict, expr, exprs, flag, given, pair, sympified};

use super::parametricregion::Param;
use super::{express, functions, implicitregion, integrals, operators, parametricregion};

fn py_tuple(v: Vec<Expr>) -> Obj {
    Obj::tuple(exprs(v))
}

/// A Python sequence's items, or a Tuple's args.
fn items(o: &Obj) -> Option<Vec<Obj>> {
    Some(match o {
        Obj::Tuple(t) => t.to_vec(),
        Obj::List(l) => l.borrow().clone(),
        Obj::Expr(e) if e.is_cls(C::Tuple) => exprs(e.args().to_vec()),
        _ => return None,
    })
}

fn param(o: &Obj) -> Param {
    match o {
        Obj::Str(s) => Param::Name(s.to_string()),
        Obj::Expr(e) => Param::Symbol(e.clone()),
        o => not_ported(format!("a {} as a parameter", type_name(o))),
    }
}

/// `parameters`, one or a tuple of them.
fn params(o: &Obj) -> Vec<Param> {
    match o {
        Obj::Tuple(t) => t.iter().map(param).collect(),
        o => vec![param(o)],
    }
}

/// A point: a tuple or a `Point`.
fn point(o: &Obj) -> Vec<Expr> {
    match o {
        Obj::Expr(e) if e.is_instance("sympy.geometry.point.Point") => e.args().to_vec(),
        o => match items(o) {
            Some(v) => v.iter().map(sympify_expr).collect(),
            None => not_ported(format!("a {} as a point", type_name(o))),
        },
    }
}

pub(super) fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    let Some(name) = target.strip_prefix("sympy.vector.") else {
        return Err(args);
    };
    Ok(match name {
        "parametricregion.ParametricRegion" => {
            let definition = args.take("definition");
            args.no_more_keywords();
            let mut pos = std::mem::take(&mut args.pos).into_iter();
            let Some(definition) = definition.or_else(|| pos.next()) else {
                type_error("ParametricRegion.__new__() missing 'definition'")
            };
            let bounds: Vec<Expr> = pos.map(|o| sympify_expr(&o)).collect();
            expr(parametricregion::new(&sympify_expr(&definition), &bounds))
        }
        "parametricregion.parametric_region_list" => {
            let key = args.kw.first().map_or("parameter", |(k, _)| match k {
                k if k == "parameters" => "parameters",
                _ => "parameter",
            });
            let [reg, parameter] = args.bind(["reg", key], 1);
            let reg = match reg.expect("required") {
                Obj::Expr(e) => e,
                // (of no registered class)
                _ => Expr::integer(0),
            };
            let p = parameter.map(|p| {
                if reg.is_cls(C::ImplicitRegion) {
                    params(&p)
                } else {
                    vec![param(&p)]
                }
            });
            let regions = parametricregion::parametric_region_list(&reg, p.as_deref());
            Obj::list(exprs(regions))
        }
        "implicitregion.ImplicitRegion" => {
            let [variables, equation] = args.bind(["variables", "equation"], 2);
            let variables = variables.expect("required");
            let Some(v) = items(&variables) else {
                type_error("Value after * must be an iterable")
            };
            let v = tuple(v.iter().map(sympify_expr).collect());
            let equation = basic(equation, "the equation of an ImplicitRegion");
            expr(implicitregion::new(&v, &equation))
        }
        "implicitregion.conic_coeff" => {
            let [variables, equation] = args.bind(["variables", "equation"], 2);
            let Some(v) = items(&variables.expect("required")) else {
                not_ported("conic_coeff with these variables")
            };
            let v: Vec<Expr> = v.iter().map(sympify_expr).collect();
            py_tuple(implicitregion::conic_coeff(&v, &sympified(equation)).to_vec())
        }
        "operators.gradient" | "operators.divergence" | "operators.curl" => {
            let (f, what): (fn(&Expr, bool) -> Expr, _) = match name {
                "operators.gradient" => (operators::gradient, "scalar_field"),
                "operators.divergence" => (operators::divergence, "vect"),
                _ => (operators::curl, "vect"),
            };
            let [x, doit] = args.bind([what, "doit"], 1);
            expr(f(&field(x), flag(doit, true)))
        }
        "operators.Gradient"
        | "operators.Divergence"
        | "operators.Curl"
        | "operators.Laplacian" => {
            let [x] = args.bind(["expr"], 1);
            let cls = match name {
                "operators.Gradient" => C::Gradient,
                "operators.Divergence" => C::Divergence,
                "operators.Curl" => C::Curl,
                _ => C::Laplacian,
            };
            expr(operators::new(cls, &sympified(x)))
        }
        "functions.laplacian" => {
            let [x] = args.bind(["expr"], 1);
            expr(functions::laplacian(&basic(x, "laplacian")))
        }
        "functions.is_conservative" | "functions.is_solenoidal" => {
            let [x] = args.bind(["field"], 1);
            let x = field(x);
            Obj::Bool(if name == "functions.is_solenoidal" {
                functions::is_solenoidal(&x)
            } else {
                functions::is_conservative(&x)
            })
        }
        "functions.scalar_potential" => {
            let [x, sys] = args.bind(["field", "coord_sys"], 2);
            expr(functions::scalar_potential(&field(x), &field(sys)))
        }
        "functions.scalar_potential_difference" => {
            let names = ["field", "coord_sys", "point1", "point2"];
            let [x, sys, p1, p2] = args.bind(names, 4);
            let (p1, p2) = (basic(p1, "a point"), basic(p2, "a point"));
            let x = basic(x, "scalar_potential_difference");
            expr(functions::scalar_potential_difference(
                &x,
                &field(sys),
                &p1,
                &p2,
            ))
        }
        "functions.directional_derivative" => {
            let [x, v] = args.bind(["field", "direction_vector"], 2);
            let v = basic(v, "a direction");
            expr(functions::directional_derivative(&field(x), &v))
        }
        "functions.orthogonalize" => {
            let orthonormal = flag(args.take("orthonormal"), false);
            args.no_more_keywords();
            // (what is no Vector raises TypeError)
            let v: Vec<Expr> = args.pos.iter().map(|o| field(Some(o.clone()))).collect();
            Obj::list(exprs(functions::orthogonalize(&v, orthonormal)))
        }
        "functions._path" => {
            let [a, b] = args.bind(["from_object", "to_object"], 2);
            let (index, path) = express::path(&basic(a, "_path"), &basic(b, "_path"));
            Obj::tuple(vec![
                Obj::Int(Int::from(index as i64)),
                Obj::list(exprs(path)),
            ])
        }
        "integrals.ParametricIntegral" => {
            let [x, region] = args.bind(["field", "parametricregion"], 2);
            let region = basic(region, "ParametricIntegral");
            if !region.is_cls(C::ParametricRegion) {
                not_ported("ParametricIntegral over other than a ParametricRegion");
            }
            expr(integral_object(
                x.as_ref(),
                integrals::parametric_integral(&field(x.clone()), &region),
            ))
        }
        "integrals.vector_integrate" => {
            let x = args.take("field");
            args.no_more_keywords();
            let mut pos = std::mem::take(&mut args.pos).into_iter();
            let Some(x) = x.or_else(|| pos.next()) else {
                type_error("vector_integrate() missing 'field'")
            };
            let region: Vec<Expr> = pos.map(|o| sympify_expr(&o)).collect();
            let r = integrals::vector_integrate(&field(Some(x.clone())), &region);
            expr(integral_object(Some(&x), r))
        }
        _ => return Err(args),
    })
}

/// A ParametricIntegral keeps its field as it was given: a Python number
/// would stay one.
fn integral_object(x: Option<&Obj>, r: Expr) -> Expr {
    if r.has_cls(C::ParametricIntegral) && !matches!(x, Some(Obj::Expr(_))) {
        not_ported("a ParametricIntegral of a Python number");
    }
    r
}

/// A field: a SymPy object, or a Python number.
fn field(o: Option<Obj>) -> Expr {
    match o.expect("required") {
        Obj::Expr(e) => e,
        o @ (Obj::Int(_) | Obj::Float(_)) => sympify_expr(&o),
        o => not_ported(format!("a {} as a field", type_name(&o))),
    }
}

pub(super) fn method(obj: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    let Obj::Expr(e) = obj else {
        return Err(args);
    };
    Ok(match (e.cls(), name) {
        (C::Gradient | C::Divergence | C::Curl | C::Laplacian, "doit") if args.pos.is_empty() => {
            // (the hints are not used)
            expr(operators::operator_doit(e))
        }
        (C::ImplicitRegion, "regular_point") => {
            let [] = args.bind([], 0);
            let p = implicitregion::regular_point(e);
            let ints = if p.len() == 3 { 2 } else { 0 };
            let item = |(i, x): (usize, Expr)| match x.as_int() {
                Some(n) if i < ints => Obj::Int(n.clone()),
                _ => expr(x),
            };
            Obj::tuple(p.into_iter().enumerate().map(item).collect())
        }
        (C::ImplicitRegion, "singular_points") => {
            let [] = args.bind([], 0);
            expr(implicitregion::singular_points(e))
        }
        (C::ImplicitRegion, "multiplicity") => {
            let [p] = args.bind(["point"], 1);
            let m = implicitregion::multiplicity(e, &point(&p.expect("required")));
            expr(Expr::integer(m))
        }
        (C::ImplicitRegion, "rational_parametrization") => {
            let [p, reg_point] = args.bind(["parameters", "reg_point"], 0);
            let p = p.map_or_else(|| vec![Param::name("t"), Param::name("s")], |p| params(&p));
            let reg_point = given(reg_point).map(|p| point(&p));
            py_tuple(implicitregion::rational_parametrization(
                e,
                &p,
                reg_point.as_deref(),
            ))
        }
        _ => return Err(args),
    })
}

pub(super) fn attribute(obj: &Obj, name: &str) -> Option<Obj> {
    let Obj::Expr(e) = obj else {
        return None;
    };
    Some(match (e.cls(), name) {
        (C::ParametricRegion, "definition") => expr(parametricregion::definition(e).clone()),
        (C::ParametricRegion, "parameters" | "_parameters") => {
            py_tuple(parametricregion::parameters(e))
        }
        (C::ParametricRegion, "limits" | "_limits") => {
            let limits = parametricregion::limits(e);
            dict(
                limits
                    .iter()
                    .map(|(k, (a, b))| (k, pair(a.clone(), b.clone()))),
                |k| expr(k.clone()),
            )
        }
        (C::ParametricRegion, "dimensions") => {
            Obj::Int(Int::from(parametricregion::dimensions(e) as i64))
        }
        (C::Gradient | C::Divergence | C::Curl | C::Laplacian, "_expr") => expr(e.arg(0).clone()),
        (C::ParametricIntegral, "field") => expr(e.arg(0).clone()),
        (C::ParametricIntegral, "parametricregion") => expr(e.arg(1).clone()),
        (C::ImplicitRegion, "variables") => expr(implicitregion::variables(e).clone()),
        (C::ImplicitRegion, "equation") => expr(implicitregion::equation(e).clone()),
        (C::ImplicitRegion, "degree") => expr(Expr::integer(implicitregion::degree(e))),
        _ => return None,
    })
}
