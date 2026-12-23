//! The routes of the regions, field functions, operators and integrals.

use rsympy_num::Int;

use crate::containers::tuple;
use crate::error::not_ported;
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::parsing::eval::{Args, sympify_expr, type_error, type_name};
use crate::parsing::pyobj::Obj;
use crate::parsing::routes::{basic, dict, expr, exprs, given, pair, sympified};

use super::parametricregion::Param;
use super::{implicitregion, parametricregion};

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
        _ => return Err(args),
    })
}

pub(super) fn method(obj: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    let Obj::Expr(e) = obj else {
        return Err(args);
    };
    Ok(match (e.cls(), name) {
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
        (C::ImplicitRegion, "variables") => expr(implicitregion::variables(e).clone()),
        (C::ImplicitRegion, "equation") => expr(implicitregion::equation(e).clone()),
        (C::ImplicitRegion, "degree") => expr(Expr::integer(implicitregion::degree(e))),
        _ => return None,
    })
}
