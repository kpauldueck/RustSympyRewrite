//! Names of `sympy.integrals.intpoly`.

use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::integrals::intpoly;
use crate::parsing::eval::Args;
use crate::parsing::pyobj::Obj;

use super::Method;

pub(super) const METHODS: &[Method] = &[];

const MODULE: &str = "sympy.integrals.intpoly.";

/// The functions, their parameters and how many are required.
static FUNCTIONS: &[(&str, &[&str], usize)] = &[
    ("strip", &["monom"], 1),
    (
        "main_integrate3d",
        &["expr", "facets", "vertices", "hp_params", "max_degree"],
        4,
    ),
    (
        "main_integrate",
        &["expr", "facets", "hp_params", "max_degree"],
        3,
    ),
    (
        "polygon_integrate",
        &[
            "facet", "hp_param", "index", "facets", "vertices", "expr", "degree",
        ],
        7,
    ),
    (
        "left_integral2D",
        &["m", "index", "facets", "x0", "expr", "gens"],
        6,
    ),
    (
        "left_integral3D",
        &["facets", "index", "expr", "vertices", "hp_param", "degree"],
        6,
    ),
    ("distance_to_side", &["point", "line_seg", "A"], 3),
    (
        "lineseg_integrate",
        &["polygon", "index", "line_seg", "expr", "degree"],
        5,
    ),
    (
        "integration_reduction",
        &["facets", "index", "a", "b", "expr", "dims", "degree"],
        7,
    ),
    (
        "integration_reduction_dynamic",
        &[
            "facets",
            "index",
            "a",
            "b",
            "expr",
            "degree",
            "dims",
            "x_index",
            "y_index",
            "max_index",
            "x0",
            "monomial_values",
            "monom_index",
            "vertices",
            "hp_param",
        ],
        13,
    ),
    ("gradient_terms", &["binomial_power", "no_of_gens"], 0),
    ("hyperplane_parameters", &["poly", "vertices"], 1),
    ("cross_product", &["v1", "v2", "v3"], 3),
    ("best_origin", &["a", "b", "lineseg", "expr"], 4),
    ("decompose", &["expr", "separate"], 1),
    ("norm", &["point"], 1),
    (
        "intersection",
        &["geom_1", "geom_2", "intersection_type"],
        3,
    ),
    ("is_vertex", &["ent"], 1),
];

pub(super) fn call_function(target: &str, mut args: Args) -> Result<Obj, Args> {
    let Some(name) = target.strip_prefix(MODULE) else {
        return Err(args);
    };
    let truthy = |o: Option<Obj>, default: bool| o.map_or(default, |o| o.truthy());
    match name {
        "polytope_integrate" => {
            let clockwise = truthy(args.take("clockwise"), false);
            let max_degree = args.take("max_degree").unwrap_or(Obj::None);
            let [poly, expr] = args.bind(["poly", "expr"], 1);
            let expr = expr.unwrap_or(Obj::None);
            let poly = poly.expect("required");
            return Ok(intpoly::polytope_integrate(
                &poly,
                &expr,
                clockwise,
                &max_degree,
            ));
        }
        "point_sort" => {
            let [poly, normal, clockwise] = args.bind(["poly", "normal", "clockwise"], 1);
            let normal = normal.unwrap_or(Obj::None);
            let poly = poly.expect("required");
            return Ok(Obj::list(intpoly::point_sort(
                &poly,
                &normal,
                truthy(clockwise, true),
            )));
        }
        _ => {}
    }
    let Some((_, names, required)) = FUNCTIONS.iter().find(|(n, ..)| *n == name) else {
        return Err(args);
    };
    let mut given: Vec<Option<Obj>> = args.pos.iter().cloned().map(Some).collect();
    given.resize(names.len().max(given.len()), None);
    for (slot, n) in given.iter_mut().zip(*names) {
        if slot.is_none() {
            *slot = args.take(n);
        }
    }
    args.no_more_keywords();
    if given.len() > names.len() || given[..*required].iter().any(Option::is_none) {
        raise(
            ErrorKind::TypeError,
            format!("{name}() got other arguments than it takes"),
        );
    }
    let given: Vec<Obj> = (given.into_iter())
        .map(|o| o.unwrap_or(Obj::None))
        .collect();
    intpoly::call(name, &given).ok_or(args)
}

pub(super) fn call_method(_e: &Expr, name: &str, _args: Args) -> Obj {
    crate::error::not_ported(format!("the method {name}"))
}

pub(super) fn attribute(_e: &Expr, _name: &str) -> Option<Obj> {
    None
}
