//! `sympy.physics.units.util`: `convert_to`, `quantity_simplify` and
//! `check_dimensions`.

use std::rc::Rc;

use crate::compare::ordered;
use crate::containers;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::ops;
use crate::parsing::dispatch;
use crate::parsing::eval::{self, Args, sympify, sympify_expr};
use crate::parsing::instance::{Inst, int};
use crate::parsing::pyobj::Obj;
use crate::py::PyDict;

use super::dimensions::{self, Deps, dependencies, dimension_of, is_dimension};
use super::prefixes::{self, is_prefix};
use super::quantities::{self, has_quantity, is_quantity};
use super::unitsystem::{self, dimension_system, dimensional_expr, get_unit_system};

/// `_get_conversion_matrix_for_expr(expr, target_units, unit_system)`: the
/// exponents, or `None`.
fn conversion_matrix(expr: &Expr, target_units: &[Expr], system: &Rc<Inst>) -> Option<Vec<Expr>> {
    let dims = dimension_system(system);
    let deps_of = |e: &Expr| dependencies(&dims, e, true);
    let expr_dim = dimension_of(&dimensional_expr(system, expr));
    let dim_dependencies = deps_of(&expr_dim);
    let target_dims: Vec<Deps> = target_units
        .iter()
        .map(|x| deps_of(&dimension_of(&dimensional_expr(system, x))))
        .collect();
    let mut canon_dim_units: PyDict<Expr, ()> = PyDict::new();
    for i in target_dims.iter().flat_map(|d| d.keys()) {
        canon_dim_units.insert(i.clone(), ());
    }
    if !dim_dependencies
        .keys()
        .all(|k| canon_dim_units.contains_key(k))
    {
        return None;
    }
    let get = |d: &Deps, k: &Expr| d.get(k).cloned().unwrap_or_else(|| int(0));
    let camat = canon_dim_units
        .keys()
        .map(|j| Obj::list(target_dims.iter().map(|i| get(i, j)).collect()))
        .collect();
    let exprmat = canon_dim_units
        .keys()
        .map(|k| get(&dim_dependencies, k))
        .collect();
    let (camat, exprmat) = (dimensions::matrix(camat), dimensions::matrix(exprmat));
    match crate::error::catch(|| camat.call_method("solve", vec![exprmat])) {
        Ok(m) => Some(dispatch::iterate(&m).iter().map(sympify_expr).collect()),
        Err(e) if e.kind.python_name() == "NonInvertibleMatrixError" => None,
        Err(e) => crate::error::reraise(e),
    }
}

/// `get_total_scale_factor(expr)` in `convert_to`.
fn total_scale_factor(expr: &Expr, system: &Rc<Inst>) -> Expr {
    if expr.is_Mul() {
        let mut all = expr.args().iter().map(|i| total_scale_factor(i, system));
        let first = all.next().expect("a Mul has args");
        all.fold(first, |x, y| ops::mul(&x, &y))
    } else if expr.is_Pow() {
        ops::pow(&total_scale_factor(expr.arg(0), system), expr.arg(1))
    } else if is_quantity(expr) {
        unitsystem::quantity_scale_factor(system, expr)
    } else {
        expr.clone()
    }
}

/// `convert_to(expr, target_units, unit_system="SI")`.
pub(super) fn convert_to(expr: &Obj, target_units: &Obj, unit_system: &Obj) -> Obj {
    let system = get_unit_system(unit_system);
    let targets: Vec<Expr> = match target_units {
        Obj::List(_) | Obj::Tuple(_) => dispatch::iterate(target_units)
            .iter()
            .map(sympify_expr)
            .collect(),
        Obj::Expr(e) if e.is_cls(C::Tuple) => e.args().to_vec(),
        Obj::Expr(e) if e.is_a(Tag::Expr) => vec![e.clone()],
        Obj::Int(_) | Obj::Float(_) => vec![sympify_expr(target_units)],
        // (it is iterable)
        o if crate::parsing::matobj::is_matrix(o) => {
            dispatch::iterate(o).iter().map(sympify_expr).collect()
        }
        o => not_ported(format!("convert_to a {}", eval::type_name(o))),
    };
    match sympify(expr) {
        Obj::Expr(e) => Obj::Expr(convert(&e, &targets, &system)),
        o => not_ported(format!("convert_to of a {}", eval::type_name(&o))),
    }
}

fn convert(expr: &Expr, targets: &[Expr], system: &Rc<Inst>) -> Expr {
    let handle_adds = |e: &Expr| {
        crate::add::add(
            e.args()
                .iter()
                .map(|i| convert(i, targets, system))
                .collect(),
        )
    };
    if expr.is_Add() {
        return handle_adds(expr);
    }
    if expr.is_Pow() && expr.arg(0).is_Add() {
        return ops::pow(&handle_adds(expr.arg(0)), expr.arg(1));
    }
    let mut expr = expr.clone();
    if expr.is_a(Tag::Function) {
        expr = together(&expr);
    }
    if !is_quantity(&expr) && has_quantity(&expr) {
        expr =
            crate::matching::replace_where(&expr, &is_quantity, &|x| convert(x, targets, system));
    }
    let Some(depmat) = conversion_matrix(&expr, targets, system) else {
        return expr;
    };
    let expr_scale_factor = total_scale_factor(&expr, system);
    let factors = targets.iter().zip(&depmat).map(|(u, p)| {
        let ratio = ops::div(&s::one(), &total_scale_factor(u, system));
        ops::pow(&ops::mul(&ratio, u), p)
    });
    ops::mul(&expr_scale_factor, &crate::mul::mul(factors.collect()))
}

/// `expr.together()`.
fn together(expr: &Expr) -> Expr {
    match Obj::Expr(expr.clone()).call_method("together", vec![]) {
        Obj::Expr(e) => e,
        _ => unreachable!("an expression"),
    }
}

/// `quantity_simplify(expr, across_dimensions=False, unit_system=None)`.
pub(crate) fn quantity_simplify(expr: &Expr, across_dimensions: bool, unit_system: &Obj) -> Expr {
    if expr.is_Atom() || !super::any_node(expr, &|e| is_prefix(e) || is_quantity(e)) {
        return expr.clone();
    }
    // replace all prefixes with numerical values
    let mut rule: PyDict<Expr, Expr> = PyDict::new();
    for p in expr.atoms_where(is_prefix) {
        let scale = prefixes::scale_factor(&p);
        rule.insert(p, scale);
    }
    let mut expr = expr.xreplace(&rule);
    // replace all quantities of given dimension with a canonical
    // quantity, chosen from those in the expression
    let mut d: PyDict<Expr, Vec<Expr>> = PyDict::new();
    for q in expr.atoms_where(is_quantity) {
        d.setdefault_with(quantities::dimension(&q), Vec::new)
            .push(q);
    }
    for v in d.values().filter(|v| v.len() > 1) {
        let v = ordered(v.clone());
        let reference = ops::div(&v[0], &quantities::scale_factor(&v[0]));
        let mut rule: PyDict<Expr, Expr> = PyDict::new();
        for vi in &v[1..] {
            let new = ops::mul(&reference, &quantities::scale_factor(vi));
            rule.insert(vi.clone(), new);
        }
        expr = expr.xreplace(&rule);
    }
    if !across_dimensions {
        return expr;
    }
    // combine quantities of different dimensions into a single
    // quantity that is equivalent to the original expression
    if matches!(unit_system, Obj::None) {
        raise(
            ErrorKind::ValueError,
            "unit_system must be specified if across_dimensions is True",
        );
    }
    let system = get_unit_system(unit_system);
    let dims = dimension_system(&system);
    let dim_deps = dependencies(&dims, &dimensional_expr(&system, &expr), true);
    let mut found = containers::dict_items(dims.arg(2)).into_iter().filter(|x| {
        let own = containers::dict_items(&x.1);
        own.len() == dim_deps.len()
            && own.iter().all(|(k, v)| {
                dim_deps
                    .get(k)
                    .is_some_and(|w| eval::py_eq(&Obj::Expr(v.clone()), w))
            })
    });
    let Some((target_dimension, _)) = found.next() else {
        // if we can't find a target dimension, we can't do anything. unsure
        // how to handle this case.
        return expr;
    };
    if found.next().is_some() {
        // (SymPy takes the first in the order the Dict was made in)
        not_ported("quantity_simplify: two dimensions with the same dependencies");
    }
    let derived = system.attr("_derived_units");
    let key = Obj::Expr(target_dimension);
    match crate::parsing::protocol::dict_get(derived.as_dict(), &key) {
        Some(unit) if unit.truthy() => {
            let new = convert_to(&Obj::Expr(expr), &unit, &Obj::Inst(system));
            sympify_expr(&new)
        }
        _ => expr,
    }
}

/// `check_dimensions(expr, unit_system="SI")`.
fn check_dimensions(expr: &Expr, unit_system: &Obj) -> Expr {
    let system = get_unit_system(unit_system);
    let dims = dimension_system(&system);
    let has_dimension = |e: &Expr| super::any_node(e, &is_dimension);
    for a in expr.atoms_where(Expr::is_Add) {
        // `deset` has the sorted items of these
        let mut deset: Vec<Deps> = vec![];
        for ai in a.args() {
            let mut dimdict = Deps::new();
            let mut skip = false;
            let factors = if ai.is_number() {
                vec![]
            } else {
                ai.mul_args()
            };
            for i in factors {
                let i = if has_quantity(&i) {
                    dimension_of(&dimensional_expr(&system, &i))
                } else {
                    i
                };
                if has_dimension(&i) {
                    dimdict = add_dict(&dimdict, &dependencies(&dims, &i, false));
                } else if !i.free_symbols().is_empty() {
                    skip = true;
                    break;
                }
            }
            if !skip && !deset.iter().any(|d| dimensions::deps_eq(d, &dimdict)) {
                deset.push(dimdict);
                if deset.len() > 1 {
                    raise(
                        ErrorKind::ValueError,
                        "addends have incompatible dimensions",
                    );
                }
            }
        }
    }
    // clear multiplicative constants on Dimensions which may be
    // left after substitution
    let mut reps: PyDict<Expr, Expr> = PyDict::new();
    for m in expr.atoms_where(Expr::is_Mul) {
        if m.args().iter().any(is_dimension) {
            let rest = m.args().iter().filter(|i| !i.is_number()).cloned();
            let new = m.func(rest.collect());
            reps.insert(m, new);
        }
    }
    expr.xreplace(&reps)
}

/// `addDict(dict1, dict2)` in `check_dimensions`: merges the dicts by adding
/// the values of common keys and leaves out keys with value 0.
fn add_dict(dict1: &Deps, dict2: &Deps) -> Deps {
    let mut all = Deps::new();
    for (k, v) in dict1.iter() {
        all.insert(k.clone(), v.clone());
    }
    for (k, v) in dict2.iter() {
        let v = match dict1.get(k) {
            Some(own) => dispatch::binary("+", v, own),
            None => v.clone(),
        };
        all.insert(k.clone(), v);
    }
    let mut out = Deps::new();
    for (k, v) in all.iter() {
        if !eval::py_eq(v, &int(0)) {
            out.insert(k.clone(), v.clone());
        }
    }
    out
}

fn given(o: Option<Obj>, what: &str) -> Expr {
    match o.expect("required") {
        Obj::Expr(e) => e,
        o => not_ported(format!("{what} of a {}", eval::type_name(&o))),
    }
}

/// The functions of the module, by name.
pub(super) fn function(name: &str, mut args: Args) -> Result<Obj, Args> {
    let system = |o: Option<Obj>| o.unwrap_or_else(|| Obj::str("SI"));
    Ok(match name {
        "convert_to" => {
            let names = ["expr", "target_units", "unit_system"];
            let [expr, target, unit_system] = args.bind(names, 2);
            convert_to(
                &expr.expect("required"),
                &target.expect("required"),
                &system(unit_system),
            )
        }
        "quantity_simplify" => {
            let names = ["expr", "across_dimensions", "unit_system"];
            let [expr, across, unit_system] = args.bind(names, 1);
            Obj::Expr(quantity_simplify(
                &given(expr, name),
                across.is_some_and(|a| a.truthy()),
                &unit_system.unwrap_or(Obj::None),
            ))
        }
        "check_dimensions" => {
            let [expr, unit_system] = args.bind(["expr", "unit_system"], 1);
            Obj::Expr(check_dimensions(&given(expr, name), &system(unit_system)))
        }
        _ => return Err(args),
    })
}
