//! `sympy.physics.units.dimensions`: `Dimension`, `DimensionSystem` and
//! `_QuantityMapper`.

use crate::compare::{py_sort_by, sorted_default};
use crate::containers;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::{AttrValue, Expr};
use crate::generated::{ClassId as C, Tag};
use crate::numbers::{py_eq, s};
use crate::ops;
use crate::parsing::dispatch;
use crate::parsing::eval::{self, Args, sympify, sympify_expr, type_error};
use crate::parsing::instance::int;
use crate::parsing::protocol::{dict_get, dict_set};
use crate::parsing::pyobj::Obj;
use crate::py::PyDict;
use crate::symbol::symbol;

use super::quantities::{has_quantity, is_quantity, replace_prefixes};
use super::state::{self, Maps};

/// `isinstance(e, Dimension)`.
pub(super) fn is_dimension(e: &Expr) -> bool {
    e.is_cls(C::Dimension)
}

// ---------------------------------------------------------------------------
// _QuantityMapper

/// A `_QuantityMapper`: a `UnitSystem` or a `DimensionSystem`.
pub(super) trait Mapper {
    fn maps(&self) -> Maps;
    /// `self.get_quantity_dimension(unit)`.
    fn quantity_dimension(&self, unit: &Expr) -> Expr;
    /// `self.get_quantity_scale_factor(unit)`.
    fn quantity_scale_factor(&self, unit: &Expr) -> Expr;
    /// `self.get_dimensional_expr(expr)`.
    fn dimensional_expr(&self, expr: &Expr) -> Expr;
}

fn expr_in(map: &Obj, unit: &Expr) -> Option<Expr> {
    let map = map.as_dict().borrow();
    map.iter().find_map(|(k, v)| match (k, v) {
        (Obj::Expr(k), Obj::Expr(v)) if k == unit => Some(v.clone()),
        _ => None,
    })
}

/// `_QuantityMapper.set_quantity_dimension(quantity, dimension)`.
pub(super) fn set_quantity_dimension(m: &impl Mapper, quantity: &Obj, dimension: &Obj) {
    let dimension = match sympify(dimension) {
        Obj::Expr(d) if is_dimension(&d) => d,
        Obj::Expr(d) if py_eq(&d, &s::one()) => dimension_of(&s::one()),
        _ => raise(ErrorKind::ValueError, "expected dimension or 1"),
    };
    let quantity = key(quantity);
    dict_set(
        m.maps().dimensions.as_dict(),
        &quantity,
        Obj::Expr(dimension),
    );
}

fn key(quantity: &Obj) -> Obj {
    if !matches!(quantity, Obj::Expr(_)) {
        not_ported("_QuantityMapper: a quantity that is no SymPy object");
    }
    quantity.clone()
}

/// `_QuantityMapper.set_quantity_scale_factor(quantity, scale_factor)`.
pub(super) fn set_quantity_scale_factor(m: &impl Mapper, quantity: &Obj, scale_factor: &Obj) {
    // replace all prefixes by their ratio to canonical units:
    let scale_factor = replace_prefixes(&sympify_expr(scale_factor));
    // replace all quantities by their ratio to canonical units:
    let scale_factor = crate::matching::replace_where(&scale_factor, &is_quantity, &|x| {
        m.quantity_scale_factor(x)
    });
    let quantity = key(quantity);
    dict_set(
        m.maps().scale_factors.as_dict(),
        &quantity,
        Obj::Expr(scale_factor),
    );
}

/// `_QuantityMapper.get_quantity_dimension(unit)`.
pub(super) fn get_quantity_dimension(m: &impl Mapper, unit: &Expr) -> Expr {
    // First look-up the local dimension map, then the global one:
    if let Some(d) = expr_in(&m.maps().dimensions, unit) {
        return d;
    }
    if let Some(d) = state::global_dimension(unit) {
        return d;
    }
    if let Some(dep_unit) = state::global_equivalence(unit) {
        return if is_quantity(&dep_unit) {
            m.quantity_dimension(&dep_unit)
        } else {
            dimension_of(&m.dimensional_expr(&dep_unit))
        };
    }
    dimension_of(&if is_quantity(unit) {
        unit.arg(0).clone()
    } else {
        s::one()
    })
}

/// `_QuantityMapper.get_quantity_scale_factor(unit)`.
pub(super) fn get_quantity_scale_factor(m: &impl Mapper, unit: &Expr) -> Expr {
    if let Some(f) = expr_in(&m.maps().scale_factors, unit) {
        return f;
    }
    match state::global_scale(unit) {
        Some((mul_factor, other_unit)) => {
            ops::mul(&mul_factor, &m.quantity_scale_factor(&other_unit))
        }
        None => s::one(),
    }
}

/// The methods of `_QuantityMapper` on either class.
pub(super) fn mapper_method(m: &impl Mapper, name: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match name {
        "set_quantity_dimension" => {
            let [q, d] = args
                .bind(["quantity", "dimension"], 2)
                .map(|o| o.expect("required"));
            set_quantity_dimension(m, &q, &d);
            Obj::None
        }
        "set_quantity_scale_factor" => {
            let [q, f] = args
                .bind(["quantity", "scale_factor"], 2)
                .map(|o| o.expect("required"));
            set_quantity_scale_factor(m, &q, &f);
            Obj::None
        }
        "get_quantity_dimension" | "get_quantity_scale_factor" => {
            let [unit] = args.bind(["unit"], 1);
            let Some(Obj::Expr(unit)) = unit else {
                not_ported(format!("{name} of a Python object"))
            };
            Obj::Expr(if name == "get_quantity_dimension" {
                m.quantity_dimension(&unit)
            } else {
                m.quantity_scale_factor(&unit)
            })
        }
        _ => return Err(args),
    })
}

// ---------------------------------------------------------------------------
// Dimension

/// `Dimension(name)`.
pub(super) fn dimension_of(name: &Expr) -> Expr {
    new_dimension(name, None)
}

/// `Dimension.__new__(cls, name, symbol)` for SymPy objects.
pub(super) fn new_dimension(name: &Expr, symbol: Option<&Expr>) -> Expr {
    if !name.is_a(Tag::Expr) {
        type_error("Dimension name needs to be a valid math expression");
    }
    let args = vec![name.clone()];
    match symbol {
        None => crate::construct::raw(C::Dimension, args),
        // (its args do not have it, so neither has the text of it)
        Some(x) => Expr::make_with_attrs(
            C::Dimension,
            args,
            vec![("_symbol", AttrValue::Expr(x.clone()))],
        ),
    }
}

/// `Dimension.__new__(cls, name, symbol=None)`.
pub(super) fn new(mut args: Args) -> Expr {
    let [name, sym] = args.bind(["name", "symbol"], 1);
    let name = match name.expect("required") {
        Obj::Str(t) => symbol(&t),
        o => match sympify(&o) {
            Obj::Expr(e) => e,
            _ => type_error("Dimension name needs to be a valid math expression"),
        },
    };
    let sym = match sym {
        None | Some(Obj::None) => None,
        Some(Obj::Str(t)) => Some(symbol(&t)),
        Some(Obj::Expr(e)) if e.is_a(Tag::Symbol) => Some(e),
        Some(_) => raise(ErrorKind::AssertionError, "a symbol that is no Symbol"),
    };
    new_dimension(&name, sym.as_ref())
}

/// `Dimension.func(*args)`.
pub(crate) fn rebuild(args: Vec<Expr>) -> Expr {
    new(Args {
        name: "Dimension.__new__".to_string(),
        pos: args.into_iter().map(Obj::Expr).collect(),
        kw: vec![],
    })
}

/// `Dimension.symbol`.
fn symbol_of(e: &Expr) -> Obj {
    e.attr("_symbol").map_or(Obj::None, AttrValue::to_obj)
}

/// `Dimension.__str__()`.
pub(super) fn text(e: &Expr) -> String {
    match symbol_of(e) {
        Obj::Expr(x) => format!("Dimension({}, {x})", e.arg(0)),
        _ => format!("Dimension({})", e.arg(0)),
    }
}

/// `Dimension._eval_power(other)`.
pub(crate) fn eval_power(e: &Expr, other: &Expr) -> Expr {
    dimension_of(&ops::pow(e.arg(0), other))
}

fn check_no_quantity(other: &Expr) {
    if has_quantity(other) {
        type_error("cannot sum dimension and quantity");
    }
}

/// `Dimension.__add__(other)`.
pub(super) fn add(e: &Expr, other: &Obj) -> Expr {
    let Obj::Expr(other) = sympify(other) else {
        return e.clone();
    };
    check_no_quantity(&other);
    if is_dimension(&other) && *e == other {
        return e.clone();
    }
    if !other.is_a(Tag::Expr) {
        not_ported("Dimension.__add__ of no Expr");
    }
    crate::add::add(vec![e.clone(), other])
}

/// `Dimension.__mul__(other)`.
pub(super) fn mul(e: &Expr, other: &Obj) -> Expr {
    let Obj::Expr(other) = other else {
        return e.clone();
    };
    check_no_quantity(other);
    if is_dimension(other) {
        return dimension_of(&ops::mul(e.arg(0), other.arg(0)));
    }
    if other.free_symbols().is_empty() {
        return e.clone();
    }
    if !other.is_a(Tag::Expr) {
        not_ported("Dimension.__mul__ of no Expr");
    }
    crate::mul::mul(vec![e.clone(), other.clone()])
}

/// `Pow(other, -1)`.
fn inverse(other: &Obj) -> Obj {
    Obj::Expr(crate::power::pow(
        &eval::sympify_strict(other),
        &s::negative_one(),
    ))
}

/// `Dimension.__truediv__(other)`.
pub(super) fn truediv(e: &Expr, other: &Obj) -> Expr {
    mul(e, &inverse(other))
}

/// `Dimension.__rtruediv__(other)`: `other * pow(self, -1)`.
pub(super) fn rtruediv(e: &Expr, other: &Obj) -> Obj {
    let inverse = Obj::Expr(eval_power(e, &s::negative_one()));
    dispatch::binary("*", other, &inverse)
}

/// `Dimension._from_dimensional_dependencies(dependencies)`: 1, the Python
/// number, if there are none.
fn from_dimensional_dependencies(dependencies: &Deps) -> Obj {
    dependencies.iter().fold(int(1), |x, (d, e)| {
        let power = dispatch::binary("**", &Obj::Expr(d.clone()), e);
        dispatch::binary("*", &x, &power)
    })
}

pub(super) fn dimension_attribute(e: &Expr, name: &str) -> Option<Obj> {
    Some(match name {
        "name" | "_name" => Obj::Expr(e.arg(0).clone()),
        "symbol" | "_symbol" => symbol_of(e),
        "is_number" => Obj::Bool(false),
        _ => return None,
    })
}

pub(super) fn dimension_method(e: &Expr, name: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match name {
        "_eval_power" => {
            let [other] = args.bind(["other"], 1);
            let other = sympify_expr(&other.expect("required"));
            Obj::Expr(eval_power(e, &other))
        }
        "has_integer_powers" => {
            let [dim_sys] = args.bind(["dim_sys"], 1);
            let deps = dim_sys
                .expect("required")
                .call_method("get_dimensional_dependencies", vec![Obj::Expr(e.clone())]);
            let powers = deps.as_dict().borrow();
            Obj::Bool(powers.iter().all(|(_, p)| p.attr("is_Integer").truthy()))
        }
        _ => return Err(args),
    })
}

// ---------------------------------------------------------------------------
// DimensionSystem

/// A `dict` of dimensions and their powers. (A power is a Python `int` or a
/// SymPy number, depending on where it comes from.)
pub(super) type Deps = PyDict<Expr, Obj>;

/// `{k: 1}`.
fn single(k: Expr) -> Deps {
    let mut d = Deps::new();
    d.insert(k, int(1));
    d
}

pub(super) fn deps_eq(a: &Deps, b: &Deps) -> bool {
    a.len() == b.len()
        && a.iter()
            .all(|(k, v)| b.get(k).is_some_and(|w| eval::py_eq(v, w)))
}

fn deps_obj(d: &Deps) -> Obj {
    Obj::dict(
        d.iter()
            .map(|(k, v)| (Obj::Expr(k.clone()), v.clone()))
            .collect(),
    )
}

/// The items of a `dict` or a `Dict`.
fn items(d: &Obj) -> Vec<(Obj, Obj)> {
    match d {
        Obj::Dict(d) => d.borrow().to_vec(),
        Obj::Expr(d) if d.is_cls(C::Dict) => containers::dict_items(d)
            .into_iter()
            .map(|(k, v)| (Obj::Expr(k), Obj::Expr(v)))
            .collect(),
        o => not_ported(format!(
            "DimensionSystem with a {} for a dict",
            eval::type_name(o)
        )),
    }
}

/// `parse_dim(dim)` and `parse_dim_name(dim)`.
fn parse_dim(dim: &Obj) -> Expr {
    match dim {
        Obj::Str(t) => dimension_of(&symbol(t)),
        Obj::Expr(e) if is_dimension(e) => e.clone(),
        Obj::Expr(e) if e.is_a(Tag::Symbol) => dimension_of(e),
        o => type_error(format!("{o:?} wrong type")),
    }
}

/// `Dict({k: v, ...})`.
fn sympy_dict(items: impl Iterator<Item = (Expr, Expr)>) -> Expr {
    containers::dict(items.map(|(k, v)| containers::tuple(vec![k, v])).collect())
}

/// `DimensionSystem.__new__(cls, base_dims, derived_dims=(),
/// dimensional_dependencies={})`.
pub(super) fn new_system(mut args: Args) -> Expr {
    let names = ["base_dims", "derived_dims", "dimensional_dependencies"];
    let [base, derived, deps] = args.bind(names, 1);
    let all = |o: Option<Obj>| -> Vec<Obj> { o.map_or(vec![], |o| dispatch::iterate(&o)) };
    make_system(
        &all(base),
        &all(derived),
        &deps.map_or(vec![], |d| items(&d)),
    )
}

/// Sets the dicts of a `DimensionSystem` that was read with its state.
pub(crate) fn remember_maps<'a>(e: &Expr, get: impl Fn(&str) -> Option<&'a Obj>) {
    let maps = ["_quantity_dimension_map", "_quantity_scale_factors"].map(get);
    if let [Some(dimensions), Some(scale_factors)] = maps {
        let maps = Maps {
            dimensions: dimensions.clone(),
            scale_factors: scale_factors.clone(),
        };
        state::set_dimension_system_maps(e, maps);
    }
}

/// `DimensionSystem.func(*args)`.
pub(crate) fn rebuild_system(args: Vec<Expr>) -> Expr {
    new_system(Args {
        name: "DimensionSystem.__new__".to_string(),
        pos: args.into_iter().map(Obj::Expr).collect(),
        kw: vec![],
    })
}

fn make_system(base_dims: &[Obj], derived_dims: &[Obj], deps: &[(Obj, Obj)]) -> Expr {
    let mut base_dims: Vec<Expr> = base_dims.iter().map(parse_dim).collect();
    let mut derived_dims: Vec<Expr> = derived_dims.iter().map(parse_dim).collect();
    let deps = Obj::dict(deps.to_vec());
    let deps = deps.as_dict();
    for dim in &base_dims {
        let k = Obj::Expr(dim.clone());
        if let Some(own) = dict_get(deps, &k) {
            let own = items(&own);
            let power = own.iter().find(|(d, _)| eval::py_eq(d, &k)).map(|x| &x.1);
            if own.len() != 1 || !power.is_some_and(|p| eval::py_eq(p, &int(1))) {
                raise(ErrorKind::IndexError, "Repeated value in base dimensions");
            }
        }
        dict_set(deps, &k, deps_obj(&single(dim.clone())));
    }
    for (dim, _) in deps.borrow().iter() {
        let dim = parse_dim(dim);
        if !derived_dims.contains(&dim) && !base_dims.contains(&dim) {
            derived_dims.push(dim);
        }
    }
    let parse_dict = |d: &Obj| -> Expr {
        sympy_dict(
            items(d)
                .into_iter()
                .map(|(i, j)| (parse_dim(&i), sympify_expr(&j))),
        )
    };
    // Make sure everything is a SymPy type:
    let mut all: PyDict<Expr, Expr> = PyDict::new();
    for (i, j) in deps.borrow().iter() {
        all.insert(parse_dim(i), parse_dict(j));
    }
    for dim in &derived_dims {
        if base_dims.contains(dim) {
            raise(
                ErrorKind::ValueError,
                format!("Dimension {} both in base and derived", text(dim)),
            );
        }
        if !all.contains_key(dim) {
            all.insert(
                dim.clone(),
                sympy_dict([(dim.clone(), s::one())].into_iter()),
            );
        }
    }
    sorted_default(&mut base_dims);
    sorted_default(&mut derived_dims);
    let deps = sympy_dict(all.iter().map(|(k, v)| (k.clone(), v.clone())));
    crate::construct::raw(
        C::DimensionSystem,
        vec![
            containers::tuple(base_dims),
            containers::tuple(derived_dims),
            deps,
        ],
    )
}

/// A `DimensionSystem` as a `_QuantityMapper`.
pub(super) struct SystemMapper<'a>(pub &'a Expr);

impl Mapper for SystemMapper<'_> {
    fn maps(&self) -> Maps {
        state::dimension_system_maps(self.0).unwrap_or_else(|| {
            let maps = Maps::new();
            state::set_dimension_system_maps(self.0, maps.clone());
            maps
        })
    }
    fn quantity_dimension(&self, unit: &Expr) -> Expr {
        get_quantity_dimension(self, unit)
    }
    fn quantity_scale_factor(&self, unit: &Expr) -> Expr {
        get_quantity_scale_factor(self, unit)
    }
    fn dimensional_expr(&self, _: &Expr) -> Expr {
        raise(
            ErrorKind::AttributeError,
            "'DimensionSystem' object has no attribute 'get_dimensional_expr'",
        )
    }
}

/// `result.func == name.func` for two applied functions.
fn same_func(a: &Expr, b: &Expr) -> bool {
    a.cls() == b.cls() && a.undef_data() == b.undef_data()
}

fn not_dimensionless(name: &Expr) -> ! {
    type_error(format!(
        "The input arguments for the function {} must be dimensionless.",
        name.class_name()
    ))
}

/// `DimensionSystem._get_dimensional_dependencies_for_name(dimension)`.
fn dependencies_for_name(system: &Expr, dimension: &Expr) -> Deps {
    let name = if is_dimension(dimension) {
        dimension.arg(0)
    } else {
        dimension_of(dimension); // (raises for what is no Expr)
        dimension
    };
    let get_for_name = |e: &Expr| dependencies_for_name(system, e);
    if name.is_Symbol() {
        // Dimensions not included in the dependencies are considered
        // as base dimensions:
        let dimension = if is_dimension(dimension) {
            dimension.clone()
        } else {
            dimension_of(dimension)
        };
        return match containers::dict_get(system.arg(2), &dimension) {
            Some(d) => containers::dict_items(&d)
                .into_iter()
                .map(|(k, v)| (k, Obj::Expr(v)))
                .fold(Deps::new(), |mut out, (k, v)| {
                    out.insert(k, v);
                    out
                }),
            None => single(dimension),
        };
    }
    if name.is_number() || name.is_a(Tag::NumberSymbol) {
        return Deps::new();
    }
    if name.is_Mul() {
        let mut ret = Deps::new();
        for i in name.args() {
            for (k, v) in get_for_name(i).iter() {
                let old = ret.get(k).cloned().unwrap_or_else(|| int(0));
                ret.insert(k.clone(), dispatch::binary("+", &old, v));
            }
        }
        let mut out = Deps::new();
        for (k, v) in ret.iter() {
            if !eval::py_eq(v, &int(0)) {
                out.insert(k.clone(), v.clone());
            }
        }
        return out;
    }
    if name.is_Add() {
        let mut dicts = name.args().iter().map(get_for_name);
        let first = dicts.next().expect("an Add has args");
        if dicts.all(|d| deps_eq(&d, &first)) {
            return first;
        }
        type_error("Only equivalent dimensions can be added or subtracted.");
    }
    if name.is_Pow() {
        let (base, exp) = (name.arg(0), name.arg(1));
        let (dim_base, dim_exp) = (get_for_name(base), get_for_name(exp));
        if dim_exp.is_empty() || exp.is_Symbol() {
            let mut out = Deps::new();
            for (k, v) in dim_base.iter() {
                let v = dispatch::binary("*", v, &Obj::Expr(exp.clone()));
                out.insert(k.clone(), v);
            }
            return out;
        }
        type_error("The exponent for the power operator must be a Symbol or dimensionless.");
    }
    if name.is_a(Tag::Function) {
        let dicts: Vec<Deps> = name.args().iter().map(get_for_name).collect();
        let args = dicts
            .iter()
            .map(|d| eval::sympify_strict(&from_dimensional_dependencies(d)))
            .collect();
        let result = name.func(args);
        if is_dimension(&result) {
            return dependencies_for_name(system, &result);
        }
        if !(result.is_a(Tag::Application) && same_func(&result, name)) {
            return get_for_name(&result);
        }
        if name.is_a(Tag::TrigonometricFunction) {
            let angle = single(dimension_of(&symbol("angle")));
            if !dicts[0].is_empty() && !deps_eq(&dicts[0], &angle) {
                not_dimensionless(name);
            }
        } else if dicts.iter().any(|d| !d.is_empty()) {
            not_dimensionless(name);
        }
        return Deps::new();
    }
    type_error(format!(
        "Type {} not implemented for get_dimensional_dependencies",
        name.class_name()
    ))
}

/// `DimensionSystem.get_dimensional_dependencies(name, mark_dimensionless)`.
pub(super) fn dependencies(system: &Expr, name: &Expr, mark_dimensionless: bool) -> Deps {
    let dimdep = dependencies_for_name(system, name);
    if mark_dimensionless && dimdep.is_empty() {
        return single(dimension_of(&s::one()));
    }
    dimdep
}

/// `DimensionSystem.equivalent_dims(dim1, dim2)`.
pub(super) fn equivalent_dims(system: &Expr, dim1: &Expr, dim2: &Expr) -> bool {
    deps_eq(
        &dependencies(system, dim1, false),
        &dependencies(system, dim2, false),
    )
}

/// `DimensionSystem.is_dimensionless(dimension)`.
pub(super) fn is_dimensionless(system: &Expr, dimension: &Expr) -> bool {
    let name = Obj::Expr(dimension.clone()).attr("name");
    eval::py_eq(&name, &int(1)) || dependencies(system, dimension, false).is_empty()
}

/// `DimensionSystem.extend(new_base_dims, new_derived_dims=(),
/// new_dim_deps=None)`.
fn extend(system: &Expr, base: &Obj, derived: Option<Obj>, deps: Option<Obj>) -> Expr {
    let own = |i: usize| system.arg(i).args().iter().cloned().map(Obj::Expr);
    let all = Obj::dict(items(&Obj::Expr(system.arg(2).clone())));
    if let Some(new) = deps.filter(Obj::truthy) {
        for (k, v) in items(&new) {
            dict_set(all.as_dict(), &k, v);
        }
    }
    let base: Vec<Obj> = own(0).chain(dispatch::iterate(base)).collect();
    let derived: Vec<Obj> = own(1)
        .chain(derived.map_or(vec![], |d| dispatch::iterate(&d)))
        .collect();
    let new = make_system(&base, &derived, &items(&all));
    if let Some(maps) = state::dimension_system_maps(system) {
        let copy = |d: &Obj| Obj::dict(d.as_dict().borrow().to_vec());
        let maps = Maps {
            dimensions: copy(&maps.dimensions),
            scale_factors: copy(&maps.scale_factors),
        };
        state::set_dimension_system_maps(&new, maps);
    }
    new
}

/// `DimensionSystem.list_can_dims`.
fn list_can_dims(system: &Expr) -> Vec<Expr> {
    let mut dimset: PyDict<Expr, ()> = PyDict::new();
    for i in system.arg(0).args() {
        for (k, _) in dependencies(system, i, false).iter() {
            dimset.insert(k.clone(), ());
        }
    }
    let mut all: Vec<(String, Expr)> = dimset.keys().map(|k| (text(k), k.clone())).collect();
    py_sort_by(&mut all, |a, b| a.0 < b.0);
    all.into_iter().map(|x| x.1).collect()
}

/// The items of the column `DimensionSystem.dim_can_vector(dim)`.
fn can_vector(system: &Expr, dim: &Expr) -> Vec<Obj> {
    let deps = dependencies(system, dim, false);
    list_can_dims(system)
        .iter()
        .map(|d| deps.get(d).cloned().unwrap_or_else(|| int(0)))
        .collect()
}

/// `reduce(lambda x, y: x.row_join(y), [self.dim_can_vector(d) for d in dims])`.
fn joined(system: &Expr, dims: &[Expr]) -> Obj {
    dims.iter()
        .map(|d| matrix(can_vector(system, d)))
        .reduce(|x, y| x.call_method("row_join", vec![y]))
        .unwrap_or_else(|| type_error("reduce() of empty iterable with no initial value"))
}

/// `Matrix(vec)`.
pub(super) fn matrix(vec: Vec<Obj>) -> Obj {
    let class = dispatch::object("sympy.matrices.dense.MutableDenseMatrix", true);
    dispatch::call(&class, vec![Obj::list(vec)], vec![])
}

/// `DimensionSystem.can_transf_matrix`.
fn can_transf_matrix(system: &Expr) -> Obj {
    let mut dims: Vec<(String, Expr)> = system
        .arg(0)
        .args()
        .iter()
        .map(|d| (text(d), d.clone()))
        .collect();
    py_sort_by(&mut dims, |a, b| a.0 < b.0);
    let dims: Vec<Expr> = dims.into_iter().map(|x| x.1).collect();
    joined(system, &dims).call_method("inv", vec![])
}

/// `DimensionSystem.dim_vector(dim)`.
fn dim_vector(system: &Expr, dim: &Expr) -> Obj {
    let vector = matrix(can_vector(system, dim));
    dispatch::binary("*", &can_transf_matrix(system), &vector)
}

/// `DimensionSystem.print_dim_base(dim)`.
fn print_dim_base(system: &Expr, dim: &Expr) -> Obj {
    let dims = dispatch::iterate(&dim_vector(system, dim));
    let symbols = system.arg(0).args().iter().map(|i| match symbol_of(i) {
        Obj::None => Obj::Expr(i.arg(0).clone()),
        x => x,
    });
    symbols.zip(dims).fold(Obj::Expr(s::one()), |res, (s, p)| {
        dispatch::binary("*", &res, &dispatch::binary("**", &s, &p))
    })
}

pub(super) fn system_attribute(e: &Expr, name: &str) -> Option<Obj> {
    Some(match name {
        "args" => Obj::tuple(e.args().iter().cloned().map(Obj::Expr).collect()),
        "func" => dispatch::object(e.info().path, true),
        "base_dims" => Obj::Expr(e.arg(0).clone()),
        "derived_dims" => Obj::Expr(e.arg(1).clone()),
        "dimensional_dependencies" => Obj::Expr(e.arg(2).clone()),
        "_quantity_dimension_map" => SystemMapper(e).maps().dimensions,
        "_quantity_scale_factors" => SystemMapper(e).maps().scale_factors,
        "list_can_dims" => Obj::tuple(list_can_dims(e).into_iter().map(Obj::Expr).collect()),
        "inv_can_transf_matrix" => joined(e, e.arg(0).args()),
        "can_transf_matrix" => can_transf_matrix(e),
        "dim" => int(e.arg(0).args().len() as i64),
        "is_consistent" => joined(e, e.arg(0).args()).attr("is_square"),
        _ => return None,
    })
}

/// A dimension given to a method, which may be a string.
fn given(o: Option<Obj>) -> Expr {
    match o.expect("required") {
        Obj::Str(t) => dimension_of(&symbol(&t)),
        o => sympify_expr(&o),
    }
}

pub(super) fn system_method(e: &Expr, name: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match name {
        "get_dimensional_dependencies" => {
            let [dim, mark] = args.bind(["name", "mark_dimensionless"], 1);
            let mark = mark.is_some_and(|m| m.truthy());
            deps_obj(&dependencies(e, &given(dim), mark))
        }
        "_get_dimensional_dependencies_for_name" => {
            let [dim] = args.bind(["dimension"], 1);
            deps_obj(&dependencies(e, &given(dim), false))
        }
        "equivalent_dims" => {
            let [a, b] = args.bind(["dim1", "dim2"], 2).map(given);
            Obj::Bool(equivalent_dims(e, &a, &b))
        }
        "is_dimensionless" => {
            let [dim] = args.bind(["dimension"], 1);
            Obj::Bool(is_dimensionless(e, &sympify_expr(&dim.expect("required"))))
        }
        "extend" => {
            let names = ["new_base_dims", "new_derived_dims", "new_dim_deps"];
            let [base, derived, deps] = args.bind(names, 1);
            Obj::Expr(extend(e, &base.expect("required"), derived, deps))
        }
        "dim_can_vector" => {
            let [dim] = args.bind(["dim"], 1);
            matrix(can_vector(e, &given(dim)))
        }
        "dim_vector" => {
            let [dim] = args.bind(["dim"], 1);
            dim_vector(e, &given(dim))
        }
        "print_dim_base" => {
            let [dim] = args.bind(["dim"], 1);
            print_dim_base(e, &given(dim))
        }
        _ => return mapper_method(&SystemMapper(e), name, args),
    })
}
