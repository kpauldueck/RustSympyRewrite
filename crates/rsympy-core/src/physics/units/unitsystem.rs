//! `sympy.physics.units.unitsystem`: `UnitSystem`.

use std::rc::Rc;

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::{py_eq, s};
use crate::ops;
use crate::parsing::dispatch;
use crate::parsing::eval::{self, Args};
use crate::parsing::instance::{Inst, int};
use crate::parsing::protocol::dict_set;
use crate::parsing::pyobj::Obj;

use super::dimensions::{
    self, Mapper, dimension_of, equivalent_dims, is_dimension, is_dimensionless,
};
use super::quantities::{self, is_quantity};
use super::state::{self, Maps};

pub(super) const PATH: &str = "sympy.physics.units.unitsystem.UnitSystem";

/// A `UnitSystem` as a `_QuantityMapper`.
struct System<'a>(&'a Rc<Inst>);

impl Mapper for System<'_> {
    fn maps(&self) -> Maps {
        Maps {
            dimensions: self.0.attr("_quantity_dimension_map"),
            scale_factors: self.0.attr("_quantity_scale_factors"),
        }
    }
    fn quantity_dimension(&self, unit: &Expr) -> Expr {
        quantity_dimension(self.0, unit)
    }
    fn quantity_scale_factor(&self, unit: &Expr) -> Expr {
        quantity_scale_factor(self.0, unit)
    }
    fn dimensional_expr(&self, expr: &Expr) -> Expr {
        dimensional_expr(self.0, expr)
    }
}

/// `self.get_dimension_system()`; `None` has none of the attributes that
/// every caller asks it for.
pub(super) fn dimension_system(system: &Rc<Inst>) -> Expr {
    match system.attr("_dimension_system") {
        Obj::Expr(e) if e.is_cls(C::DimensionSystem) => e,
        Obj::None => raise(
            ErrorKind::AttributeError,
            "'NoneType' object has no attribute of a DimensionSystem",
        ),
        _ => not_ported("a UnitSystem whose dimension system is no DimensionSystem"),
    }
}

fn own_entry(map: &Obj, unit: &Expr) -> Option<Expr> {
    let map = map.as_dict().borrow();
    map.iter().find_map(|(k, v)| match (k, v) {
        (Obj::Expr(k), Obj::Expr(v)) if k == unit => Some(v.clone()),
        _ => None,
    })
}

/// `UnitSystem.get_quantity_dimension(unit)`.
pub(super) fn quantity_dimension(system: &Rc<Inst>, unit: &Expr) -> Expr {
    state::dimension_system_maps(&dimension_system(system))
        .and_then(|m| own_entry(&m.dimensions, unit))
        .unwrap_or_else(|| dimensions::get_quantity_dimension(&System(system), unit))
}

/// `UnitSystem.get_quantity_scale_factor(unit)`.
pub(super) fn quantity_scale_factor(system: &Rc<Inst>, unit: &Expr) -> Expr {
    state::dimension_system_maps(&dimension_system(system))
        .and_then(|m| own_entry(&m.scale_factors, unit))
        .unwrap_or_else(|| dimensions::get_quantity_scale_factor(&System(system), unit))
}

/// `UnitSystem.get_unit_system(unit_system)`.
pub(super) fn get_unit_system(unit_system: &Obj) -> Rc<Inst> {
    if let Obj::Inst(i) = unit_system
        && i.is_instance(PATH)
    {
        return i.clone();
    }
    state::unit_systems()
        .into_iter()
        .find(|(name, _)| eval::py_eq(name, unit_system))
        .map(|(_, s)| s)
        .unwrap_or_else(|| raise(ErrorKind::ValueError, "Unit system is not supported."))
}

/// `UnitSystem.get_default_unit_system()`.
pub(super) fn default_system() -> Rc<Inst> {
    get_unit_system(&Obj::str("SI"))
}

fn tuple_items(o: &Obj) -> Vec<Obj> {
    dispatch::iterate(o)
}

/// `UnitSystem.__init__(self, base_units, units=(), name="", descr="",
/// dimension_system=None, derived_units={})`.
fn init(system: &Rc<Inst>, args: &mut Args) {
    let names = [
        "base_units",
        "units",
        "name",
        "descr",
        "dimension_system",
        "derived_units",
    ];
    let [base, units, name, descr, dims, derived] = args.bind(names, 1);
    let base = tuple_items(&base.expect("required"));
    let units = units.map_or(vec![], |u| tuple_items(&u));
    let name = name.unwrap_or_else(|| Obj::str(""));
    state::set_unit_system(&name, system);
    system.set("name", name);
    system.set("descr", descr.unwrap_or_else(|| Obj::str("")));
    // (tuple(set(base_units) | set(units)): the order is Python's hashes')
    let mut all: Vec<Obj> = vec![];
    for u in base.iter().chain(&units) {
        if !all.iter().any(|x| eval::py_eq(x, u)) {
            all.push(u.clone());
        }
    }
    system.set("_base_units", Obj::tuple(base));
    system.set("_dimension_system", dims.unwrap_or(Obj::None));
    system.set("_units", Obj::tuple(all));
    system.set(
        "_derived_units",
        derived.unwrap_or_else(|| Obj::dict(vec![])),
    );
    let maps = Maps::new();
    system.set("_quantity_dimension_map", maps.dimensions);
    system.set("_quantity_scale_factors", maps.scale_factors);
}

/// `UnitSystem.extend(base, units=(), name="", description="",
/// dimension_system=None, derived_units={})`.
fn extend(system: &Rc<Inst>, args: &mut Args) -> Obj {
    let names = [
        "base",
        "units",
        "name",
        "description",
        "dimension_system",
        "derived_units",
    ];
    let [base, units, name, descr, dims, derived] = args.bind(names, 1);
    let join = |own: &str, more: Option<Obj>| {
        let mut all = tuple_items(&system.attr(own));
        all.extend(more.map_or(vec![], |m| tuple_items(&m)));
        Obj::tuple(all)
    };
    let all = Obj::dict(system.attr("_derived_units").as_dict().borrow().to_vec());
    if let Some(derived) = derived {
        for (k, v) in derived.as_dict().borrow().iter() {
            dict_set(all.as_dict(), k, v.clone());
        }
    }
    let args = vec![
        join("_base_units", base),
        join("_units", units),
        name.unwrap_or_else(|| Obj::str("")),
        descr.unwrap_or_else(|| Obj::str("")),
        dims.unwrap_or(Obj::None),
        all,
    ];
    let new = Inst::bare(PATH);
    let mut args = Args {
        name: "UnitSystem.__init__".to_string(),
        pos: args,
        kw: vec![],
    };
    init(&new, &mut args);
    Obj::Inst(new)
}

/// `(independent, count)` for each of `Derivative.variable_count`.
fn variable_count(e: &Expr) -> impl Iterator<Item = (&Expr, &Expr)> {
    e.args()[1..].iter().map(|vc| (vc.arg(0), vc.arg(1)))
}

/// `UnitSystem.get_dimensional_expr(expr)`.
pub(super) fn dimensional_expr(system: &Rc<Inst>, expr: &Expr) -> Expr {
    let get = |e: &Expr| dimensional_expr(system, e);
    if expr.is_Mul() {
        crate::mul::mul(expr.args().iter().map(get).collect())
    } else if expr.is_Pow() {
        ops::pow(&get(expr.arg(0)), expr.arg(1))
    } else if expr.is_Add() {
        get(expr.arg(0))
    } else if expr.is_cls(C::Derivative) {
        variable_count(expr).fold(get(expr.arg(0)), |dim, (independent, count)| {
            ops::div(&dim, &ops::pow(&get(independent), count))
        })
    } else if expr.is_a(Tag::Function) {
        let args: Vec<Expr> = expr.args().iter().map(get).collect();
        if args.iter().all(|i| py_eq(i, &s::one())) {
            return s::one();
        }
        expr.func(args)
    } else if is_quantity(expr) {
        quantity_dimension(system, expr).arg(0).clone()
    } else {
        s::one()
    }
}

/// `factor, dim = pair`.
fn unpack((factor, mut dims): (Expr, Vec<Expr>)) -> (Expr, Expr) {
    match (dims.pop(), dims.is_empty()) {
        (Some(d), true) => (factor, d),
        (None, _) => raise(ErrorKind::ValueError, "not enough values to unpack"),
        _ => raise(ErrorKind::ValueError, "too many values to unpack"),
    }
}

/// `UnitSystem._collect_factor_and_dimension(expr)`: the factor and one
/// dimension, but for a function the dimension of each arg.
pub(super) fn collect_factor_and_dimension(system: &Rc<Inst>, expr: &Expr) -> (Expr, Vec<Expr>) {
    let collect = |e: &Expr| collect_factor_and_dimension(system, e);
    let one = || dimension_of(&s::one());
    if is_quantity(expr) {
        return (
            quantities::scale_factor(expr),
            vec![quantities::dimension(expr)],
        );
    }
    let (factor, dim) = if expr.is_Mul() {
        let mut factor = s::one();
        let mut dimension = one();
        for arg in expr.args() {
            let (arg_factor, arg_dim) = unpack(collect(arg));
            factor = ops::mul(&factor, &arg_factor);
            dimension = ops::mul(&dimension, &arg_dim);
        }
        (factor, dimension)
    } else if expr.is_Pow() {
        let (factor, dim) = unpack(collect(expr.arg(0)));
        let (exp_factor, exp_dim) = unpack(collect(expr.arg(1)));
        let exp_dim = if is_dimensionless(&dimension_system(system), &exp_dim) {
            s::one()
        } else {
            exp_dim
        };
        (
            ops::pow(&factor, &exp_factor),
            ops::pow(&dim, &ops::mul(&exp_factor, &exp_dim)),
        )
    } else if expr.is_Add() {
        let (mut factor, dim) = unpack(collect(expr.arg(0)));
        for addend in &expr.args()[1..] {
            let (addend_factor, addend_dim) = unpack(collect(addend));
            if !equivalent_dims(&dimension_system(system), &dim, &addend_dim) {
                raise(
                    ErrorKind::ValueError,
                    format!("Dimension of \"{addend}\" is {addend_dim}, but it should be {dim}"),
                );
            }
            factor = ops::add(&factor, &addend_factor);
        }
        (factor, dim)
    } else if expr.is_cls(C::Derivative) {
        let (mut factor, mut dim) = unpack(collect(expr.arg(0)));
        for (independent, count) in variable_count(expr) {
            let (ifactor, idim) = unpack(collect(independent));
            factor = ops::div(&factor, &ops::pow(&ifactor, count));
            dim = ops::div(&dim, &ops::pow(&idim, count));
        }
        (factor, dim)
    } else if expr.is_a(Tag::Function) {
        let mut factors = vec![];
        let mut dims = vec![];
        for arg in expr.args() {
            let (f, mut d) = collect(arg);
            if d.is_empty() {
                raise(ErrorKind::IndexError, "tuple index out of range");
            }
            let d = d.swap_remove(0);
            factors.push(f);
            dims.push(if is_dimensionless(&dimension_system(system), &d) {
                one()
            } else {
                d
            });
        }
        return (expr.func(factors), dims);
    } else if is_dimension(expr) {
        (s::one(), expr.clone())
    } else {
        (expr.clone(), one())
    };
    (factor, vec![dim])
}

/// `UnitSystem.__str__()`.
fn text(system: &Rc<Inst>) -> Obj {
    let name = system.attr("name");
    if !eval::py_eq(&name, &Obj::str("")) {
        return name;
    }
    let units: Vec<String> = tuple_items(&system.attr("_base_units"))
        .iter()
        .map(|d| match d {
            Obj::Str(t) => t.to_string(),
            Obj::Expr(e) => e.to_string(),
            _ => not_ported("UnitSystem.__str__: a base unit that is no SymPy object"),
        })
        .collect();
    Obj::str(&format!("UnitSystem(({}))", units.join(", ")))
}

/// `UnitSystem.__repr__()`: `repr` of the tuple of the base units.
fn repr(system: &Rc<Inst>) -> Obj {
    let units: Vec<String> = tuple_items(&system.attr("_base_units"))
        .iter()
        .map(|d| match d {
            Obj::Expr(e) => e.to_string(),
            Obj::Str(t) if !t.contains(['\'', '\\']) && t.chars().all(|c| !c.is_control()) => {
                format!("'{t}'")
            }
            _ => not_ported("UnitSystem.__repr__: a base unit that is no SymPy object"),
        })
        .collect();
    let comma = if units.len() == 1 { "," } else { "" };
    Obj::str(&format!("<UnitSystem: ({}{comma})>", units.join(", ")))
}

/// `UnitSystem.get_units_non_prefixed()`.
fn units_non_prefixed(system: &Rc<Inst>) -> Obj {
    let units = tuple_items(&system.attr("_units"));
    let plain =
        |u: &Obj| !u.attr("is_prefixed").truthy() && !u.attr("is_physical_constant").truthy();
    Obj::Set(units.into_iter().filter(plain).collect::<Vec<_>>().into())
}

fn given(o: Option<Obj>, what: &str) -> Expr {
    match o.expect("required") {
        Obj::Expr(e) => e,
        o => not_ported(format!("{what} of a {}", eval::type_name(&o))),
    }
}

/// The methods of `UnitSystem` and `_QuantityMapper`.
pub(super) fn method(_: &str, name: &str, system: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    Some(match name {
        "__init__" => {
            init(system, args);
            Obj::None
        }
        "__str__" => text(system),
        "__repr__" => repr(system),
        "extend" => extend(system, args),
        "get_dimension_system" => {
            args.bind::<0>([], 0);
            system.attr("_dimension_system")
        }
        "get_dimensional_expr" => {
            let [expr] = args.bind(["expr"], 1);
            match expr {
                Some(Obj::Expr(e)) => Obj::Expr(dimensional_expr(system, &e)),
                // (a Python number is none of the classes it asks for)
                _ => Obj::Expr(s::one()),
            }
        }
        "_collect_factor_and_dimension" => {
            let [expr] = args.bind(["expr"], 1);
            if let Some(n @ (Obj::Int(_) | Obj::Float(_))) = expr {
                return Some(Obj::tuple(vec![n, Obj::Expr(dimension_of(&s::one()))]));
            }
            let (factor, dims) = collect_factor_and_dimension(system, &given(expr, name));
            let all = std::iter::once(factor).chain(dims);
            Obj::tuple(all.map(Obj::Expr).collect())
        }
        "get_units_non_prefixed" => {
            args.bind::<0>([], 0);
            units_non_prefixed(system)
        }
        _ => {
            let taken = Args {
                name: std::mem::take(&mut args.name),
                pos: std::mem::take(&mut args.pos),
                kw: std::mem::take(&mut args.kw),
            };
            return dimensions::mapper_method(&System(system), name, taken).ok();
        }
    })
}

/// The properties of `UnitSystem`.
pub(super) fn property(_: &str, name: &str, system: &Rc<Inst>) -> Option<Obj> {
    Some(match name {
        "dim" => int(tuple_items(&system.attr("_base_units")).len() as i64),
        "is_consistent" => Obj::Expr(dimension_system(system)).attr("is_consistent"),
        "derived_units" => system.attr("_derived_units"),
        _ => return None,
    })
}

/// The static methods of `UnitSystem`.
pub(super) fn class_method(_: &str, name: &str, _: &str, args: &mut Args) -> Option<Obj> {
    Some(Obj::Inst(match name {
        "get_unit_system" => {
            let [system] = args.bind(["unit_system"], 1);
            get_unit_system(&system.expect("required"))
        }
        "get_default_unit_system" => {
            args.bind::<0>([], 0);
            default_system()
        }
        _ => return None,
    }))
}

/// `UnitSystem._unit_systems` (a copy: changing it changes nothing).
pub(super) fn class_value(_: &str, name: &str) -> Option<Obj> {
    (name == "_unit_systems").then(|| {
        Obj::dict(
            state::unit_systems()
                .into_iter()
                .map(|(k, v)| (k, Obj::Inst(v)))
                .collect(),
        )
    })
}
