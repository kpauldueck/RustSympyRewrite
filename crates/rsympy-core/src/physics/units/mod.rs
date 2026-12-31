//! `sympy.physics.units`: units, dimensions and unit systems.
//!
//! The package keeps state in its modules and classes (the defined units,
//! `UnitSystem._unit_systems`, scale factors that hold in every unit
//! system): see [`state`].

pub(crate) mod dimensions;
mod generated_units;
pub(crate) mod prefixes;
pub(crate) mod quantities;
pub(crate) mod state;
mod unitsystem;
pub(crate) mod util;

pub use state::unit;

use std::collections::BTreeSet;

use crate::compare::py_sort_by;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::parsing::areas::Area;
use crate::parsing::ast::Kind;
use crate::parsing::eval::{Args, type_name};
use crate::parsing::protocol::ObjectArea;
use crate::parsing::pyobj::Obj;

use dimensions::{dimension_of, is_dimension};
use prefixes::is_prefix;
use quantities::is_quantity;
use state::Name;

/// The `Basic` classes and the functions.
pub(crate) static AREA: Area = Area {
    call,
    method,
    attribute,
    binop,
    unary,
    text: |e, name| match e.cls() {
        C::Dimension => Some(dimensions::text(e)),
        C::Prefix => Some(prefixes::text(e, name)),
        _ => None,
    },
    sympystr: |p, e| match e.cls() {
        C::Dimension => Some(dimensions::text(e)),
        C::Quantity | C::PhysicalConstant => {
            Some(e.arg(usize::from(p.settings.abbrev)).to_string())
        }
        _ => None,
    },
    latex: |_, e, exp| match e.cls() {
        C::Quantity | C::PhysicalConstant if exp.is_none() => Some(quantities::latex(e)),
        C::Prefix if exp.is_none() => Some(prefixes::latex(e)),
        _ => None,
    },
    pretty: |_, e| match e.cls() {
        C::Quantity | C::PhysicalConstant => Some(quantities::pretty(e)),
        _ => None,
    },
    ..Area::NONE
};

/// The classes that are not `Basic`.
pub(crate) static OBJECTS: ObjectArea = ObjectArea {
    prefix: "sympy.physics.units.",
    method: unitsystem::method,
    property: unitsystem::property,
    class_method: unitsystem::class_method,
    class_value: unitsystem::class_value,
    ..ObjectArea::NONE
};

/// Whether `f` holds of `e` or of a node in it.
fn any_node(e: &Expr, f: &dyn Fn(&Expr) -> bool) -> bool {
    f(e) || e.args().iter().any(|a| any_node(a, f))
}

/// The path under which a module of the package holds this object.
pub fn module_path(o: &Obj) -> Option<&'static str> {
    o.as_inst().and_then(state::module_path)
}

/// The unit system that a module of the package holds under this path.
pub(crate) fn module_object(path: &str) -> Option<Obj> {
    if let Some(name) = path.strip_prefix("sympy.physics.units.definitions.dimension_definitions.")
    {
        return state::unit(name).map(Obj::Expr);
    }
    let name = match path.strip_prefix("sympy.physics.units.systems.")? {
        "SI" | "si.SI" => "SI",
        "MKS" | "mks.MKS" => "MKS",
        "MKSA" | "mksa.MKSA" => "MKSA",
        "natural" | "natural.natural" => "Natural system",
        "cgs.cgs_gauss" => "cgs_gauss",
        _ => return None,
    };
    Some(Obj::Inst(state::imported_system(name)))
}

fn call(target: &str, args: Args) -> Result<Obj, Args> {
    let Some(path) = target.strip_prefix("sympy.physics.units.") else {
        return Err(args);
    };
    Ok(match path {
        "quantities.Quantity" => Obj::Expr(quantities::new(C::Quantity, args)),
        "quantities.PhysicalConstant" => Obj::Expr(quantities::new(C::PhysicalConstant, args)),
        "dimensions.Dimension" => Obj::Expr(dimensions::new(args)),
        "dimensions.DimensionSystem" => Obj::Expr(dimensions::new_system(args)),
        "prefixes.Prefix" => Obj::Expr(prefixes::new(args)),
        "prefixes.prefix_unit" => prefixes::prefix_unit(args),
        "find_unit" => find_unit(args),
        _ => match path.strip_prefix("util.") {
            Some(name) => return util::function(name, args),
            None => return Err(args),
        },
    })
}

fn method(obj: &Obj, name: &str, args: Args) -> Result<Obj, Args> {
    let Obj::Expr(e) = obj else {
        return Err(args);
    };
    match e.cls() {
        C::Quantity | C::PhysicalConstant => quantities::method(e, name, args),
        C::Dimension => dimensions::dimension_method(e, name, args),
        C::DimensionSystem => dimensions::system_method(e, name, args),
        _ => Err(args),
    }
}

fn attribute(obj: &Obj, name: &str) -> Option<Obj> {
    let Obj::Expr(e) = obj else {
        return None;
    };
    match e.cls() {
        C::Quantity | C::PhysicalConstant => quantities::attribute(e, name),
        C::Dimension => dimensions::dimension_attribute(e, name),
        C::DimensionSystem => dimensions::system_attribute(e, name),
        C::Prefix => prefixes::attribute(e, name),
        _ => None,
    }
}

/// The operators of `Dimension` and `Prefix`. Both have a higher
/// `_op_priority` than other expressions, so theirs is used on either side.
fn binop(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    let of = |o: &Obj, is: fn(&Expr) -> bool| match o {
        Obj::Expr(e) if is(e) => Some(e.clone()),
        _ => None,
    };
    if let Some(d) = of(a, is_dimension) {
        return Some(Obj::Expr(match op {
            Kind::Add | Kind::Sub => dimensions::add(&d, b),
            Kind::Mult => dimensions::mul(&d, b),
            Kind::Div => dimensions::truediv(&d, b),
            Kind::Pow => {
                let b = crate::parsing::eval::sympify_expr(b);
                dimensions::eval_power(&d, &b)
            }
            _ => return None,
        }));
    }
    if let Some(p) = of(a, is_prefix) {
        match op {
            Kind::Mult => return Some(prefixes::mul(&p, b).unwrap_or_else(|| plain(op, a, b))),
            Kind::Div => return Some(prefixes::truediv(&p, b).unwrap_or_else(|| plain(op, a, b))),
            // (only a dimension on the other side has its own)
            _ => {}
        }
        return None;
    }
    if let Some(d) = of(b, is_dimension) {
        if of(a, |e| e.is_cls(C::NaN)).is_some() && op != Kind::Pow {
            return Some(a.clone()); // NaN.__add__ etc.
        }
        return Some(match op {
            Kind::Add | Kind::Sub => Obj::Expr(dimensions::add(&d, a)),
            Kind::Mult => Obj::Expr(dimensions::mul(&d, a)),
            Kind::Div => dimensions::rtruediv(&d, a),
            _ => return None,
        });
    }
    match (op, of(b, is_prefix)) {
        (Kind::Div, Some(p)) => Some(prefixes::rtruediv(&p, a)),
        _ => None,
    }
}

/// `Expr.__mul__` or `Expr.__truediv__`, for a `Prefix` on the left.
fn plain(op: Kind, a: &Obj, b: &Obj) -> Obj {
    let [a, b] = [a, b].map(|o| match o {
        Obj::Expr(e) if !e.is_a(crate::generated::Tag::Expr) => {
            not_ported(format!("a Prefix times or over a {}", e.class_name()))
        }
        o => crate::parsing::eval::sympify_strict(o),
    });
    let b = match op {
        Kind::Div => crate::power::pow(&b, &crate::numbers::s::negative_one()),
        _ => b,
    };
    Obj::Expr(crate::mul::mul(vec![a, b]))
}

fn unary(op: Kind, a: &Obj) -> Option<Obj> {
    match (op, a) {
        // Dimension.__neg__
        (Kind::USub, Obj::Expr(e)) if is_dimension(e) => Some(a.clone()),
        _ => None,
    }
}

/// `find_unit(quantity, unit_system="SI")`.
fn find_unit(mut args: Args) -> Obj {
    let [quantity, system] = args.bind(["quantity", "unit_system"], 1);
    let system = system.unwrap_or_else(|| Obj::str("SI"));
    let mut rv = BTreeSet::new();
    match quantity.expect("required") {
        Obj::Str(quantity) => {
            unitsystem::get_unit_system(&system);
            let all = state::named_quantities();
            rv.extend(all.iter().map(|x| x.0).filter(|n| n.contains(&*quantity)));
            match state::name(&quantity) {
                Some(Name::Dimension(_)) => {
                    let dim = state::unit(&quantity).expect("a dimension");
                    rv.extend(units_of(&dim, &Obj::str("SI")));
                }
                Some(_) => {}
                None => raise(
                    ErrorKind::AttributeError,
                    format!("module 'sympy.physics.units' has no attribute '{quantity}'"),
                ),
            }
        }
        Obj::Expr(e) => rv.extend(units_of(&e, &system)),
        // (whatever is no unit or dimension has the dimension 1)
        Obj::Bool(_) | Obj::Int(_) | Obj::Float(_) | Obj::None => {
            rv.extend(units_of(&crate::numbers::s::one(), &system));
        }
        o => not_ported(format!("find_unit of a {}", type_name(&o))),
    }
    // sorted(set(rv), key=lambda x: (len(x), x))
    let mut rv: Vec<&str> = rv.into_iter().collect();
    py_sort_by(&mut rv, |a, b| (a.len(), a) < (b.len(), b));
    Obj::list(rv.into_iter().map(Obj::str).collect())
}

/// The names of the package's units that have the dimension of `quantity`.
fn units_of(quantity: &Expr, system: &Obj) -> Vec<&'static str> {
    let system = unitsystem::get_unit_system(system);
    let dim = if is_quantity(quantity) {
        quantities::dimension(quantity)
    } else if is_dimension(quantity) {
        quantity.clone()
    } else {
        dimension_of(&unitsystem::dimensional_expr(&system, quantity))
    };
    state::named_quantities()
        .into_iter()
        .filter(|(_, other)| quantities::dimension(other) == dim)
        .map(|x| x.0)
        .collect()
}
