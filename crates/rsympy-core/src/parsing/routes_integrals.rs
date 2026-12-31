//! The functions, methods and attributes of `sympy.integrals`,
//! `sympy.concrete`, `sympy.holonomic`, `hyperexpand` and `gammasimp` by
//! name: [`super::routes`] for those packages, one module for each area.
//!
//! In each area, `call_function` gives the arguments back when the name is
//! not one of its own, and `METHODS` lists the methods it adds with a test
//! for the objects that have them.

use std::rc::Rc;

use crate::expr::Expr;

use super::areas::Area;
use super::eval::Args;
use super::pyobj::Obj;

mod concrete;
mod holonomic;
pub(super) mod hyper;
pub(crate) mod indexed;
mod integrals;
mod intpoly;
mod manual;
mod meijer;
mod quad;
mod rational;
mod rde;
mod risch;
mod transforms;

/// A method: its name and the objects that have it here.
type Method = (&'static str, fn(&Expr) -> bool);

/// A group of names: its functions, methods and attributes.
struct Group {
    functions: fn(&str, Args) -> Result<Obj, Args>,
    methods: &'static [Method],
    call_method: fn(&Expr, &str, Args) -> Obj,
    attribute: fn(&Expr, &str) -> Option<Obj>,
}

static GROUPS: &[Group] = &[
    // (first: a transform's own `doit` has more to return than an expression)
    Group {
        functions: transforms::call_function,
        methods: transforms::METHODS,
        call_method: transforms::call_method,
        attribute: transforms::attribute,
    },
    Group {
        functions: concrete::call_function,
        methods: concrete::METHODS,
        call_method: concrete::call_method,
        attribute: concrete::attribute,
    },
    Group {
        functions: holonomic::call_function,
        methods: holonomic::METHODS,
        call_method: holonomic::call_method,
        attribute: holonomic::attribute,
    },
    Group {
        functions: hyper::call_function,
        methods: hyper::METHODS,
        call_method: hyper::call_method,
        attribute: hyper::attribute,
    },
    Group {
        functions: integrals::call_function,
        methods: integrals::METHODS,
        call_method: integrals::call_method,
        attribute: integrals::attribute,
    },
    Group {
        functions: intpoly::call_function,
        methods: intpoly::METHODS,
        call_method: intpoly::call_method,
        attribute: intpoly::attribute,
    },
    Group {
        functions: manual::call_function,
        methods: manual::METHODS,
        call_method: manual::call_method,
        attribute: manual::attribute,
    },
    Group {
        functions: meijer::call_function,
        methods: meijer::METHODS,
        call_method: meijer::call_method,
        attribute: meijer::attribute,
    },
    Group {
        functions: quad::call_function,
        methods: quad::METHODS,
        call_method: quad::call_method,
        attribute: quad::attribute,
    },
    Group {
        functions: rational::call_function,
        methods: rational::METHODS,
        call_method: rational::call_method,
        attribute: rational::attribute,
    },
    Group {
        functions: rde::call_function,
        methods: rde::METHODS,
        call_method: rde::call_method,
        attribute: rde::attribute,
    },
    Group {
        functions: risch::call_function,
        methods: risch::METHODS,
        call_method: risch::call_method,
        attribute: risch::attribute,
    },
];

fn call_function(target: &str, mut args: Args) -> Result<Obj, Args> {
    for area in GROUPS {
        args = match (area.functions)(target, args) {
            Ok(o) => return Ok(o),
            Err(args) => args,
        };
    }
    Err(args)
}

fn area_of(e: &Expr, name: &str) -> Option<&'static Group> {
    GROUPS
        .iter()
        .find(|a| a.methods.iter().any(|(n, has)| *n == name && has(e)))
}

fn call_method(obj: &Obj, name: &str, args: Args) -> Result<Obj, Args> {
    match obj {
        Obj::Expr(e) if let Some(group) = area_of(e, name) => {
            Ok((group.call_method)(e, name, args))
        }
        Obj::Inst(i) if let Some(v) = hyper::objects::method(i, name, &args) => Ok(v),
        _ => holonomic::object_method(obj, name, args)
            .or_else(|args| manual::object_method(obj, name, args))
            .or_else(|args| risch::object_method(obj, name, args)),
    }
}

fn attribute(obj: &Obj, name: &str) -> Option<Obj> {
    let e = match obj {
        Obj::Expr(e) => e,
        Obj::Entry(c) => return hyper::class_method(c.target, name),
        _ => {
            let hyper = match obj {
                Obj::Inst(i) => hyper::objects::attribute(i, name),
                _ => None,
            };
            return hyper
                .or_else(|| holonomic::object_attribute(obj, name))
                .or_else(|| risch::object_attribute(obj, name));
        }
    };
    if area_of(e, name).is_some() {
        return Some(Obj::Method(Rc::new((obj.clone(), name.to_string()))));
    }
    GROUPS.iter().find_map(|a| (a.attribute)(e, name))
}

fn call_object(obj: &Obj, args: Args) -> Result<Obj, Args> {
    match obj {
        Obj::Expr(e) => hyper::call_object(e, &args).ok_or(args),
        Obj::Inst(_) => holonomic::call_object(obj, args),
        _ => Err(args),
    }
}

fn eq(a: &Obj, b: &Obj) -> Option<bool> {
    holonomic::object_eq(a, b)
        .or_else(|| manual::object_eq(a, b))
        .or_else(|| risch::object_eq(a, b))
}

/// `repr(o)` or `str(o)` for other objects of these packages.
pub(crate) fn text(i: &crate::parsing::instance::Instance, repr: bool) -> Option<String> {
    risch::text(i, repr).or_else(|| manual::text(i))
}

/// `str(o)` for an operator of `hyperexpand`.
pub(super) fn operator_text(i: &crate::parsing::instance::Instance) -> Option<String> {
    hyper::objects::text(i)
}

/// Whether objects of the class `path` can be read from a recording.
pub(super) fn known_object(path: &str) -> bool {
    let rule = path.strip_prefix("sympy.integrals.manualintegrate.");
    hyper::objects::known(path)
        || rule.is_some_and(|name| crate::integrals::manual::RuleClass::by_name(name).is_some())
}

/// The hooks of these packages, for [`super::areas`].
pub(crate) const AREA: Area = Area {
    call: call_function,
    method: call_method,
    attribute,
    eq,
    binop: |op, a, b| holonomic::binop(op, a, b),
    unary: |op, a| holonomic::unary(op, a),
    call_object,
    ..Area::NONE
};
