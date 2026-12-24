//! The packages of SymPy that hang their names, methods and operators on
//! the evaluator themselves (`sympy.geometry`, `sympy.stats`, ...).
//!
//! Each has an [`Area`]: functions that are asked before the evaluator's own
//! tables. Every one answers "not mine" (`None`, or the arguments back) for
//! what it does not know, and the evaluator goes on: with the core's own
//! code, or with `NotPortedYet` if the object's class overrides what is asked
//! for (`ClassInfo::own`). So a port of a package
//! adds its routes in its own `routes` module, not in [`super::routes`].

use super::ast::Kind;
use super::eval::Args;
use super::pyobj::Obj;

/// The hooks of one package. The defaults ([`Area::NONE`]) know nothing.
pub(crate) struct Area {
    /// `target(*args, **kwargs)`, `target` a class or function by its
    /// `module.qualname`.
    pub call: fn(&str, Args) -> Result<Obj, Args>,
    /// `obj.name(*args, **kwargs)`.
    pub method: fn(&Obj, &str, Args) -> Result<Obj, Args>,
    /// `obj.name`, for what is no method.
    pub attribute: fn(&Obj, &str) -> Option<Obj>,
    /// `a <op> b` for the arithmetic and bitwise operators.
    pub binop: fn(Kind, &Obj, &Obj) -> Option<Obj>,
    /// `<op>a`.
    pub unary: fn(Kind, &Obj) -> Option<Obj>,
    /// `a == b`.
    pub eq: fn(&Obj, &Obj) -> Option<bool>,
    /// `obj[index]`.
    pub subscript: fn(&Obj, &Obj) -> Option<Obj>,
    /// `item in obj`: (obj, item).
    pub contains: fn(&Obj, &Obj) -> Option<bool>,
    /// `list(obj)`.
    pub iterate: fn(&Obj) -> Option<Vec<Obj>>,
    /// `obj(*args, **kwargs)` for an object that is no class or function.
    pub call_object: fn(&Obj, Args) -> Result<Obj, Args>,
}

impl Area {
    pub const NONE: Area = Area {
        call: |_, args| Err(args),
        method: |_, _, args| Err(args),
        attribute: |_, _| None,
        binop: |_, _, _| None,
        unary: |_, _| None,
        eq: |_, _| None,
        subscript: |_, _| None,
        contains: |_, _| None,
        iterate: |_| None,
        call_object: |_, args| Err(args),
    };
}

static AREAS: [&Area; 19] = [
    &super::ext::AREA,
    &super::routes_groebner::AREA,
    &super::routes_roots::AREA,
    &super::routes_monomials::AREA,
    &super::domainmatrix::AREA,
    &super::numberfields::AREA,
    &super::routes_sdm::AREA,
    &super::routes_polyoptions::AREA,
    &super::routes_resultants::AREA,
    &super::routes_polymisc::AREA,
    &super::routes_modules::AREA,
    &super::routes_agca::AREA,
    &super::routes_polyrings::AREA,
    &super::routes_ring_series::AREA,
    &super::routes_subresultants::AREA,
    &crate::geometry::routes::AREA,
    &crate::stats::routes::AREA,
    &crate::vector::routes::AREA,
    &super::routes_integrals::AREA,
];

/// Methods of the packages' classes that take no `self`: a first argument of
/// the class is not the object they belong to.
const STATIC: [&str; 11] = [
    "affine_rank",
    "are_collinear",
    "are_concurrent",
    "are_coplanar",
    "check",
    "is_collinear",
    "is_concyclic",
    "from_args",
    "locate_new",
    "project",
    "sample",
];

pub(crate) fn call(target: &str, args: Args) -> Result<Obj, Args> {
    AREAS
        .iter()
        .try_fold(args, |args, a| match (a.call)(target, args) {
            Ok(v) => Err(v),
            Err(args) => Ok(args),
        })
        .map_or_else(Ok, Err)
}

pub(crate) fn method(obj: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    // Class.method(obj, ...) is obj.method(...)
    if let Obj::Entry(class) = obj
        && let Some(Obj::Expr(e)) = args.pos.first()
        && e.info().area
        && crate::testing::class_by_path(class.target) == Some(e.cls())
        && e.info().own.binary_search(&name).is_ok()
        && !name.starts_with("__")
        && !STATIC.contains(&name)
    {
        let slf = args.pos.remove(0);
        return match method(&slf, name, args) {
            Err(mut args) => {
                args.pos.insert(0, slf);
                Err(args)
            }
            v => v,
        };
    }
    let args = AREAS
        .iter()
        .try_fold(args, |args, a| match (a.method)(obj, name, args) {
            Ok(v) => Err(v),
            Err(args) => Ok(args),
        });
    if args.is_ok() {
        check(obj, name);
    }
    args.map_or_else(Ok, Err)
}

/// The core's answer for `name` would be wrong for a class that has its own:
/// raises `NotPortedYet` if `obj` is an object of an area that does.
fn check(obj: &Obj, name: &str) {
    if let Obj::Expr(e) = obj {
        e.check_own(name);
    }
}

pub(crate) fn call_object(obj: &Obj, args: Args) -> Result<Obj, Args> {
    let args = AREAS
        .iter()
        .try_fold(args, |args, a| match (a.call_object)(obj, args) {
            Ok(v) => Err(v),
            Err(args) => Ok(args),
        });
    if args.is_ok() {
        check(obj, "__call__");
    }
    args.map_or_else(Ok, Err)
}

pub(crate) fn attribute(obj: &Obj, name: &str) -> Option<Obj> {
    let v = AREAS.iter().find_map(|a| (a.attribute)(obj, name));
    if v.is_none() {
        check(obj, name);
    }
    v
}

pub(crate) fn binop(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    let v = AREAS.iter().find_map(|r| (r.binop)(op, a, b));
    if v.is_none() {
        let name = match op {
            Kind::Add => "add",
            Kind::Sub => "sub",
            Kind::Mult => "mul",
            Kind::MatMult => "matmul",
            Kind::Div => "truediv",
            Kind::Mod => "mod",
            Kind::Pow => "pow",
            Kind::FloorDiv => "floordiv",
            Kind::LShift => "lshift",
            Kind::RShift => "rshift",
            Kind::BitOr => "or",
            Kind::BitXor => "xor",
            Kind::BitAnd => "and",
            _ => return None,
        };
        if [a, b].iter().any(|o| in_area(o)) {
            check(a, &format!("__{name}__"));
            check(b, &format!("__r{name}__"));
        }
    }
    v
}

fn in_area(o: &Obj) -> bool {
    matches!(o, Obj::Expr(e) if e.info().area)
}

pub(crate) fn unary(op: Kind, a: &Obj) -> Option<Obj> {
    let v = AREAS.iter().find_map(|r| (r.unary)(op, a));
    if v.is_none() {
        match op {
            Kind::USub => check(a, "__neg__"),
            Kind::UAdd => check(a, "__pos__"),
            Kind::Invert => check(a, "__invert__"),
            _ => {}
        }
    }
    v
}

pub(crate) fn eq(a: &Obj, b: &Obj) -> Option<bool> {
    let v = AREAS.iter().find_map(|r| (r.eq)(a, b));
    if v.is_none() {
        for name in ["__eq__", "_hashable_content"] {
            check(a, name);
            check(b, name);
        }
    }
    v
}

pub(crate) fn subscript(obj: &Obj, index: &Obj) -> Option<Obj> {
    let v = AREAS.iter().find_map(|r| (r.subscript)(obj, index));
    if v.is_none() {
        check(obj, "__getitem__");
    }
    v
}

pub(crate) fn contains(obj: &Obj, item: &Obj) -> Option<bool> {
    let v = AREAS.iter().find_map(|r| (r.contains)(obj, item));
    if v.is_none() {
        check(obj, "__contains__");
    }
    v
}

pub(crate) fn iterate(obj: &Obj) -> Option<Vec<Obj>> {
    let v = AREAS.iter().find_map(|r| (r.iterate)(obj));
    if v.is_none() {
        check(obj, "__iter__");
    }
    v
}
