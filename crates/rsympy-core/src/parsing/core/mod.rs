//! `sympy.core` and its neighbours where they work on Python's own objects:
//! `Factors`, the `Logic` and `FactRules` of the assumptions, mpmath's
//! numbers, `check_assumptions`, ... The hooks are
//! in [`AREA`].

pub(super) mod args;
mod assume;
pub(crate) mod basics;
pub(super) mod classmethods;
mod evalfs;
mod extras;
mod funcs;
pub(crate) mod held;
mod helpers;
pub(crate) mod lra;
mod misc;
pub(super) mod mpctx;
pub(super) mod mpiv;
pub(crate) mod mpnum;
mod ntheory;
mod odd;
pub(super) mod pickle;
pub(crate) mod plain;
pub(crate) mod pyhash;
pub(crate) mod registry;
mod rules;
mod sandbox;
pub(super) mod sieve;
mod small;
pub(super) mod stdlib;
pub(crate) mod views;

use crate::expr::Expr;

use super::areas::Area;
use super::dispatch;
use super::eval::Args;
use super::instance::Instance;
use super::pyobj::Obj;

pub(crate) const AREA: Area = Area {
    call,
    method,
    attribute,
    binop: |op, a, b| {
        mpiv::binop(op, a, b)
            .or_else(|| mpnum::binop(op, a, b))
            .or_else(|| funcs::binop(op, a, b))
            .or_else(|| misc::binop(op, a, b))
            .or_else(|| small::binop(op, a, b))
            .or_else(|| views::binop(a, b))
    },
    unary: |op, a| mpiv::unary(op, a).or_else(|| mpnum::unary(Some(op), a)),
    eq,
    iterate: |o| odd::iterate(o).or_else(|| views::iterate(o)),
    subscript: |o, i| {
        sieve::subscript(o, i)
            .or_else(|| rules::subscript(o, i))
            .or_else(|| odd::subscript(o, i))
            .or_else(|| registry::subscript(o, i))
            .or_else(|| views::subscript(o))
    },
    call_object: registry::call_object,
    contains: |o, x| {
        sieve::contains(o, x)
            .or_else(|| rules::contains(o, x))
            .or_else(|| plain::contains(o, x))
            .or_else(|| views::contains(o, x))
    },
    ..Area::NONE
};

type Call = fn(&str, Args) -> Result<Obj, Args>;
type Method = fn(&Obj, &str, Args) -> Result<Obj, Args>;

fn call(target: &str, args: Args) -> Result<Obj, Args> {
    let parts: [Call; 21] = [
        args::call,
        assume::call,
        basics::call,
        evalfs::call,
        extras::call,
        funcs::call,
        held::call,
        lra::call,
        helpers::call,
        misc::call,
        mpctx::call,
        ntheory::call,
        odd::call,
        pickle::call,
        plain::call,
        registry::call,
        rules::call,
        sandbox::call,
        sieve::call,
        small::call,
        stdlib::call,
    ];
    let mut args = args;
    for part in parts {
        args = match part(target, args) {
            Ok(v) => return Ok(v),
            Err(args) => args,
        };
    }
    Err(args)
}

fn method(o: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    if let Obj::Expr(e) = o
        && e.is_cls(crate::generated::ClassId::Limit)
        && name == "pow_heuristics"
    {
        let [power] = args.bind(["e"], 1);
        let power = super::eval::sympify_expr(&power.expect("required"));
        return Ok(crate::limit::pow_heuristics(e, &power).map_or(Obj::None, Obj::Expr));
    }
    if let Obj::Expr(e) = o
        && classmethods::has_basic_method(e, name)
    {
        args = match classmethods::basic_method(e, name, args) {
            Ok(v) => return Ok(v),
            Err(args) => args,
        };
    }
    let parts: [Method; 16] = [
        assume::method,
        basics::method,
        evalfs::method,
        extras::method,
        funcs::method,
        held::method,
        lra::method,
        misc::method,
        mpctx::method,
        odd::method,
        plain::method,
        registry::method,
        rules::method,
        sieve::method,
        small::method,
        views::method,
    ];
    for part in parts {
        args = match part(o, name, args) {
            Ok(v) => return Ok(v),
            Err(args) => args,
        };
    }
    Err(args)
}

fn attribute(o: &Obj, name: &str) -> Option<Obj> {
    if let Obj::Expr(e) = o
        && name == "is_comparable"
        && !e.is_a(crate::generated::Tag::Expr)
        && e.python().is_none()
    {
        return Some(Obj::Bool(false));
    }
    if let Obj::Expr(e) = o
        && classmethods::has_basic_method(e, name)
    {
        return Some(Obj::Method(std::rc::Rc::new((o.clone(), name.to_string()))));
    }
    mpnum::attribute(o, name)
        .or_else(|| args::attribute(o, name))
        .or_else(|| assume::attribute(o, name))
        .or_else(|| funcs::attribute(o, name))
        .or_else(|| basics::attribute(o, name))
        .or_else(|| extras::attribute(o, name))
        .or_else(|| misc::attribute(o, name))
        .or_else(|| odd::attribute(o, name))
        .or_else(|| stdlib::attribute(o, name))
        .or_else(|| plain::attribute(o, name))
}

fn eq(a: &Obj, b: &Obj) -> Option<bool> {
    mpnum::eq(a, b)
        .or_else(|| args::eq(a, b))
        .or_else(|| small::eq(a, b))
        .or_else(|| misc::eq(a, b))
        .or_else(|| extras::eq(a, b))
        .or_else(|| held::eq(a, b))
        .or_else(|| odd::eq(a, b))
        .or_else(|| views::eq(a, b))
        .or_else(|| lra::eq(a, b))
        .or_else(|| plain::eq(a, b))
}

/// `a < b` and the others, before [`super::eval::order`]'s own rules.
pub(super) fn order(op: crate::relational::CmpOp, a: &Obj, b: &Obj) -> Option<Obj> {
    mpnum::order(op, a, b)
        .or_else(|| funcs::order(op, a, b))
        .or_else(|| misc::order(op, a, b))
        .or_else(|| small::order(op, a, b))
        .or_else(|| views::order(op, a, b))
}

/// The classes of the instances written with `New_` that are known here.
pub(super) fn known(path: &str) -> bool {
    [
        args::CLASSES,
        lra::CLASSES,
        odd::CLASSES,
        plain::CLASSES,
        registry::CLASSES,
        rules::CLASSES,
        sandbox::CLASSES,
        sieve::CLASSES,
        small::CLASSES,
        views::CLASSES,
    ]
    .iter()
    .any(|c| c.contains(&path))
}

/// The classes of the instances known here that derive from `Basic`.
pub(super) fn is_basic(path: &str) -> bool {
    [args::CLASSES, held::CLASSES, plain::BASIC, sandbox::CLASSES]
        .iter()
        .any(|c| c.contains(&path))
}

/// `bool(i)`, for the objects of [`known`] classes.
pub(super) fn truthy(i: &Instance) -> Option<bool> {
    mpnum::truthy(i).or_else(|| known(i.path()).then_some(true))
}

/// `function(*args)`, a SymPy function by its dotted name.
pub(super) fn function(target: &str, args: Vec<Obj>) -> Obj {
    dispatch::call(&dispatch::object(target, false), args, vec![])
}

/// `function(*args, **kwargs)`.
fn function_kw(target: &str, args: Args) -> Obj {
    dispatch::call(&dispatch::object(target, false), args.pos, args.kw)
}

/// `class(*args)`.
fn class(target: &str, args: Vec<Obj>) -> Obj {
    dispatch::call(&dispatch::object(target, true), args, vec![])
}

fn expr(e: Expr) -> Obj {
    Obj::Expr(e)
}

fn int(i: impl Into<rsympy_num::Int>) -> Obj {
    Obj::Int(i.into())
}

fn required(o: Option<Obj>) -> Obj {
    o.expect("a required argument")
}

fn dict(pairs: Vec<(Obj, Obj)>) -> Obj {
    Obj::Dict(std::rc::Rc::new(std::cell::RefCell::new(pairs.into())))
}

/// `collections.defaultdict(factory, pairs)`.
pub(crate) fn defaultdict(factory: &str, pairs: Vec<(Obj, Obj)>) -> Obj {
    Obj::Inst(Instance::new(
        "collections.defaultdict",
        dict(pairs),
        vec![("default_factory", dispatch::object(factory, true))],
    ))
}

fn is_none(o: &Obj) -> bool {
    matches!(o, Obj::None)
}
