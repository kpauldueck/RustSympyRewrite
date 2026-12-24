//! `sympy.core` and its neighbours where they work on Python's own objects:
//! `Factors`, the `Logic` and `FactRules` of the assumptions, mpmath's
//! numbers, the counting functions, `check_assumptions`, ... The hooks are
//! in [`AREA`].

pub(super) mod args;
mod assume;
pub(crate) mod basics;
mod counting;
mod evalfs;
mod extras;
mod funcs;
mod iters;
pub(crate) mod lra;
mod misc;
pub(crate) mod mpnum;
mod ntheory;
mod odd;
pub(crate) mod puiseux;
mod pyhash;
pub(crate) mod registry;
mod rules;
mod sandbox;
mod sieve;
mod small;
mod textplot;
pub(crate) mod views;

use crate::expr::Expr;

use super::areas::Area;
use super::dispatch;
use super::eval::Args;
use super::instance::Instance;
use super::pyobj::Obj;

const VECTORIZE: &str = "sympy.core.multidimensional.vectorize";

pub(crate) const AREA: Area = Area {
    call,
    method,
    attribute,
    binop: |op, a, b| {
        mpnum::binop(op, a, b)
            .or_else(|| puiseux::binop(op, a, b))
            .or_else(|| funcs::binop(op, a, b))
            .or_else(|| misc::binop(op, a, b))
            .or_else(|| small::binop(op, a, b))
            .or_else(|| views::binop(a, b))
    },
    unary: |op, a| mpnum::unary(Some(op), a).or_else(|| puiseux::unary(op, a)),
    eq,
    iterate: |o| {
        odd::iterate(o)
            .or_else(|| puiseux::iterate(o))
            .or_else(|| views::iterate(o))
    },
    len: puiseux::len,
    call_object: puiseux::call_object,
    subscript: |o, i| {
        sieve::subscript(o, i)
            .or_else(|| rules::subscript(o, i))
            .or_else(|| odd::subscript(o, i))
            .or_else(|| puiseux::subscript(o, i))
            .or_else(|| registry::subscript(o, i))
    },
    contains: |o, x| sieve::contains(o, x).or_else(|| rules::contains(o, x)),
    ..Area::NONE
};

type Call = fn(&str, Args) -> Result<Obj, Args>;
type Method = fn(&Obj, &str, Args) -> Result<Obj, Args>;

fn call(target: &str, args: Args) -> Result<Obj, Args> {
    let parts: [Call; 18] = [
        args::call,
        assume::call,
        basics::call,
        counting::call,
        evalfs::call,
        extras::call,
        funcs::call,
        iters::call,
        misc::call,
        ntheory::call,
        odd::call,
        puiseux::call,
        registry::call,
        rules::call,
        sandbox::call,
        sieve::call,
        small::call,
        textplot::call,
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

fn method(o: &Obj, name: &str, args: Args) -> Result<Obj, Args> {
    let parts: [Method; 16] = [
        assume::method,
        basics::method,
        counting::method,
        evalfs::method,
        extras::method,
        funcs::method,
        lra::method,
        misc::method,
        odd::method,
        puiseux::method,
        registry::method,
        rules::method,
        sandbox::method,
        sieve::method,
        small::method,
        views::method,
    ];
    let mut args = args;
    for part in parts {
        args = match part(o, name, args) {
            Ok(v) => return Ok(v),
            Err(args) => args,
        };
    }
    Err(args)
}

fn attribute(o: &Obj, name: &str) -> Option<Obj> {
    mpnum::attribute(o, name)
        .or_else(|| args::attribute(o, name))
        .or_else(|| assume::attribute(o, name))
        .or_else(|| funcs::attribute(o, name))
        .or_else(|| basics::attribute(o, name))
        .or_else(|| extras::attribute(o, name))
        .or_else(|| misc::attribute(o, name))
        .or_else(|| odd::attribute(o, name))
        .or_else(|| puiseux::attribute(o, name))
}

fn eq(a: &Obj, b: &Obj) -> Option<bool> {
    mpnum::eq(a, b)
        .or_else(|| args::eq(a, b))
        .or_else(|| small::eq(a, b))
        .or_else(|| misc::eq(a, b))
        .or_else(|| extras::eq(a, b))
        .or_else(|| odd::eq(a, b))
        .or_else(|| puiseux::eq(a, b))
        .or_else(|| views::eq(a, b))
        .or_else(|| lra::eq(a, b))
}

/// `a < b` and the others, before [`super::eval::order`]'s own rules.
pub(super) fn order(op: crate::relational::CmpOp, a: &Obj, b: &Obj) -> Option<Obj> {
    mpnum::order(op, a, b)
        .or_else(|| funcs::order(op, a, b))
        .or_else(|| misc::order(op, a, b))
        .or_else(|| small::order(op, a, b))
}

/// The classes of the instances written with `New_` that are known here.
pub(super) fn known(path: &str) -> bool {
    [
        args::CLASSES,
        lra::CLASSES,
        iters::CLASSES,
        odd::CLASSES,
        puiseux::CLASSES,
        registry::CLASSES,
        rules::CLASSES,
        sandbox::CLASSES,
        sieve::CLASSES,
        small::CLASSES,
        views::CLASSES,
        &[VECTORIZE],
    ]
    .iter()
    .any(|c| c.contains(&path))
}

/// The classes of the instances known here that derive from `Basic`.
pub(super) fn is_basic(path: &str) -> bool {
    args::CLASSES.contains(&path) || sandbox::CLASSES.contains(&path)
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
    Obj::Dict(std::rc::Rc::new(std::cell::RefCell::new(pairs)))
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
