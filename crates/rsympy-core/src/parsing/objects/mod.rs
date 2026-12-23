//! What the objects of [`super::instance`] do: their methods, attributes and
//! operators, and the functions of number theory, combinatorics, `discrete`
//! and `crypto` that take or make them.
//!
//! Each submodule has the classes and functions of one SymPy package. This
//! one finds the submodule by the dotted name of the class or function.

mod codegen;
mod logic;
mod nt;
mod unify;

pub(super) use logic::to_encoded;
pub(super) use nt::{factor_product, visual_factors};

use rsympy_ntheory::{NtError, NtResult};
use rsympy_num::Int;
use std::rc::Rc;

use crate::error::{ErrorKind, not_ported, raise};
use crate::numbers::s;
use crate::relational::CmpOp;

use super::ast::Kind;
use super::eval::{Args, index, type_name};
use super::instance::Instance;
use super::namespace::NsKind;
use super::pyobj::Obj;

/// The classes whose objects are written as `path(*args)`.
pub(super) const PLAIN: &[&str] = &[];

pub(super) const CYCLE: &str = "sympy.combinatorics.permutations.Cycle";

/// The classes with state that the submodules know.
const STATEFUL: &[&str] = &[
    "collections.defaultdict",
    logic::CNF,
    logic::CONTEXT,
    logic::ENCODED_CNF,
    logic::LITERAL,
    logic::PROP_KB,
    codegen::INOUT_ARGUMENT,
    codegen::INPUT_ARGUMENT,
    codegen::OUTPUT_ARGUMENT,
    codegen::RESULT,
    codegen::ROUTINE,
    unify::COMPOUND,
    unify::VARIABLE,
    "sympy.ntheory.ecm.Point",
    "sympy.ntheory.qs.FactorBaseElem",
    "sympy.ntheory.qs.SievePolynomial",
];

/// Those of them that are `Basic`.
const BASIC: &[&str] = &[];

/// Whether objects of this class are modelled.
pub(super) fn known(path: &str) -> bool {
    STATEFUL.contains(&path)
}

pub(super) fn is_basic(path: &str) -> bool {
    PLAIN.contains(&path) || BASIC.contains(&path)
}

/// `sympy.sieve` or `sympy.factor_cache`.
fn global(o: &Obj) -> Option<&'static str> {
    match o {
        Obj::Entry(e) if matches!(e.target, "object:Sieve" | "sympy.sieve") => Some("Sieve"),
        Obj::Entry(e) if matches!(e.target, "object:FactorCache" | "sympy.factor_cache") => {
            Some("FactorCache")
        }
        _ => None,
    }
}

/// Whether the submodules answer for this object.
pub(super) fn involved(o: &Obj) -> bool {
    match o {
        Obj::Inst(_) | Obj::MadeClass(_) => true,
        Obj::Entry(_) => global(o).is_some(),
        _ => false,
    }
}

/// Whether `o` is a class of a submodule, whose functions are called by the
/// name of the class (`Permutation.rmul`).
pub(super) fn has_static(o: &Obj, name: &str) -> bool {
    if matches!(o, Obj::Entry(e) if logic::has_static(e.target, name)) {
        return true;
    }
    matches!(o, Obj::Entry(e) if e.kind == NsKind::Type
        && e.target.starts_with("sympy.combinatorics."))
}

// ---------------------------------------------------------------------------
// helpers of the submodules

fn ok<T>(r: NtResult<T>) -> T {
    r.unwrap_or_else(|e| {
        let kind = match e {
            NtError::Value(_) => ErrorKind::ValueError,
            NtError::ZeroDivision(_) => ErrorKind::ZeroDivisionError,
        };
        raise(kind, e.to_string())
    })
}

fn int(i: impl Into<Int>) -> Obj {
    Obj::Int(i.into())
}

fn ints<T: Into<Int>>(v: impl IntoIterator<Item = T>) -> Vec<Obj> {
    v.into_iter().map(int).collect()
}

fn int_list<T: Into<Int>>(v: impl IntoIterator<Item = T>) -> Obj {
    Obj::list(ints(v))
}

fn dict(pairs: Vec<(Obj, Obj)>) -> Obj {
    Obj::Dict(Rc::new(std::cell::RefCell::new(pairs)))
}

/// The items of a list, tuple, set or other container.
fn items(o: &Obj) -> Vec<Obj> {
    match o {
        Obj::Set(v) | Obj::FrozenSet(v) => v.to_vec(),
        o => super::dispatch::iterate(o),
    }
}

fn is_none(o: &Obj) -> bool {
    matches!(o, Obj::None)
}

fn attribute_error(o: &Obj, name: &str) -> ! {
    raise(
        ErrorKind::AttributeError,
        format!("'{}' object has no attribute '{name}'", type_name(o)),
    )
}

fn value_error(m: impl Into<String>) -> ! {
    raise(ErrorKind::ValueError, m)
}

fn required(o: Option<Obj>) -> Obj {
    o.expect("a required argument")
}

/// A machine integer.
fn small(o: &Obj) -> i64 {
    match index(o).and_then(|i| i.as_i64()) {
        Some(i) => i,
        None => not_ported(format!("a {} of this size as an index", type_name(o))),
    }
}

// ---------------------------------------------------------------------------
// dispatch

/// Calls the function or class `target`; gives the arguments back if no
/// submodule has it.
pub(super) fn call_function(target: &str, args: Args) -> Result<Obj, Args> {
    if target.starts_with("sympy.ntheory.") {
        return nt::call(target, args);
    }
    if let Some(name) = target.strip_prefix("sympy.utilities.codegen.") {
        return codegen::call(name, args);
    }
    logic::call(target, args).or_else(|args| unify::call(target, args))
}

/// `f(*args)` for an object that is called.
pub(super) fn call(f: &Obj, _args: Args) -> Obj {
    not_ported(format!("calling a {}", type_name(f)))
}

pub(super) fn call_method(o: &Obj, name: &str, args: Args) -> Obj {
    let r = match o {
        Obj::Entry(e) if logic::has_static(e.target, name) => {
            return logic::static_method(name, args);
        }
        _ if global(o).is_some() => nt::global_method(global(o).unwrap_or(""), name, args),
        Obj::Inst(i) if i.path().starts_with("sympy.ntheory.") => nt::method(i, name, args),
        Obj::Inst(i) => logic::method(i, name, args),
        _ => None,
    };
    r.unwrap_or_else(|| not_ported(format!("the method {}.{name}", type_name(o))))
}

/// `o.name`; `None` if the general code answers.
pub(super) fn getattr(o: &Obj, name: &str) -> Option<Obj> {
    if !involved(o) && !has_static(o, name) {
        return None;
    }
    if let Obj::Inst(i) = o
        && let Some(v) = i.find(name)
    {
        return Some(v);
    }
    if let Obj::Inst(i) = o
        && let Some(v) = logic::property(i, name).or_else(|| codegen::property(i, name))
    {
        return Some(v);
    }
    not_ported(format!("the attribute {}.{name}", type_name(o)))
}

pub(super) fn subscript(o: &Obj, i: &Obj) -> Obj {
    match global(o) {
        Some("Sieve") => nt::sieve_item(i),
        Some(_) => nt::cache_item(i),
        None => not_ported(format!("indexing a {}", type_name(o))),
    }
}

/// `o[i] = v`, if the object can do it.
pub(super) fn set_subscript(o: &Obj, i: &Obj, v: &Obj) -> bool {
    if global(o) == Some("FactorCache") {
        nt::cache_set(i, v);
        return true;
    }
    false
}

pub(super) fn binop(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    not_ported(format!(
        "{op:?} of a {} and a {}",
        type_name(a),
        type_name(b)
    ))
}

pub(super) fn unary(op: Kind, a: &Obj) -> Obj {
    not_ported(format!("{op:?} of a {}", type_name(a)))
}

pub(super) fn same_object(a: &Rc<Instance>, b: &Rc<Instance>) -> bool {
    Rc::ptr_eq(a, b)
}

pub(super) fn eq(a: &Obj, b: &Obj) -> bool {
    if let (Obj::Inst(x), Obj::Inst(y)) = (a, b) {
        if Rc::ptr_eq(x, y) {
            return true;
        }
        if x.is("sympy.ntheory.ecm.Point") && y.is("sympy.ntheory.ecm.Point") {
            return nt::point_eq(x, y);
        }
        if x.path() == y.path()
            && let Some(same) = logic::eq(x, y).or_else(|| unify::eq(x, y))
        {
            return same;
        }
    }
    not_ported(format!(
        "comparing a {} with a {}",
        type_name(a),
        type_name(b)
    ))
}

pub(super) fn order(op: CmpOp, a: &Obj, b: &Obj) -> Obj {
    not_ported(format!(
        "{op:?} of a {} and a {}",
        type_name(a),
        type_name(b)
    ))
}

pub(super) fn contains(o: &Obj, x: &Obj) -> bool {
    match global(o) {
        Some("Sieve") => nt::sieve_contains(x),
        Some(_) => nt::cache_contains(x),
        None if holds_set(o) => items(o).iter().any(|y| super::eval::py_eq(y, x)),
        None => not_ported(format!("in for a {}", type_name(o))),
    }
}

/// Whether `o` is an object of a subclass of `set`.
fn holds_set(o: &Obj) -> bool {
    matches!(o, Obj::Inst(i) if i.is(logic::CONTEXT))
}

pub(super) fn iterate(o: &Obj) -> Vec<Obj> {
    if let Obj::Inst(i) = o
        && holds_set(o)
    {
        return super::dispatch::iterate(&i.base());
    }
    not_ported(format!("iterating over a {}", type_name(o)))
}

pub(super) fn len(o: &Obj) -> Obj {
    match global(o) {
        Some("FactorCache") => int(crate::ctx::with_nt(|nt| nt.factor_cache.len()) as i64),
        _ => not_ported(format!("len() of a {}", type_name(o))),
    }
}

pub(super) fn truthy(o: &Obj) -> bool {
    match o {
        Obj::Inst(i) if holds_set(o) => return i.base().truthy(),
        // (they have no `__bool__` and no `__len__`)
        Obj::Inst(i)
            if [
                logic::CNF,
                logic::ENCODED_CNF,
                logic::LITERAL,
                logic::PROP_KB,
            ]
            .iter()
            .any(|c| i.is(c)) =>
        {
            return true;
        }
        _ => {}
    }
    not_ported(format!("bool() of a {}", type_name(o)))
}

pub(super) fn py_str(o: &Obj) -> String {
    if let Obj::Inst(i) = o
        && let Some(t) = logic::text(i)
    {
        return t;
    }
    not_ported(format!("str() of a {}", type_name(o)))
}
