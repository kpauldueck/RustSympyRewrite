//! Python operations by name, on [`Obj`]s.
//!
//! The evaluator ([`super::eval`]) runs source text; this is the same
//! machinery for a caller that already has the pieces: the replay of
//! SymPy's own tests (`crates/rsympy/tests/suite.rs`) knows that a test
//! called `sympy.core.function.expand_mul` with these arguments, or
//! `x.as_coeff_Mul()`, or `a + b`. Whatever is not routed raises
//! `NotPortedYet` with the name of what is missing.

use std::collections::HashMap;
use std::sync::{LazyLock, Mutex};

use crate::error::{ErrorKind, not_ported, raise};
use crate::generated::{ClassId as C, Tag};
use crate::series::{sequences, series_class};

use super::ast::Kind;
use super::calls;
use super::eval;
use super::generated_namespace::{BUILTINS, DEFAULT_GLOBALS};
use super::namespace::{NsEntry, NsKind, Truth};
use super::pyobj::Obj;

/// The table entries by what they are (`sympy.core.symbol.Symbol`).
static BY_TARGET: LazyLock<HashMap<&'static str, &'static NsEntry>> = LazyLock::new(|| {
    BUILTINS
        .iter()
        .chain(DEFAULT_GLOBALS)
        .map(|e| (e.target, e))
        .collect()
});

/// Entries made for names outside the tables; one for each name.
static OTHERS: LazyLock<Mutex<HashMap<String, &'static NsEntry>>> = LazyLock::new(Mutex::default);

/// The class or function whose `module.qualname` is `target`. It need not
/// be ported: using it then says so.
pub fn object(target: &str, is_class: bool) -> Obj {
    let known = match target {
        "sympy.S" => super::namespace::default_global("S"),
        "sympy.Q" => super::namespace::default_global("Q"),
        "builtins.NotImplemented" => super::namespace::builtin("NotImplemented"),
        "builtins.Ellipsis" => return Obj::Ellipsis,
        _ => BY_TARGET.get(target).copied(),
    };
    if let Some(e) = known {
        return Obj::from_entry(e);
    }
    let mut others = OTHERS.lock().expect("no panic while it is held");
    if let Some(e) = others.get(target) {
        return Obj::Entry(e);
    }
    let name: &'static str = Box::leak(target.to_string().into_boxed_str());
    let entry: &'static NsEntry = Box::leak(Box::new(NsEntry {
        name: name.rsplit('.').next().expect("a name"),
        kind: if is_class {
            NsKind::Type
        } else if enum_member(name) {
            NsKind::Other
        } else {
            NsKind::Callable
        },
        defined: true,
        callable: true,
        is_symbol: false,
        truthy: Truth::T,
        target: name,
    }));
    others.insert(target.to_string(), entry);
    Obj::Entry(entry)
}

/// `module.Class.MEMBER`: an IntEnum's members are numbers, unlike the
/// functions of a module.
fn enum_member(target: &str) -> bool {
    let mut parts = target.rsplit('.');
    let upper = |s: &str| s.starts_with(|c: char| c.is_ascii_uppercase());
    let member = parts.next().is_some_and(|m| m == m.to_uppercase());
    member && parts.next().is_some_and(upper)
}

/// `f(*args, **kwargs)`.
pub fn call(f: &Obj, args: Vec<Obj>, kwargs: Vec<(String, Obj)>) -> Obj {
    eval::call(f, args, kwargs)
}

/// `obj.name(*args, **kwargs)`.
pub fn method(obj: &Obj, name: &str, args: Vec<Obj>, kwargs: Vec<(String, Obj)>) -> Obj {
    if let Obj::Expr(e) = obj
        && !calls::has_method(name)
    {
        // An attribute that raises does it first; any other is a method
        // without a route.
        calls::check_attribute(e, name);
        not_ported(format!("the method {name}"));
    }
    eval::call(&attribute(obj, name), args, kwargs)
}

/// `obj.name`.
pub fn attribute(obj: &Obj, name: &str) -> Obj {
    eval::getattr(obj, name)
}

/// `obj[index]`.
pub fn subscript(obj: &Obj, index: &Obj) -> Obj {
    eval::subscript(obj, index)
}

/// `a <sign> b`, for the arithmetic and bitwise operators and the
/// comparisons.
pub fn binary(sign: &str, a: &Obj, b: &Obj) -> Obj {
    let op = match sign {
        "+" => Kind::Add,
        "-" => Kind::Sub,
        "*" => Kind::Mult,
        "/" => Kind::Div,
        "%" => Kind::Mod,
        "**" => Kind::Pow,
        "//" => Kind::FloorDiv,
        "@" => Kind::MatMult,
        "<<" => Kind::LShift,
        ">>" => Kind::RShift,
        "|" => Kind::BitOr,
        "^" => Kind::BitXor,
        "&" => Kind::BitAnd,
        _ => {
            let op = match sign {
                "==" => Kind::Eq,
                "!=" => Kind::NotEq,
                "<" => Kind::Lt,
                "<=" => Kind::LtE,
                ">" => Kind::Gt,
                ">=" => Kind::GtE,
                "is" => Kind::Is,
                "is not" => Kind::IsNot,
                "in" => Kind::In,
                "not in" => Kind::NotIn,
                _ => not_ported(format!("the operator {sign}")),
            };
            return eval::compare_op(op, a, b);
        }
    };
    eval::binop(op, a, b)
}

/// `<sign>a`.
pub fn unary(sign: &str, a: &Obj) -> Obj {
    let op = match sign {
        "-" => Kind::USub,
        "+" => Kind::UAdd,
        "~" => Kind::Invert,
        _ => not_ported(format!("the operator {sign}")),
    };
    eval::unary(op, a)
}

/// `next(iterator)` for a generator: `None` at its end.
pub fn next(iterator: &Obj) -> Option<Obj> {
    match iterator {
        Obj::Iter(i) => i.borrow_mut().next(),
        o => not_ported(format!("next of a {}", eval::type_name(o))),
    }
}

/// The first `count` items `for x in obj` gives: a set or a series need not
/// end.
pub fn iterate_some(obj: &Obj, count: usize) -> Vec<Obj> {
    match obj {
        Obj::Expr(e) if e.is_a(Tag::Set) => crate::sets::iter::iter(e)
            .take(count)
            .map(Obj::Expr)
            .collect(),
        Obj::Expr(e) if e.is_a(Tag::SeriesBase) => {
            series_class::terms(e).take(count).map(Obj::Expr).collect()
        }
        obj => iterate(obj),
    }
}

/// `list(obj)`: the items `for x in obj` gives.
pub fn iterate(obj: &Obj) -> Vec<Obj> {
    match obj {
        Obj::Tuple(t) => t.to_vec(),
        Obj::List(l) => l.borrow().clone(),
        Obj::Dict(d) => d.borrow().iter().map(|(k, _)| k.clone()).collect(),
        Obj::Str(s) => s.chars().map(|c| Obj::str(&c.to_string())).collect(),
        Obj::Expr(e) if e.is_cls(C::Tuple) => e.args().iter().cloned().map(Obj::Expr).collect(),
        Obj::Expr(e) if e.is_cls(C::FiniteFourierSeries) => {
            series_class::terms(e).map(Obj::Expr).collect()
        }
        Obj::Expr(e) if e.is_a(Tag::Set) => super::routes_sets::items(e),
        Obj::Expr(e) if e.is_a(Tag::SeriesBase) => {
            not_ported("iterating over a series that never ends")
        }
        Obj::Expr(e) if e.is_a(Tag::SeqBase) => {
            sequences::terms(e).into_iter().map(Obj::Expr).collect()
        }
        Obj::Expr(e) if eval::is_plain(e) => raise(
            ErrorKind::TypeError,
            format!("'{}' object is not iterable", e.class_name()),
        ),
        o => not_ported(format!("iterating over a {}", eval::type_name(o))),
    }
}
