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

use super::ast::Kind;
use super::calls;
use super::eval;
use super::generated_namespace::{BUILTINS, DEFAULT_GLOBALS};
use super::namespace::{NsEntry, NsKind, Truth};
use super::pyobj::Obj;
use super::routes_gaps;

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

/// The class `name` (a [`ClassId`](crate::generated::ClassId)'s) that
/// `from sympy import *` does not bring in.
pub(super) fn hidden_class(name: &str) -> Option<Obj> {
    let module = match name {
        "Zero" | "One" | "NegativeOne" | "Half" | "Infinity" | "NegativeInfinity" | "NaN"
        | "ComplexInfinity" | "ImaginaryUnit" | "Exp1" | "Pi" | "EulerGamma" | "Catalan"
        | "GoldenRatio" | "TribonacciConstant" => "sympy.core.numbers",
        "Str" => "sympy.core.symbol",
        "ExprCondPair" => "sympy.functions.elementary.piecewise",
        "IdentityFunction" => "sympy.functions.elementary.miscellaneous",
        "udivisor_sigma" => "sympy.functions.combinatorial.numbers",
        "BooleanTrue" | "BooleanFalse" | "Xnor" | "Exclusive" | "Boolean" => "sympy.logic.boolalg",
        "EmptySet" | "UniversalSet" => "sympy.sets.sets",
        "AccumulationBounds" => "sympy.calculus.accumulationbounds",
        "Naturals"
        | "Naturals0"
        | "Integers"
        | "Rationals"
        | "Reals"
        | "Complexes"
        | "CartesianComplexRegion"
        | "PolarComplexRegion" => "sympy.sets.fancysets",
        "OrdinalZero" | "OrdinalOmega" => "sympy.sets.ordinals",
        "SetExpr" => "sympy.sets.setexpr",
        _ => return None,
    };
    Some(object(&format!("{module}.{name}"), true))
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
    if obj.as_expr().is_none() {
        return eval::call_class_method(obj, name, args, kwargs);
    }
    if let Obj::Expr(e) = obj
        && !calls::has_method(name)
        && !routes_gaps::has_method(e, name)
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

/// `list(obj)`: the items `for x in obj` gives.
pub fn iterate(obj: &Obj) -> Vec<Obj> {
    match obj {
        Obj::Tuple(t) => t.to_vec(),
        Obj::List(l) => l.borrow().clone(),
        Obj::Dict(d) => d.borrow().iter().map(|(k, _)| k.clone()).collect(),
        Obj::Str(s) => s.chars().map(|c| Obj::str(&c.to_string())).collect(),
        Obj::Set(v) => v.to_vec(),
        Obj::Expr(e) if !eval::is_plain(e) => match routes_gaps::iterate(e, usize::MAX) {
            Some((v, _)) => v,
            None => not_ported(format!("iterating over a {}", e.class_name())),
        },
        Obj::Expr(e) if eval::is_plain(e) => raise(
            ErrorKind::TypeError,
            format!("'{}' object is not iterable", e.class_name()),
        ),
        o => not_ported(format!("iterating over a {}", eval::type_name(o))),
    }
}

/// The first items of `for x in obj`, at most `limit`, and whether there
/// are no more.
pub fn iterate_some(obj: &Obj, limit: usize) -> (Vec<Obj>, bool) {
    if let Obj::Expr(e) = obj
        && !eval::is_plain(e)
        && let Some(v) = routes_gaps::iterate(e, limit)
    {
        return v;
    }
    (iterate(obj), true)
}
