//! Python operations by name, on [`Obj`]s.
//!
//! The evaluator ([`super::eval`]) runs source text; this is the same
//! machinery for a caller that already has the pieces: the replay of
//! SymPy's own tests (`crates/rsympy/tests/suite.rs`) knows that a test
//! called `sympy.core.function.expand_mul` with these arguments, or
//! `x.as_coeff_Mul()`, or `a + b`. Whatever is not routed raises
//! `NotPortedYet` with the name of what is missing.

use std::sync::{LazyLock, Mutex};

use crate::error::{ErrorKind, catch_kind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::{Hints, eval_rewrite_as_of};
use crate::generated::{ClassId as C, Tag};
use crate::long_sum::Terms;
use crate::series::{sequences, series_class};

use super::areas;
use super::ast::Kind;
use super::calls;
use super::eval;
use super::generated_namespace::{BUILTINS, DEFAULT_GLOBALS};
use super::matobj;
use super::namespace::{NsEntry, NsKind, Truth};
use super::objects;
use super::pyobj::Obj;
use super::routes_gaps;
use crate::expr::NameMap;
use crate::places::{Places, places};
use rsympy_poly::Order;

/// The table entries by what they are (`sympy.core.symbol.Symbol`).
fn by_target(target: &str) -> Option<&'static NsEntry> {
    static PLACES: Places<4096> =
        places!(4096; i < BUILTINS.len() + DEFAULT_GLOBALS.len() => entry(i).target);
    PLACES.find(target, |i| entry(i).target).map(entry)
}

const fn entry(i: usize) -> &'static NsEntry {
    match i.checked_sub(BUILTINS.len()) {
        None => &BUILTINS[i],
        Some(i) => &DEFAULT_GLOBALS[i],
    }
}

/// Entries made for names outside the tables; one for each name.
static OTHERS: LazyLock<Mutex<NameMap<String, &'static NsEntry>>> = LazyLock::new(Mutex::default);

/// The class or function whose `module.qualname` is `target`. It need not
/// be ported: using it then says so. What rsympy knows to be a class is one
/// whatever `is_class` says, as the first caller makes the entry for all.
pub fn object(target: &str, is_class: bool) -> Obj {
    let known = match target {
        "sympy.S" => super::namespace::default_global("S"),
        "sympy.Q" => super::namespace::default_global("Q"),
        "builtins.NotImplemented" => super::namespace::builtin("NotImplemented"),
        "builtins.Ellipsis" => return Obj::Ellipsis,
        "sympy.assumptions.assume.global_assumptions" => {
            return super::objects::global_context();
        }
        "sympy.lex" | "sympy.grlex" | "sympy.grevlex" | "sympy.ilex" | "sympy.igrlex"
        | "sympy.igrevlex" => return Obj::Order(Order::from_name(&target[6..])),
        "sympy.parsing.sympy_parser.standard_transformations" => {
            return super::pyfunc::named(&super::STANDARD_TRANSFORMATIONS);
        }
        _ => by_target(target),
    };
    if let Some(e) = known {
        return Obj::from_entry(e);
    }
    if let Some(o) = super::core::stdlib::module(target) {
        return o;
    }
    if let Some(o) = crate::physics::units::module_object(target) {
        return o;
    }
    if let Some(o) = crate::kind::Kind::quantum(target) {
        return o;
    }
    if let Some(o) = super::objects::solid(target) {
        return o;
    }
    let mut others = OTHERS.lock().expect("no panic while it is held");
    if let Some(e) = others.get(target) {
        return Obj::Entry(e);
    }
    let name: &'static str = Box::leak(target.to_string().into_boxed_str());
    let module = super::lambdify::is_module(name);
    let entry: &'static NsEntry = Box::leak(Box::new(NsEntry {
        name: name.rsplit('.').next().expect("a name"),
        kind: if module || enum_member(name) {
            NsKind::Other
        } else if is_class
            || crate::testing::class_by_path(name).is_some()
            || super::instance::class_row(name).is_some()
            || super::members::is_class(name)
        {
            NsKind::Type
        } else {
            NsKind::Callable
        },
        defined: !module,
        callable: !module,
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
        "Probability" | "Expectation" | "Variance" | "Covariance" | "Moment" | "CentralMoment" => {
            "sympy.stats.symbolic_probability"
        }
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
        "ArraySymbol"
        | "ArrayElement"
        | "ZeroArray"
        | "OneArray"
        | "ArrayTensorProduct"
        | "ArrayAdd"
        | "PermuteDims"
        | "ArrayDiagonal"
        | "ArrayElementwiseApplyFunc"
        | "ArrayContraction"
        | "Reshape" => "sympy.tensor.array.expressions.array_expressions",
        "ArrayComprehension" => "sympy.tensor.array.array_comprehension",
        "ArrayDerivative" => "sympy.tensor.array.array_derivatives",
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
    if name == "__hash__" && args.is_empty() && matches!(obj, Obj::Expr(_)) {
        return eval::call(&object("builtins.hash", false), vec![obj.clone()], vec![]);
    }
    if let Obj::Entry(e) = obj
        && name == "mro"
        && args.is_empty()
        && let Some(v) = super::members::line_of(e.target, name)
    {
        return v;
    }
    if matches!(obj, Obj::Printer(_)) || super::members::embedded(obj, name).is_some() {
        return eval::call(&eval::getattr(obj, name), args, kwargs);
    }
    let (args, kwargs) = {
        let args = eval::Args {
            name: name.to_string(),
            pos: args,
            kw: kwargs,
        };
        super::signatures::check_method(obj, name, &args);
        match areas::method(obj, name, args) {
            Ok(v) => return v,
            Err(args) => (args.pos, args.kw),
        }
    };
    if let (Obj::SubsSet(s), "keys" | "values", [], []) = (obj, name, &*args, &*kwargs) {
        // (views, as those of any other dict)
        let own = |e: &crate::expr::Expr| Obj::Expr(e.clone());
        return Obj::list(match name {
            "keys" => s.vars.keys().map(own).collect(),
            _ => s.vars.values().map(own).collect(),
        });
    }
    if matobj::is_matrix(obj)
        || matches!(obj, Obj::Entry(e) if matobj::matrix_class(e.target).is_some()
            || matobj::is_base_method(e.target, name))
    {
        return matobj::method(obj, name, args, kwargs);
    }
    if objects::involved(obj) || objects::has_static(obj, name) {
        let method = Obj::Method(std::rc::Rc::new((obj.clone(), name.to_string())));
        return eval::call(&method, args, kwargs);
    }
    if super::polyobj::is_ours(obj) || super::routes_polys::is_class(obj) {
        let args = eval::Args {
            name: name.to_string(),
            pos: args,
            kw: kwargs,
        };
        return super::routes_polys::call_method(obj, name, args);
    }
    if obj.as_expr().is_none() {
        return eval::call_class_method(obj, name, args, kwargs);
    }
    let args = eval::Args {
        name: name.to_string(),
        pos: args,
        kw: kwargs,
    };
    if let Obj::Expr(e) = obj
        && !calls::has_method(name)
        && !routes_gaps::has_method(e, name)
        && !super::routes_matrices::attribute(e, name).is_some_and(|o| matches!(o, Obj::Method(_)))
    {
        // An attribute that raises does it first; any other is a method
        // without a route.
        calls::check_attribute(e, name);
        if let Some(rule) = name.strip_prefix("_eval_rewrite_as_")
            && args.kw.is_empty()
        {
            let pos: Vec<Expr> = args.pos.iter().map(eval::sympify_expr).collect();
            if let Some(answer) = eval_rewrite_as_of(e, rule, &pos, &Hints::default()) {
                return answer.map_or(Obj::None, Obj::Expr);
            }
        }
        not_ported(format!("the method {name}"));
    }
    eval::call(&attribute(obj, name), args.pos, args.kw)
}

/// `obj.name`.
pub fn attribute(obj: &Obj, name: &str) -> Obj {
    eval::getattr(obj, name)
}

/// `obj[index]`.
pub fn subscript(obj: &Obj, index: &Obj) -> Obj {
    eval::subscript(obj, index)
}

/// `obj` after `obj[index] = value`, or `del obj[index]` without a value, for
/// the objects that cannot change here: the elements of a ring.
pub fn with_item(obj: &Obj, index: &Obj, value: Option<&Obj>) -> Option<Obj> {
    super::routes_polyrings::with_item(obj, index, value)
}

/// `obj[index] = value`.
pub fn set_subscript(obj: &Obj, index: &Obj, value: &Obj) -> Obj {
    let own = |name, args| super::pyrun::classes::special(obj, name, args);
    if own("__setitem__", vec![index.clone(), value.clone()]).is_some() {
        // (done)
    } else if let Obj::Array(a) = obj {
        // (the value may be the array itself)
        let mut new = a.borrow().clone();
        new.setitem(index, value);
        *a.borrow_mut() = new;
    } else if obj.as_expr().is_some_and(crate::tensor::is_array) {
        eval::type_error("immutable N-dim array");
    } else if let Obj::Dict(d) = obj {
        super::protocol::dict_set(d, index, value.clone());
    } else if matobj::is_matrix(obj) {
        matobj::set_item(obj, index, value);
    } else if super::routes_roots::set_subscript(obj, index, value) {
        // (done)
    } else if let Obj::Py(o) = obj {
        o.set_item(index, value);
    } else if matches!(obj, Obj::Expr(e) if e.is_cls(C::Dict)) {
        raise(ErrorKind::NotImplementedError, "SymPy Dicts are Immutable");
    } else if !objects::set_subscript(obj, index, value) {
        not_ported(format!("item assignment to a {}", eval::type_name(obj)));
    }
    Obj::None
}

/// `sum(items, start)`. From Python 3.12 on the rounding errors of a sum of
/// floats are collected and added at the end.
pub fn sum(items: impl IntoIterator<Item = Obj>, start: Obj) -> Obj {
    let mut total = start;
    let mut items = items.into_iter().peekable();
    // the plain terms at the front, together
    let mut terms = Terms::default();
    let first = match &total {
        Obj::Int(n) => Some(Expr::integer(n.clone())),
        _ => None,
    };
    if let Some(first) = first
        && crate::ctx::evaluate()
    {
        let mut take = |o: &Obj| {
            let Obj::Expr(e) = o else { return false };
            super::shortcuts::is_plain(o)
                && (!terms.is_empty() || terms.take(&first))
                && terms.take(e)
        };
        while items.next_if(&mut take).is_some() {}
    }
    if terms.len() > 1 {
        total = Obj::Expr(terms.sum());
    }
    while let Some(x) = items.next() {
        if let (Obj::Int(_) | Obj::Bool(_), Obj::Float(_)) = (&total, &x) {
            // (the ints before the first float)
            total = binary("+", &total, &x);
        } else if let (Obj::Float(hi), Obj::Float(_)) = (&total, &x) {
            let (mut hi, mut lo) = (*hi, 0.0);
            let mut next = Some(x);
            while let Some(x) = next.take() {
                match x {
                    Obj::Float(x) => {
                        let t = hi + x;
                        lo += if f64::abs(hi) >= x.abs() {
                            (hi - t) + x
                        } else {
                            (x - t) + hi
                        };
                        hi = t;
                    }
                    Obj::Int(i) if i.as_i64().is_some() => {
                        hi += i.as_i64().expect("a small int") as f64;
                    }
                    x => {
                        next = Some(x);
                        break;
                    }
                }
                next = items.next();
            }
            total = Obj::Float(if lo != 0.0 && lo.is_finite() {
                hi + lo
            } else {
                hi
            });
            if let Some(x) = next {
                total = binary("+", &total, &x);
            }
        } else {
            total = binary("+", &total, &x);
        }
    }
    total
}

/// `a <sign> b`, for the arithmetic and bitwise operators and the
/// comparisons.
pub fn binary(sign: &str, a: &Obj, b: &Obj) -> Obj {
    if let ("+=", Obj::List(l)) = (sign, a) {
        // in place
        let items = iterate(b);
        l.borrow_mut().extend(items);
        return a.clone();
    }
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
        Obj::Iter(i) => i.next(),
        o => not_ported(format!("next of a {}", eval::type_name(o))),
    }
}

/// `list(obj)`: the items `for x in obj` gives.
pub fn iterate(obj: &Obj) -> Vec<Obj> {
    match obj {
        Obj::Tuple(t) => return t.to_vec(),
        Obj::List(l) => return l.borrow().clone(),
        _ => {}
    }
    if let Some(v) = areas::iterate(obj) {
        return v;
    }
    if objects::involved(obj) {
        return objects::iterate(obj);
    }
    if let Some(m) = matobj::matrix(obj) {
        return m.flat().into_iter().map(Obj::Expr).collect();
    }
    match obj {
        o if super::polyobj::is_ours(o) => super::polyobj::iterate(o),
        Obj::Dict(d) => d.borrow().iter().map(|(k, _)| k.clone()).collect(),
        Obj::PyRange(a, b, c) => {
            eval::room_for(eval::py_range_len(obj));
            super::pyobj::py_range(*a, *b, *c)
                .map(|i| Obj::Int(i.into()))
                .collect()
        }
        Obj::Set(v) | Obj::FrozenSet(v) => set_order(&v.to_vec()),
        Obj::Iter(_) => match iterate_some(obj, ENDLESS) {
            (v, true) => v,
            _ => not_ported("listing the items of a long generator"),
        },
        Obj::Bytes(b) => b.iter().map(|b| Obj::Int(i64::from(*b).into())).collect(),
        Obj::Str(s) => s.chars().map(|c| Obj::str(&c.to_string())).collect(),
        // (the sequence protocol: __getitem__ until it raises IndexError)
        Obj::Expr(e) if crate::matrices::operators::is_symbolic(e) => {
            let mut v = Vec::new();
            loop {
                let next = catch_kind(ErrorKind::IndexError, || {
                    super::routes_matrices::subscript(e, &Obj::Int((v.len() as i64).into()))
                });
                match next {
                    Some(o) => v.push(o),
                    None => return v,
                }
            }
        }
        Obj::Expr(e) if e.is_cls(C::FiniteFourierSeries) => {
            series_class::terms(e).map(Obj::Expr).collect()
        }
        Obj::Expr(e) if e.is_a(Tag::Set) => super::routes_sets::items(e),
        Obj::Expr(e) if e.is_a(Tag::SeriesBase) => {
            if series_class::length(e).is_cls(C::Infinity) {
                not_ported("iterating over a series that never ends");
            }
            series_class::terms(e).map(Obj::Expr).collect()
        }
        Obj::Expr(e) if e.is_a(Tag::SeqBase) => {
            sequences::terms(e).into_iter().map(Obj::Expr).collect()
        }
        Obj::Expr(e) if !eval::is_plain(e) => routes_gaps::iterate(e)
            .unwrap_or_else(|| not_ported(format!("iterating over a {}", e.class_name()))),
        Obj::Expr(e) if eval::is_plain(e) => raise(
            ErrorKind::TypeError,
            format!("'{}' object is not iterable", e.class_name()),
        ),
        // (Python iterates over K[0], K[1], ...: K[0] is a polynomial ring)
        Obj::Domain(_) => raise(
            ErrorKind::GeneratorsError,
            "expected a string, Symbol or expression or a non-empty sequence of strings, \
             Symbols or expressions",
        ),
        Obj::Int(_) | Obj::Bool(_) | Obj::Float(_) | Obj::Complex(..) | Obj::None => raise(
            ErrorKind::TypeError,
            format!("'{}' object is not iterable", eval::type_name(obj)),
        ),
        o => not_ported(format!("iterating over a {}", eval::type_name(o))),
    }
}

/// So many items that Python would hardly get to the end either.
const ENDLESS: usize = 2_000_000;

/// `hash(o)`, if it is the same in every process.
fn fixed_hash(o: &Obj) -> Option<u64> {
    match o {
        Obj::Int(i) => Some(crate::py::py_int_hash(i)),
        Obj::Tuple(v) => {
            let items: Option<Vec<u64>> = v.iter().map(fixed_hash).collect();
            Some(crate::py::py_tuple_hash(&items?))
        }
        Obj::Expr(e) => crate::py::py_expr_hash(e),
        _ => None,
    }
}

/// The items of a set in an order that Python may have: CPython's for a set
/// of ints or of tuples of them; of all others the order depends on the
/// hashes of strings, which are others in each process.
fn set_order(items: &[Obj]) -> Vec<Obj> {
    known_set_order(items).unwrap_or_else(|| items.to_vec())
}

/// The same, if the hashes of the items are known.
pub(super) fn known_set_order(items: &[Obj]) -> Option<Vec<Obj>> {
    let int = |o: &Obj| match o {
        Obj::Int(i) => Some(i.clone()),
        Obj::Expr(e) if e.is_Integer() => Some(e.p()),
        _ => None,
    };
    let Some(ints) = items.iter().map(int).collect::<Option<Vec<_>>>() else {
        let hashes: Option<Vec<u64>> = items.iter().map(fixed_hash).collect();
        let order = hashes.and_then(|h| crate::py::py_set_order(&h))?;
        return Some(order.into_iter().map(|i| items[i].clone()).collect());
    };
    let set: crate::py::PyIntSet = ints.iter().cloned().collect();
    // (of equal ones, the first)
    let mut at = std::collections::HashMap::with_capacity(ints.len());
    for (i, n) in ints.iter().enumerate() {
        at.entry(n).or_insert(i);
    }
    Some(set.iter().map(|n| items[at[n]].clone()).collect())
}

/// The first items of `for x in obj`, at most `limit`, and whether there
/// are no more.
pub fn iterate_some(obj: &Obj, limit: usize) -> (Vec<Obj>, bool) {
    let some = |items: &mut dyn Iterator<Item = Obj>| {
        let v: Vec<Obj> = items.take(limit).collect();
        let done = v.len() < limit;
        (v, done)
    };
    match obj {
        Obj::Expr(e) if e.is_a(Tag::Set) => return some(&mut super::routes_sets::iterate(e)),
        Obj::Expr(e) if e.is_a(Tag::SeriesBase) => {
            return some(&mut series_class::terms(e).map(Obj::Expr));
        }
        _ => {}
    }
    if let Obj::Iter(it) = obj {
        // (it may not end)
        let v: Vec<Obj> = (0..limit).map_while(|_| it.next()).collect();
        let done = v.len() < limit;
        return (v, done);
    }
    (iterate(obj), true)
}
