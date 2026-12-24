//! Predicates that Python code defines: objects of classes derived from
//! `Predicate` and `BinaryRelation`, and what code adds to `Q`.
//!
//! In an expression such an object is a node of `UndefinedPredicate` that
//! names it (see [`super::nodes`]); `crate::assumptions` asks here for what
//! depends on its class.

use std::cell::RefCell;
use std::rc::Rc;

use crate::error::{ErrorKind, catch_kind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::parsing::dispatch;
use crate::parsing::eval::{self, Args};
use crate::parsing::pyobj::Obj;

use super::classes::{self, PyClass};
use super::{derived, nodes};

pub(super) const PREDICATE: &str = "sympy.assumptions.assume.Predicate";
pub(super) const RELATION: &str = "sympy.assumptions.relation.binrel.BinaryRelation";

/// What `BinaryRelation` adds to `Predicate`.
pub(super) const RELATION_ADDS: [&str; 5] = [
    "_compare_reflexive",
    "is_reflexive",
    "is_symmetric",
    "negated",
    "reversed",
];

thread_local! {
    /// The attributes that code gave to `Q`.
    static ADDED: RefCell<Vec<(String, Obj)>> = const { RefCell::new(Vec::new()) };
}

pub(super) fn forget() {
    let added = ADDED.with(|t| std::mem::take(&mut *t.borrow_mut()));
    drop(added);
}

/// `Q.name`, if code has set it.
pub(in crate::parsing) fn q_attribute(name: &str) -> Option<Obj> {
    ADDED.with(|t| {
        let t = t.borrow();
        t.iter().find(|(n, _)| n == name).map(|(_, v)| v.clone())
    })
}

/// `Q.name = v`.
pub(super) fn set_q_attribute(name: &str, v: Obj) {
    if crate::assumptions::q_attribute(name).is_some() {
        raise(
            ErrorKind::AttributeError,
            format!("property '{name}' of 'AssumptionKeys' object has no setter"),
        );
    }
    if name.starts_with("__") {
        not_ported(format!("setting Q.{name}"));
    }
    ADDED.with(|t| {
        let mut t = t.borrow_mut();
        t.retain(|(n, _)| n != name);
        t.push((name.to_string(), v));
    });
}

/// Whether `c` derives from `Predicate`.
pub(super) fn is_predicate(c: &Rc<PyClass>) -> bool {
    matches!(derived::base(c), Some(PREDICATE | RELATION))
}

/// The Python object of the predicate and its class.
fn of_node(p: &Expr) -> Option<(Obj, Rc<PyClass>)> {
    let o = nodes::object(p)?;
    let c = classes::class_of(&o)?;
    Some((o, c))
}

fn known(p: &Expr) -> (Obj, Rc<PyClass>) {
    of_node(p).expect("a predicate of Python code")
}

/// Whether the predicate of Python code is a `BinaryRelation`.
pub(crate) fn is_relation(p: &Expr) -> bool {
    of_node(p).is_some_and(|(_, c)| derived::base(&c) == Some(RELATION))
}

/// `p.name`.
pub(crate) fn name(p: &Expr) -> String {
    let (o, c) = known(p);
    match own_value(&o, &c, "name") {
        Some(Obj::Str(name)) => name.to_string(),
        Some(_) => not_ported("a predicate whose name is no str"),
        None => c.name.clone(),
    }
}

/// `o.name`, unless it is the one of SymPy's class.
fn own_value(o: &Obj, c: &Rc<PyClass>, name: &str) -> Option<Obj> {
    let set = matches!(o, Obj::Inst(i) if i.find(name).is_some());
    (set || classes::own_attribute(c, name).is_some())
        .then(|| classes::attribute(o, name))
        .flatten()
}

fn flag(o: &Obj, c: &Rc<PyClass>, name: &str) -> Option<bool> {
    match own_value(o, c, name) {
        None | Some(Obj::None) => None,
        Some(v) => Some(v.truthy()),
    }
}

/// `p.reversed` of a relation; `None` for Python's.
pub(crate) fn reversed(p: &Expr) -> Option<Expr> {
    let (o, c) = known(p);
    match own_value(&o, &c, "reversed") {
        Some(Obj::None) => None,
        Some(v) => Some(eval::sympify_expr(&v)),
        None => (flag(&o, &c, "is_symmetric") == Some(true)).then(|| p.clone()),
    }
}

/// `p.negated` of a relation; `None` for Python's.
pub(crate) fn negated(p: &Expr) -> Option<Expr> {
    let (o, c) = known(p);
    match own_value(&o, &c, "negated") {
        None | Some(Obj::None) => None,
        Some(v) => Some(eval::sympify_expr(&v)),
    }
}

/// `p.eval(args, assumptions)`.
pub(crate) fn evaluate(p: &Expr, args: &[Expr], assumptions: &Expr) -> Option<bool> {
    let (o, c) = known(p);
    let result = |v: Obj| (!matches!(v, Obj::None)).then(|| v.truthy());
    let args: Vec<Obj> = args.iter().cloned().map(Obj::Expr).collect();
    let given = Obj::Expr(assumptions.clone());
    if classes::own_attribute(&c, "eval").is_some() {
        let args = vec![Obj::tuple(args), given];
        return result(dispatch::method(&o, "eval", args, vec![]));
    }
    let handler = eval::getattr(&o, "handler");
    let ask = |args: &[Obj]| {
        let kw = vec![("assumptions".to_string(), given.clone())];
        eval::call(&handler, args.to_vec(), kw)
    };
    if derived::base(&c) != Some(RELATION) {
        return catch_kind(ErrorKind::NotImplementedError, || ask(&args)).and_then(result);
    }
    let [a, b] = args.as_slice() else {
        raise(ErrorKind::ValueError, "not enough values to unpack");
    };
    if classes::own_attribute(&c, "_compare_reflexive").is_some() {
        not_ported("a relation with its own _compare_reflexive");
    }
    // quick exit for structurally same arguments
    let reflexive = flag(&o, &c, "is_reflexive");
    let is_nan = |o: &Obj| o.as_expr().is_some_and(|e| e.is_cls(C::NaN));
    if !is_nan(a) && !is_nan(b) && reflexive.is_some() && eval::py_eq(a, b) {
        return reflexive;
    }
    let found = result(ask(&args));
    if found.is_some() || reflexive != Some(true) {
        return found;
    }
    // check reversed order if the relation is reflexive
    let type_of = |o: &Obj| eval::call_global("type", vec![o.clone()], vec![]);
    let types = vec![type_of(a), type_of(b)];
    let back = types.iter().rev().cloned().collect();
    let [one, other] = [types, back].map(|t| dispatch::method(&handler, "dispatch", t, vec![]));
    match eval::py_eq(&one, &other) {
        true => None,
        false => result(ask(&[b.clone(), a.clone()])),
    }
}

/// `o(*args)` for a predicate `o` whose class has no `__call__` of its own.
pub(super) fn call(o: &Obj, args: Args) -> Expr {
    let p = nodes::node(o).expect("a predicate is a node");
    args.no_more_keywords();
    crate::assumptions::apply(&p, args.sympify_strict())
}

/// The attributes of a class derived from `Predicate`, or of its objects,
/// that `Predicate` gives them.
pub(super) fn attribute(c: &Rc<PyClass>, o: Option<&Obj>, name: &str) -> Option<Obj> {
    let relation = || derived::base(c) == Some(RELATION);
    Some(match (name, o) {
        ("handler", _) => derived::handler(c),
        ("register", _) => {
            let handler = match classes::own_attribute(c, "handler") {
                Some(h) => h,
                None => derived::handler(c),
            };
            if matches!(handler, Obj::None) {
                raise(
                    ErrorKind::TypeError,
                    format!("{} cannot be dispatched.", c.name),
                );
            }
            Obj::Method(Rc::new((handler, name.to_string())))
        }
        ("name", Some(_)) => Obj::str(&c.name),
        ("is_reflexive" | "is_symmetric", _) if relation() => Obj::None,
        ("reversed" | "negated", Some(o)) if relation() => {
            let p = nodes::node(o)?;
            let found = match name {
                "reversed" => reversed(&p),
                _ => negated(&p),
            };
            found.map_or(Obj::None, |_| o.clone())
        }
        _ => return None,
    })
}
