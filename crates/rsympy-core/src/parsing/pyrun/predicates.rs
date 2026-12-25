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
use crate::generated::{ClassId as C, Tag};
use crate::parsing::dispatch;
use crate::parsing::eval::{self, Args, type_error};
use crate::parsing::pyobj::Obj;

use super::classes::{self, PyClass};
use super::{Native, PyObj, derived, library, nodes};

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

thread_local! {
    /// The handlers of the predicates that `register_handler` made: the name
    /// of each and its classes.
    static HANDLERS: RefCell<Vec<(String, Vec<Obj>)>> = const { RefCell::new(Vec::new()) };
    /// The names of such predicates whose classes are forgotten, for good.
    static STALE: RefCell<Vec<String>> = const { RefCell::new(Vec::new()) };
    /// What `Q.name.register(*types)` added to predicates of SymPy's own: the
    /// predicate, the types and the function.
    static CASES: RefCell<Vec<(Expr, Vec<Obj>, Obj)>> = const { RefCell::new(Vec::new()) };
}

/// As in a new process.
pub(super) fn reset() {
    forget();
    drop(HANDLERS.take());
    drop(CASES.take());
}

/// Whether `register_handler` made this predicate, and its classes are gone.
pub(in crate::parsing) fn is_stale(name: &str) -> bool {
    STALE.with(|t| t.borrow().iter().any(|n| n == name))
}

/// `del Q.name`.
pub(super) fn delete_q_attribute(name: &str) {
    let found = ADDED.with(|t| {
        let mut t = t.borrow_mut();
        let at = t.iter().position(|(n, _)| n == name);
        at.map(|i| t.remove(i))
    });
    if found.is_none() {
        raise(
            ErrorKind::AttributeError,
            match crate::assumptions::q_attribute(name) {
                Some(_) => format!("property '{name}' of 'AssumptionKeys' object has no deleter"),
                None => format!("'AssumptionKeys' object has no attribute '{name}'"),
            },
        );
    }
    HANDLERS.with(|t| t.borrow_mut().retain(|(n, _)| n != name));
}

/// The name that `register_handler` and `remove_handler` are given.
fn key_and_handler(mut args: Args) -> (String, Obj) {
    let [key, handler] = args.bind(["key", "handler"], 2);
    let Some(Obj::Str(key)) = key else {
        not_ported("register_handler with a predicate");
    };
    (key.to_string(), handler.expect("required"))
}

/// `register_handler(key, handler)`, which is deprecated.
pub(super) fn register_handler(args: Args) -> Obj {
    let (key, handler) = key_and_handler(args);
    if crate::assumptions::q_attribute(&key).is_some() {
        not_ported("register_handler for a predicate of Q");
    }
    crate::ctx::warn_deprecated();
    let known = HANDLERS.with(|t| {
        let mut t = t.borrow_mut();
        let slot = t.iter_mut().find(|(n, _)| *n == key);
        slot.map(|s| s.1.push(handler.clone())).is_some()
    });
    if !known {
        if q_attribute(&key).is_some() {
            not_ported("register_handler for a predicate of Python code");
        }
        let name = crate::vector::point::str_node(&key);
        let p = crate::construct::raw(C::UndefinedPredicate, vec![name]);
        set_q_attribute(&key, Obj::Expr(p));
        HANDLERS.with(|t| t.borrow_mut().push((key, vec![handler])));
    }
    Obj::None
}

/// `remove_handler(key, handler)`, likewise.
pub(super) fn remove_handler(args: Args) -> Obj {
    let (key, handler) = key_and_handler(args);
    crate::ctx::warn_deprecated();
    HANDLERS.with(|t| {
        let mut t = t.borrow_mut();
        let Some((_, all)) = t.iter_mut().find(|(n, _)| *n == key) else {
            // (the classes of the predicates of Q lost theirs)
            match crate::assumptions::q_attribute(&key) {
                Some(p) => raise(
                    ErrorKind::AttributeError,
                    format!(
                        "'{}' object has no attribute 'remove_handler'",
                        eval::type_name(&Obj::Expr(p))
                    ),
                ),
                None => not_ported("remove_handler for this predicate"),
            }
        };
        match all.iter().position(|h| eval::py_eq(h, &handler)) {
            Some(i) => drop(all.remove(i)),
            None => raise(ErrorKind::ValueError, "list.remove(x): x not in list"),
        }
    });
    Obj::None
}

/// `UndefinedPredicate(name).eval((e,), assumptions)`: what the handlers of
/// the old kind say.
pub(crate) fn ask_handlers(name: &str, e: &Expr, assumptions: &Expr) -> Option<bool> {
    let handlers = HANDLERS.with(|t| {
        let t = t.borrow();
        t.iter().find(|(n, _)| n == name).map(|(_, v)| v.clone())
    })?;
    if handlers.is_empty() {
        return None;
    }
    if e.python().is_some() {
        not_ported("a handler of the old kind for a class of Python code");
    }
    let line = crate::generated::CLASSES[e.cls() as usize].mro();
    let names = line.iter().filter_map(|path| path.rsplit('.').next());
    let names: Vec<&str> = names.collect();
    let (mut last, mut first): (Option<bool>, Option<bool>) = (None, None);
    for h in handlers {
        let Obj::Run(p) = &h else {
            not_ported("a handler that is no class of Python code");
        };
        let c = p
            .class()
            .unwrap_or_else(|| not_ported("a handler that is no class"));
        for name in &names {
            if c.own_or_inherited(name).is_none() {
                continue;
            }
            let f = classes::attribute(&h, name).expect("it was just found");
            let given = vec![Obj::Expr(e.clone()), Obj::Expr(assumptions.clone())];
            let v = eval::call(&f, given, vec![]);
            last = (!matches!(v, Obj::None)).then(|| v.truthy());
            match (last, first) {
                (None, _) => continue,
                (_, None) => first = last,
                (a, b) if a != b => raise(ErrorKind::ValueError, "incompatible resolutors"),
                _ => {}
            }
            break;
        }
    }
    last
}

/// `Q.name.register(*types)` and `Q.name.handler.add(types, f)` for a
/// predicate of SymPy's own.
pub(super) fn own_method(p: &Expr, name: &str, args: &Args) -> Option<Obj> {
    if !p.is_a(Tag::Predicate) || p.python().is_some() {
        return None;
    }
    if p.is_cls(C::UndefinedPredicate) {
        if name == "register" {
            type_error("<class 'sympy.assumptions.assume.PredicateMeta'> cannot be dispatched.");
        }
        return None;
    }
    match name {
        "register" if args.kw.is_empty() => {
            let captured = vec![
                Obj::dict(vec![]),
                Obj::Expr(p.clone()),
                Obj::tuple(args.pos.clone()),
            ];
            Some(Native::returned(Native::REGISTER, captured))
        }
        "add" => {
            let [types, f] = args.pos.as_slice() else {
                return None;
            };
            let types = dispatch::iterate(types);
            // (for SymPy's classes the port has the cases of SymPy's own)
            if !types.iter().any(|t| matches!(t, Obj::Run(_))) {
                not_ported("a new case of SymPy's predicate for SymPy's classes");
            }
            CASES.with(|t| t.borrow_mut().push((p.clone(), types, f.clone())));
            Some(Obj::None)
        }
        _ => None,
    }
}

/// What a case that Python code added says; `None` if there is none.
pub(crate) fn added_case(p: &Expr, args: &[Expr], assumptions: &Expr) -> Option<Option<bool>> {
    if CASES.with(|t| t.borrow().is_empty()) || !args.iter().any(|a| a.python().is_some()) {
        return None;
    }
    let cases = CASES.with(|t| t.borrow().clone());
    let args: Vec<Obj> = args.iter().cloned().map(Obj::Expr).collect();
    let fits = |a: &Obj, t: &Obj| {
        eval::call_global("isinstance", vec![a.clone(), t.clone()], vec![]).truthy()
    };
    let mut found = cases.into_iter().filter(|(q, types, _)| {
        q == p && types.len() == args.len() && args.iter().zip(types).all(|(a, t)| fits(a, t))
    });
    let (_, _, f) = found.next()?;
    if found.next().is_some() {
        not_ported("several new cases of SymPy's predicate for these arguments");
    }
    let v = catch_kind(ErrorKind::NotImplementedError, || {
        eval::call(
            &f,
            args.clone(),
            vec![("assumptions".into(), Obj::Expr(assumptions.clone()))],
        )
    });
    Some(v.filter(|v| !matches!(v, Obj::None)).map(|v| v.truthy()))
}

pub(super) fn forget() {
    let gone = HANDLERS.take().into_iter().map(|(n, _)| n);
    STALE.with(|t| t.borrow_mut().extend(gone));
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
        ("register_many", _) => {
            let path = "sympy.assumptions.assume.Predicate__cls__register_many";
            let f = library::python_object(path).expect("it is copied");
            let class = Obj::Run(Rc::new(PyObj::Class(c.clone())));
            Obj::Run(Rc::new(PyObj::Bound(f, class)))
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
