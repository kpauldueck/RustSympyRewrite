//! `sympy/multipledispatch`: choosing a function by the types of its
//! arguments.
//!
//! A `Dispatcher` is an [`Instance`] with the attributes that SymPy's has.

use std::cell::{Cell, RefCell};
use std::rc::Rc;

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::parsing::dispatch;
use crate::parsing::eval::{self, Args, type_error};
use crate::parsing::instance::Instance;
use crate::parsing::protocol::dict_set;
use crate::parsing::pyobj::Obj;

use super::Native;
use super::classes::{self, issubclass};

/// The class of a dispatched function.
pub(super) const DISPATCHER: &str = "sympy.multipledispatch.dispatcher.Dispatcher";
/// The same for the methods of a class.
const METHOD_DISPATCHER: &str = "sympy.multipledispatch.dispatcher.MethodDispatcher";
/// What takes ambiguous arguments.
const RAISE: &str = "sympy.multipledispatch.dispatcher.RaiseNotImplementedError";

/// The classes of this module.
pub const DISPATCH_CLASSES: [&str; 3] = [DISPATCHER, METHOD_DISPATCHER, RAISE];

const WARN: &str = "sympy.multipledispatch.dispatcher.ambiguity_warn";
const IGNORE: &str = "sympy.multipledispatch.dispatcher.ambiguity_register_error_ignore_dup";

thread_local! {
    /// Whether dispatchers order their functions: not between
    /// `halt_ordering()` and `restart_ordering()`.
    static RESOLVE: Cell<bool> = const { Cell::new(true) };
    /// The dispatchers that wait for it.
    static UNRESOLVED: RefCell<Vec<Rc<Instance>>> = const { RefCell::new(Vec::new()) };
    /// `sympy.multipledispatch.core.global_namespace`, with what importing
    /// SymPy leaves in it.
    static NAMESPACE: Obj = Obj::dict(
        [
            ("_eval_is_eq", "sympy.sets._eval_is_eq"),
            ("_eval_is_ge", "sympy.tensor.indexed._eval_is_ge"),
            ("_eval_is_le", "sympy.calculus.accumulationbounds._eval_is_le"),
        ]
        .map(|(k, v)| (Obj::str(k), dispatch::object(v, false)))
        .to_vec(),
    );
}

thread_local! {
    /// What the class body has for the name of the method that is decorated.
    static SO_FAR: RefCell<Option<Obj>> = const { RefCell::new(None) };
    /// What Python code added to these functions of SymPy: the name, the
    /// types and the function.
    static CASES: RefCell<Vec<(String, Obj, Obj)>> = const { RefCell::new(Vec::new()) };
}

/// Says what the class body whose method is decorated now has for its name.
pub(super) fn found_in_body(o: Option<Obj>) {
    SO_FAR.set(o);
}

/// Forgets what [`own_case`] knows.
pub(super) fn reset() {
    SO_FAR.take();
    CASES.take();
}

/// What the function `name` of SymPy gives for these arguments, if Python
/// code added a case to it that fits.
pub(crate) fn own_case(name: &str, a: &Expr, b: &Expr) -> Option<Obj> {
    if CASES.with_borrow(Vec::is_empty) {
        return None;
    }
    let args = [a, b].map(|x| super::nodes::object(x).unwrap_or(Obj::Expr(x.clone())));
    let fits = |types: &Obj| {
        let types = dispatch::iterate(types);
        types.len() == args.len()
            && (args.iter().zip(&types)).all(|(x, t)| {
                super::isinstance(x, t).unwrap_or_else(|| crate::parsing::routes::isinstance(x, t))
            })
    };
    let cases = CASES.with_borrow(Vec::clone);
    let found: Vec<_> = (cases.iter())
        .filter(|c| c.0 == name && fits(&c.1))
        .collect();
    // (the last of two cases with the same types counts)
    let best = |c: &&&(String, Obj, Obj)| {
        let types = dispatch::iterate(&c.1);
        found
            .iter()
            .all(|o| supercedes(&types, &dispatch::iterate(&o.1)))
    };
    let (_, _, f) = found.iter().rev().find(best).or(found.last())?;
    Some(eval::call(f, args.to_vec(), vec![]))
}

type Signature = Vec<Obj>;

/// `supercedes(a, b)`: `a` is consistent with `b` and more specific.
fn supercedes(a: &[Obj], b: &[Obj]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(x, y)| issubclass(x, y))
}

/// `consistent(a, b)`: arguments can satisfy both.
fn consistent(a: &[Obj], b: &[Obj]) -> bool {
    a.len() == b.len()
        && a.iter()
            .zip(b)
            .all(|(x, y)| issubclass(x, y) || issubclass(y, x))
}

fn ambiguous(a: &[Obj], b: &[Obj]) -> bool {
    consistent(a, b) && !(supercedes(a, b) || supercedes(b, a))
}

/// `super_signature(signatures)`: one that would break the ambiguity.
fn super_signature(signatures: &[Signature]) -> Signature {
    let Some(first) = signatures.first() else {
        raise(ErrorKind::IndexError, "list index out of range");
    };
    if signatures.iter().any(|s| s.len() != first.len()) {
        raise(ErrorKind::AssertionError, "");
    }
    (0..first.len())
        .map(|i| {
            // max(..., key=len): the first of the longest
            let mut best = &signatures[0][i];
            for s in &signatures[1..] {
                if classes::mro_length(&s[i]) > classes::mro_length(best) {
                    best = &s[i];
                }
            }
            best.clone()
        })
        .collect()
}

fn same(a: &[Obj], b: &[Obj]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(x, y)| eval::py_eq(x, y))
}

/// `ordering(signatures)`: the order to try them in, by Kahn's algorithm.
fn ordering(signatures: &[Signature]) -> Vec<Signature> {
    let n = signatures.len();
    let edge = |a: usize, b: usize| {
        let (x, y) = (&signatures[a], &signatures[b]);
        if supercedes(x, y) && supercedes(y, x) {
            if same(x, y) {
                return false;
            }
            // (the tie is broken by the hash of the signatures)
            not_ported("signatures that supercede each other");
        }
        supercedes(x, y)
    };
    // The dict of edges: first the signatures that have some, in order.
    let to: Vec<Vec<usize>> = (0..n)
        .map(|a| (0..n).filter(|b| edge(a, *b)).collect())
        .collect();
    let keys = (0..n)
        .filter(|a| !to[*a].is_empty())
        .chain((0..n).filter(|a| to[*a].is_empty()));
    let mut incoming: Vec<usize> = (0..n)
        .map(|b| to.iter().filter(|t| t.contains(&b)).count())
        .collect();
    let mut open: Vec<usize> = keys.filter(|a| incoming[*a] == 0).collect();
    let mut out = Vec::new();
    while let Some(a) = open.pop() {
        out.push(signatures[a].clone());
        for b in &to[a] {
            incoming[*b] -= 1;
            if incoming[*b] == 0 {
                open.push(*b);
            }
        }
    }
    out
}

fn signature(o: &Obj) -> Signature {
    dispatch::iterate(o)
}

/// `ambiguities(signatures)`: the pairs of signatures that some arguments
/// satisfy equally well.
///
/// (SymPy orders each pair, and the set, by the hashes of the classes, which
/// are their addresses. Here the first signature given comes first.)
fn ambiguities(v: &[Signature]) -> Vec<(Signature, Signature)> {
    let mut out = Vec::new();
    for (i, a) in v.iter().enumerate() {
        for b in &v[i + 1..] {
            let broken = || v.iter().any(|c| supercedes(c, a) && supercedes(c, b));
            if ambiguous(a, b) && !broken() {
                out.push((a.clone(), b.clone()));
            }
        }
    }
    out
}

fn pairs(v: Vec<(Signature, Signature)>) -> Obj {
    let pair = |(a, b)| Obj::tuple(vec![Obj::tuple(a), Obj::tuple(b)]);
    eval::new_set(v.into_iter().map(pair).collect())
}

/// `expand_tuples(L)`.
fn expand_tuples(v: &[Obj]) -> Vec<Signature> {
    let Some((first, rest)) = v.split_first() else {
        return vec![vec![]];
    };
    let first = match first {
        Obj::Tuple(t) => t.to_vec(),
        o => vec![o.clone()],
    };
    let mut out = Vec::new();
    for t in expand_tuples(rest) {
        for x in &first {
            out.push([std::slice::from_ref(x), &t[..]].concat());
        }
    }
    out
}

/// The functions of `sympy.multipledispatch.utils`.
fn utils(name: &str, mut args: Args) -> Option<Obj> {
    let push = |groups: &mut Vec<(Obj, Vec<Obj>)>, key: Obj, item: Obj| match groups
        .iter_mut()
        .find(|(k, _)| eval::py_eq(k, &key))
    {
        Some((_, v)) => v.push(item),
        None => groups.push((key, vec![item])),
    };
    let grouped = |groups: Vec<(Obj, Vec<Obj>)>, f: fn(Vec<Obj>) -> Obj| {
        Obj::dict(groups.into_iter().map(|(k, v)| (k, f(v))).collect())
    };
    let pairs = |d: &Obj| dispatch::iterate(&dispatch::method(d, "items", vec![], vec![]));
    let pair = |p: &Obj| match dispatch::iterate(p).as_slice() {
        [k, v] => (k.clone(), dispatch::iterate(v)),
        _ => unreachable!("an item of a dict"),
    };
    Some(match name {
        "expand_tuples" => {
            let [l] = args.bind(["L"], 1);
            let mut all: Vec<Vec<Obj>> = vec![vec![]];
            for x in dispatch::iterate(&l.expect("required")).iter().rev() {
                let choices = match x {
                    Obj::Tuple(t) => t.to_vec(),
                    x => vec![x.clone()],
                };
                let with = |rest: &Vec<Obj>, c: &Obj| {
                    let mut v = vec![c.clone()];
                    v.extend(rest.iter().cloned());
                    v
                };
                all = all
                    .iter()
                    .flat_map(|rest| choices.iter().map(move |c| with(rest, c)))
                    .collect();
            }
            Obj::list(all.into_iter().map(Obj::tuple).collect())
        }
        "groupby" => {
            let [func, seq] = args.bind(["func", "seq"], 2);
            let func = func.expect("required");
            let mut groups = Vec::new();
            for item in dispatch::iterate(&seq.expect("required")) {
                let key = dispatch::call(&func, vec![item.clone()], vec![]);
                push(&mut groups, key, item);
            }
            grouped(groups, Obj::list)
        }
        "reverse_dict" => {
            let [d] = args.bind(["d"], 1);
            let mut groups = Vec::new();
            for p in pairs(&d.expect("required")) {
                let (key, values) = pair(&p);
                for v in values {
                    push(&mut groups, v, key.clone());
                }
            }
            grouped(groups, Obj::tuple)
        }
        "_toposort" => {
            let [edges] = args.bind(["edges"], 1);
            let edges: Vec<_> = pairs(&edges.expect("required")).iter().map(pair).collect();
            let mut incoming: Vec<(Obj, Vec<Obj>)> = Vec::new();
            for (key, values) in &edges {
                for v in values {
                    push(&mut incoming, v.clone(), key.clone());
                }
            }
            let at = |v: &[(Obj, Vec<Obj>)], k: &Obj| v.iter().position(|(x, _)| eval::py_eq(x, k));
            let free = edges.iter().map(|(k, _)| k);
            let mut s: Vec<Obj> = free
                .filter(|k| at(&incoming, k).is_none())
                .cloned()
                .collect();
            let mut l = Vec::new();
            while let Some(n) = s.pop() {
                for m in at(&edges, &n).map_or(&[][..], |i| &edges[i].1) {
                    let i = at(&incoming, m).expect("an edge leads there");
                    // `assert n in incoming_edges[m]`: an edge given twice
                    if !incoming[i].1.iter().any(|x| eval::py_eq(x, &n)) {
                        raise(ErrorKind::AssertionError, "");
                    }
                    incoming[i].1.retain(|x| !eval::py_eq(x, &n));
                    if incoming[i].1.is_empty() {
                        s.push(m.clone());
                    }
                }
                l.push(n);
            }
            let left = |k: &Obj| at(&incoming, k).is_some_and(|i| !incoming[i].1.is_empty());
            if edges.iter().any(|(k, _)| left(k)) {
                raise(ErrorKind::ValueError, "Input has cycles");
            }
            Obj::list(l)
        }
        _ => return None,
    })
}

/// The functions and classes of `sympy.multipledispatch`.
pub(super) fn call(target: &str, args: &Args) -> Option<Obj> {
    let name = target.strip_prefix("sympy.multipledispatch.")?;
    let (module, name) = name.split_once('.')?;
    match module {
        "conflict" => return conflict(name, args),
        "utils" => return utils(name, args.clone()),
        "dispatcher" | "core" => {}
        _ => return None,
    }
    let mut given = args.clone();
    Some(match name {
        "Dispatcher" | "MethodDispatcher" => {
            let [name, doc] = given.bind(["name", "doc"], 1);
            let name = name.expect("required");
            let state = vec![
                ("__name__".into(), name.clone()),
                ("name".into(), name),
                ("funcs".into(), Obj::dict(vec![])),
                ("ordering".into(), Obj::list(vec![])),
                ("_cache".into(), Obj::dict(vec![])),
                ("doc".into(), doc.unwrap_or(Obj::None)),
            ];
            with_state(target, state)
        }
        "RaiseNotImplementedError" => {
            let [dispatcher] = given.bind(["dispatcher"], 1);
            raising(dispatcher.expect("required"))
        }
        "halt_ordering" => {
            let [] = given.bind([], 0);
            RESOLVE.set(false);
            Obj::None
        }
        "restart_ordering" => {
            let [callback] = given.bind(["on_ambiguity"], 0);
            RESOLVE.set(true);
            let callback = callback.unwrap_or_else(|| dispatch::object(WARN, false));
            while let Some(d) = UNRESOLVED.with_borrow_mut(Vec::pop) {
                reorder(&d, &callback);
            }
            Obj::None
        }
        "ambiguity_warn" => {
            let [_, _] = given.bind(["dispatcher", "ambiguities"], 2);
            // (its text is in the order of a set)
            crate::warnings::give(crate::warnings::Warning {
                category: ErrorKind::AmbiguityWarning,
                message: None,
                of_user: true,
                object: None,
            });
            Obj::None
        }
        "ambiguity_register_error_ignore_dup" => {
            let [d, found] = given.bind(["dispatcher", "ambiguities"], 2);
            let d = d.expect("required");
            let d = dispatcher(&d)?;
            for pair in dispatch::iterate(&found.expect("required")) {
                let pair: Vec<Signature> = dispatch::iterate(&pair).iter().map(signature).collect();
                let s = super_signature(&pair);
                if s.iter().all(|x| eval::py_eq(x, &s[0])) && !s.is_empty() {
                    continue;
                }
                let f = raising(Obj::Inst(d.clone()));
                add(d, s, &f, &dispatch::object(IGNORE, false));
            }
            Obj::None
        }
        "str_signature" => {
            let [s] = given.bind(["sig"], 1);
            Obj::str(&str_signature(&signature(&s.expect("required"))))
        }
        "dispatch" => {
            let namespace = given.take("namespace");
            let callback = given.take("on_ambiguity");
            if !given.kw.is_empty() {
                type_error("dispatch() got an unexpected keyword argument");
            }
            let captured = vec![
                namespace.unwrap_or_else(|| NAMESPACE.with(Obj::clone)),
                callback.unwrap_or_else(|| dispatch::object(WARN, false)),
                Obj::tuple(given.pos),
            ];
            Native::returned(Native::DISPATCH, captured)
        }
        _ => return None,
    })
}

fn with_state(class: &str, state: Vec<(String, Obj)>) -> Obj {
    let made = Instance::bare(class);
    for (k, v) in state {
        made.set(&k, v);
    }
    Obj::Inst(made)
}

/// `RaiseNotImplementedError(dispatcher)`.
fn raising(dispatcher: Obj) -> Obj {
    let state = vec![("dispatcher".into(), dispatcher)];
    with_state(RAISE, state)
}

/// The functions of `sympy.multipledispatch.conflict`.
fn conflict(name: &str, args: &Args) -> Option<Obj> {
    if !args.kw.is_empty() {
        return None;
    }
    let all = |o: &Obj| -> Vec<Signature> { dispatch::iterate(o).iter().map(signature).collect() };
    Some(match (name, args.pos.as_slice()) {
        ("supercedes", [a, b]) => Obj::Bool(supercedes(&signature(a), &signature(b))),
        ("consistent", [a, b]) => Obj::Bool(consistent(&signature(a), &signature(b))),
        ("ambiguous", [a, b]) => Obj::Bool(ambiguous(&signature(a), &signature(b))),
        ("super_signature", [s]) => Obj::list(super_signature(&all(s))),
        ("ordering", [s]) => {
            let v = all(s);
            let twice = |i: usize| v[..i].iter().any(|x| same(x, &v[i]));
            if (0..v.len()).any(twice) {
                not_ported("the ordering of a signature given twice");
            }
            Obj::list(ordering(&v).into_iter().map(Obj::tuple).collect())
        }
        ("ambiguities", [s]) => pairs(ambiguities(&all(s))),
        _ => return None,
    })
}

/// What the decorators `dispatcher.register(...)` and `dispatch(...)` make
/// of a function.
pub(super) fn decorate(n: &Native, f: Obj) -> Obj {
    match (n.target, n.captured.as_slice()) {
        (Native::REGISTER, [Obj::Dict(kwargs), me, types]) => {
            let kwargs = kwargs.borrow();
            let kwargs = kwargs.iter().map(|(k, v)| match k {
                Obj::Str(k) => (k.to_string(), v.clone()),
                _ => type_error("keywords must be strings"),
            });
            let kwargs = kwargs.collect();
            dispatch::method(me, "add", vec![types.clone(), f.clone()], kwargs);
            f
        }
        (Native::DISPATCH, [Obj::Dict(namespace), callback, types]) => {
            let Obj::Lambda(function) = &f else {
                not_ported("dispatching this object")
            };
            let name = Obj::str(&function.name);
            if function.parameters().iter().any(|p| p == "self") {
                let d = SO_FAR.take().unwrap_or_else(|| {
                    let args = Args::new(vec![name], vec![]);
                    call(METHOD_DISPATCHER, &args).expect("a class of this module")
                });
                if dispatcher(&d).is_none() {
                    raise(
                        ErrorKind::AttributeError,
                        format!("'{}' object has no attribute 'add'", eval::type_name(&d)),
                    );
                }
                let on = vec![("on_ambiguity".into(), callback.clone())];
                dispatch::method(&d, "add", vec![types.clone(), f.clone()], on);
                return d;
            }
            let kept = |v: &(Obj, Obj)| eval::py_eq(&v.0, &name).then(|| v.1.clone());
            let kept = namespace.borrow().iter().find_map(kept);
            let d = kept.unwrap_or_else(|| {
                let d = {
                    let args = Args::new(vec![name.clone()], vec![]);
                    call(DISPATCHER, &args).expect("a class of this module")
                };
                dict_set(namespace, &name, d.clone());
                d
            });
            if dispatcher(&d).is_none() {
                let types = types.clone();
                CASES.with_borrow_mut(|c| c.push((function.name.clone(), types, f.clone())));
                return d;
            }
            let on = vec![("on_ambiguity".into(), callback.clone())];
            dispatch::method(&d, "add", vec![types.clone(), f.clone()], on);
            d
        }
        _ => not_ported("a decorator of sympy.multipledispatch with these arguments"),
    }
}

fn dispatcher(o: &Obj) -> Option<&Rc<Instance>> {
    match o {
        Obj::Inst(i) if i.is(DISPATCHER) || i.is(METHOD_DISPATCHER) => Some(i),
        _ => None,
    }
}

/// `self.add(signature, func, on_ambiguity)`.
fn add(d: &Rc<Instance>, signature: Signature, f: &Obj, on_ambiguity: &Obj) {
    if signature.is_empty() {
        let plain = matches!(f, Obj::Lambda(f) if f.parameters().is_empty());
        if !plain {
            not_ported("dispatching by the annotations of a function");
        }
    }
    if signature.iter().any(|t| matches!(t, Obj::Tuple(_))) {
        for s in expand_tuples(&signature) {
            add(d, s, f, on_ambiguity);
        }
        return;
    }
    let str = |o: &Obj| match eval::call_global("str", vec![o.clone()], vec![]) {
        Obj::Str(s) => s.to_string(),
        _ => not_ported("a str that is none"),
    };
    if let Some(t) = signature.iter().find(|t| !t.is_type()) {
        let shown = signature.iter().map(|c| match c.is_type() {
            true => str_signature(std::slice::from_ref(c)),
            false => str(c),
        });
        type_error(format!(
            "Tried to dispatch on non-type: {}\nIn signature: <{}>\nIn function: {}",
            str(t),
            shown.collect::<Vec<_>>().join(", "),
            str(&d.get("name")),
        ));
    }
    let (Obj::Dict(functions), Obj::Dict(cache)) = (d.get("funcs"), d.get("_cache")) else {
        not_ported("a dispatcher without its functions");
    };
    dict_set(&functions, &Obj::tuple(signature), f.clone());
    reorder(d, on_ambiguity);
    cache.borrow_mut().clear();
}

/// `self.reorder(on_ambiguity)`.
fn reorder(d: &Rc<Instance>, on_ambiguity: &Obj) {
    if !RESOLVE.get() {
        UNRESOLVED.with_borrow_mut(|v| {
            if !v.iter().any(|x| Rc::ptr_eq(x, d)) {
                v.push(d.clone());
            }
        });
        return;
    }
    let v: Vec<Signature> = functions(d).into_iter().map(|p| p.0).collect();
    let order = ordering(&v).into_iter().map(Obj::tuple).collect();
    d.set("ordering", Obj::list(order));
    let found = ambiguities(&v);
    if !found.is_empty() {
        let args = vec![Obj::Inst(d.clone()), pairs(found)];
        eval::call(on_ambiguity, args, vec![]);
    }
}

fn functions(d: &Instance) -> Vec<(Signature, Obj)> {
    match d.get("funcs") {
        Obj::Dict(v) => (v.borrow().iter())
            .map(|(k, f)| (signature(k), f.clone()))
            .collect(),
        _ => not_ported("a dispatcher without its functions"),
    }
}

/// `list(self.dispatch_iter(*types))`.
fn matching(d: &Instance, types: &[Obj]) -> Vec<Obj> {
    let functions = functions(d);
    dispatch::iterate(&d.get("ordering"))
        .iter()
        .map(signature)
        .filter(|s| supercedes(types, s))
        .filter_map(|s| {
            functions
                .iter()
                .find(|(k, _)| same(k, &s))
                .map(|p| p.1.clone())
        })
        .collect()
}

/// `self.dispatch(*types)`.
fn choose(d: &Instance, types: &[Obj]) -> Option<Obj> {
    let exact = functions(d).into_iter().find(|(k, _)| same(k, types));
    exact
        .map(|p| p.1)
        .or_else(|| matching(d, types).into_iter().next())
}

fn str_signature(types: &[Obj]) -> String {
    let name = |t: &Obj| match dispatch::attribute(t, "__name__") {
        Obj::Str(s) => s.to_string(),
        _ => not_ported("a type without a name"),
    };
    types.iter().map(name).collect::<Vec<_>>().join(", ")
}

fn types_of(args: &[Obj]) -> Vec<Obj> {
    let kind = |a: &Obj| eval::call_global("type", vec![a.clone()], vec![]);
    args.iter().map(kind).collect()
}

fn no_signature(d: &Instance, how: &str, types: &[Obj]) -> ! {
    let Obj::Str(name) = d.get("name") else {
        not_ported("a dispatcher whose name is no str");
    };
    let types = str_signature(types);
    let message = match how {
        "none" => format!(
            "Matching functions for {name}: <{types}> found, but none completed successfully"
        ),
        "ambiguous" => format!("Ambiguous signature for {name}: <{types}>"),
        _ => format!("Could not find signature for {name}: <{types}>"),
    };
    raise(ErrorKind::NotImplementedError, message)
}

/// The call of a method that a [`METHOD_DISPATCHER`] of its class chooses.
pub(super) fn call_of(f: &Obj, me: &Obj, args: &Args) -> Option<Obj> {
    let d = dispatcher(f).filter(|d| d.is(METHOD_DISPATCHER))?;
    get(f, me, &eval::call_global("type", vec![me.clone()], vec![]));
    Some(call_method(d, args.clone()))
}

/// `MethodDispatcher.__get__(me, class)`, which returns the dispatcher.
pub(super) fn get(f: &Obj, me: &Obj, class: &Obj) {
    if let Some(d) = dispatcher(f)
        && d.is(METHOD_DISPATCHER)
    {
        d.set("obj", me.clone());
        d.set("cls", class.clone());
    }
}

/// `MethodDispatcher.__call__`.
fn call_method(d: &Instance, mut args: Args) -> Obj {
    let types = types_of(&args.pos);
    let Some(f) = choose(d, &types) else {
        no_signature(d, "", &types);
    };
    let Some(me) = d.find("obj") else {
        raise(
            ErrorKind::AttributeError,
            "'MethodDispatcher' object has no attribute 'obj'",
        );
    };
    args.pos.insert(0, me);
    eval::call(&f, args.pos, args.kw)
}

/// `dispatcher(*args, **kwargs)`.
pub(super) fn call_object(o: &Obj, args: Args) -> Result<Obj, Args> {
    if let Obj::Inst(i) = o
        && i.is(RAISE)
    {
        let d = i.get("dispatcher");
        let Some(d) = dispatcher(&d) else {
            not_ported("RaiseNotImplementedError without a dispatcher");
        };
        no_signature(d, "ambiguous", &types_of(&args.pos));
    }
    let Some(d) = dispatcher(o) else {
        return Err(args);
    };
    if d.is(METHOD_DISPATCHER) {
        return Ok(call_method(d, args));
    }
    let types = types_of(&args.pos);
    let Obj::Dict(cache) = d.get("_cache") else {
        not_ported("a dispatcher without its cache");
    };
    let kept = |(k, f): &(Obj, Obj)| same(&signature(k), &types).then(|| f.clone());
    let kept = cache.borrow().iter().find_map(kept);
    let f = kept.unwrap_or_else(|| {
        let f = choose(d, &types).unwrap_or_else(|| no_signature(d, "", &types));
        dict_set(&cache, &Obj::tuple(types.clone()), f.clone());
        f
    });
    // `None` if the function asks for the next one
    let run = |f: &Obj| {
        crate::error::catch_kind(ErrorKind::MDNotImplementedError, || {
            eval::call(f, args.pos.clone(), args.kw.clone())
        })
    };
    let v = run(&f).or_else(|| matching(d, &types).iter().skip(1).find_map(run));
    Ok(v.unwrap_or_else(|| no_signature(d, "none", &types)))
}

/// `f.__doc__`, empty for none.
fn doc(f: &Obj) -> String {
    match dispatch::attribute(f, "__doc__") {
        Obj::Str(s) => s.to_string(),
        _ => String::new(),
    }
}

/// `d.__doc__`.
pub fn dispatcher_doc(o: &Obj) -> Option<Obj> {
    let d = dispatcher(o)?;
    let str = |o: &Obj| match o {
        Obj::Str(s) => s.to_string(),
        _ => not_ported("a dispatcher whose name is no str"),
    };
    let mut docs = vec![format!(
        "Multiply dispatched method: {}",
        str(&d.get("name"))
    )];
    if d.get("doc").truthy() {
        docs.push(str(&d.get("doc")));
    }
    let functions = functions(d);
    let mut other = Vec::new();
    for s in dispatch::iterate(&d.get("ordering")).iter().rev() {
        let s = signature(s);
        let f = functions.iter().find(|(k, _)| same(k, &s));
        let text = f.map_or(String::new(), |(_, f)| doc(f));
        let types = str_signature(&s);
        if text.is_empty() {
            other.push(types);
            continue;
        }
        let head = format!("Inputs: <{types}>\n");
        let line = "-".repeat(head.chars().count());
        docs.push(format!("{head}{line}\n{}", text.trim()));
    }
    if !other.is_empty() {
        docs.push(format!("Other signatures:\n    {}", other.join("\n    ")));
    }
    Some(Obj::str(&docs.join("\n\n")))
}

/// Whether `o.name` is one of the methods below.
pub fn is_dispatcher_method(o: &Obj, name: &str) -> bool {
    dispatcher(o).is_some()
        && matches!(
            name,
            "add"
                | "register"
                | "reorder"
                | "dispatch"
                | "dispatch_iter"
                | "resolve"
                | "help"
                | "_help"
                | "source"
                | "_source"
        )
}

/// The methods of a `Dispatcher`.
pub(super) fn method(o: &Obj, name: &str, args: &Args) -> Option<Obj> {
    let d = dispatcher(o)?;
    let mut given = args.clone();
    Some(match name {
        "add" => {
            let [s, f, callback] = given.bind(["signature", "func", "on_ambiguity"], 2);
            let callback = callback.unwrap_or_else(|| dispatch::object(WARN, false));
            let s = signature(&s.expect("required"));
            add(d, s, &f.expect("required"), &callback);
            Obj::None
        }
        "register" => {
            let kwargs = given.kw.into_iter().map(|(k, v)| (Obj::str(&k), v));
            let captured = vec![
                Obj::dict(kwargs.collect()),
                o.clone(),
                Obj::tuple(given.pos),
            ];
            Native::returned(Native::REGISTER, captured)
        }
        "reorder" => {
            let [callback] = given.bind(["on_ambiguity"], 0);
            let callback = callback.unwrap_or_else(|| dispatch::object(WARN, false));
            reorder(d, &callback);
            Obj::None
        }
        _ if !given.kw.is_empty() => return None,
        "dispatch" => choose(d, &given.pos).unwrap_or(Obj::None),
        "dispatch_iter" => {
            let found = Obj::list(matching(d, &given.pos));
            eval::call_global("iter", vec![found], vec![])
        }
        "resolve" => match given.pos.as_slice() {
            [types] => {
                crate::warnings::warn(
                    ErrorKind::DeprecationWarning,
                    "resolve() is deprecated, use dispatch(*types)",
                );
                choose(d, &signature(types)).unwrap_or(Obj::None)
            }
            _ => type_error("Dispatcher.resolve() takes 2 positional arguments"),
        },
        "help" | "_help" => {
            let v = match choose(d, &types_of(&given.pos)) {
                Some(f) => dispatch::attribute(&f, "__doc__"),
                None => Obj::str("The type of the None singleton."),
            };
            if name == "_help" {
                return Some(v);
            }
            dispatch::call(&dispatch::object("builtins.print", false), vec![v], vec![])
        }
        "source" | "_source" => match choose(d, &types_of(&given.pos)) {
            Some(_) => not_ported("the source file of a function"),
            None => type_error("No function found"),
        },
        "__str__" | "__repr__" => match d.get("name") {
            Obj::Str(n) => Obj::str(&format!("<dispatched {n}>")),
            _ => return None,
        },
        _ => return None,
    })
}
