//! `sympy/multipledispatch`: choosing a function by the types of its
//! arguments.
//!
//! A `Dispatcher` is an [`Instance`] with the attributes that SymPy's has.

use std::cell::{Cell, RefCell};
use std::rc::Rc;

use crate::error::{ErrorKind, not_ported, raise};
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

/// The functions and classes of `sympy.multipledispatch`.
pub(super) fn call(target: &str, args: &Args) -> Option<Obj> {
    let name = target.strip_prefix("sympy.multipledispatch.")?;
    let (module, name) = name.split_once('.')?;
    match module {
        "conflict" => return conflict(name, args),
        "utils" => return utils(name, args),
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
        // (it warns, which nothing here shows)
        "ambiguity_warn" => {
            let [_, _] = given.bind(["dispatcher", "ambiguities"], 2);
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

/// The functions of `sympy.multipledispatch.utils`.
fn utils(name: &str, args: &Args) -> Option<Obj> {
    let names: &[&str] = match name {
        "expand_tuples" => &["L"],
        "_toposort" => &["edges"],
        "reverse_dict" => &["d"],
        "groupby" => &["func", "seq"],
        _ => return None,
    };
    let mut args = args.clone();
    let [a, b] = if names.len() == 1 {
        let [a] = args.bind([names[0]], 1);
        [a, None]
    } else {
        args.bind([names[0], names[1]], 2)
    };
    let a = a.expect("required");
    // (the first argument is a dict in two of them)
    let dict = || match &a {
        Obj::Dict(d) => d.borrow().clone(),
        _ => not_ported(format!("{name} of anything but a dict")),
    };
    Some(match name {
        "expand_tuples" => {
            let mut out: Vec<Vec<Obj>> = vec![vec![]];
            for x in dispatch::iterate(&a).into_iter().rev() {
                let choices = match &x {
                    Obj::Tuple(v) => v.to_vec(),
                    _ => vec![x],
                };
                let with = |t: &Vec<Obj>| -> Vec<Vec<Obj>> {
                    let one = |x: &Obj| [std::slice::from_ref(x), &t[..]].concat();
                    choices.iter().map(one).collect()
                };
                out = out.iter().flat_map(with).collect();
            }
            Obj::list(out.into_iter().map(Obj::tuple).collect())
        }
        "reverse_dict" => {
            let rows = reverse_dict(&dict()).into_iter();
            Obj::dict(rows.map(|(k, v)| (k, Obj::tuple(v))).collect())
        }
        "_toposort" => toposort(&dict()),
        _ => {
            let mut out: Vec<(Obj, Vec<Obj>)> = vec![];
            for x in dispatch::iterate(&b.expect("required")) {
                let key = eval::call(&a, vec![x.clone()], vec![]);
                match out.iter_mut().find(|(k, _)| eval::py_eq(k, &key)) {
                    Some((_, v)) => v.push(x),
                    None => out.push((key, vec![x])),
                }
            }
            Obj::dict(out.into_iter().map(|(k, v)| (k, Obj::list(v))).collect())
        }
    })
}

/// `reverse_dict(d)`
fn reverse_dict(d: &[(Obj, Obj)]) -> Vec<(Obj, Vec<Obj>)> {
    let mut out: Vec<(Obj, Vec<Obj>)> = vec![];
    for (key, values) in d {
        for value in dispatch::iterate(values) {
            match out.iter_mut().find(|(k, _)| eval::py_eq(k, &value)) {
                Some((_, keys)) => keys.push(key.clone()),
                None => out.push((value, vec![key.clone()])),
            }
        }
    }
    out
}

/// `_toposort(edges)`: the nodes, each before those that depend on it.
fn toposort(edges: &[(Obj, Obj)]) -> Obj {
    let mut incoming = reverse_dict(edges);
    for (_, nodes) in &mut incoming {
        let mut set: Vec<Obj> = vec![];
        for n in nodes.drain(..) {
            if !set.iter().any(|x| eval::py_eq(x, &n)) {
                set.push(n);
            }
        }
        *nodes = set;
    }
    let free = |n: &Obj| !incoming.iter().any(|(k, _)| eval::py_eq(k, n));
    let mut ready: Vec<Obj> = (edges.iter().map(|e| e.0.clone())).filter(free).collect();
    let mut out = vec![];
    while let Some(n) = ready.pop() {
        out.push(n.clone());
        let next = edges.iter().find(|(k, _)| eval::py_eq(k, &n));
        for m in next.map_or(vec![], |(_, v)| dispatch::iterate(v)) {
            let row = incoming.iter_mut().find(|(k, _)| eval::py_eq(k, &m));
            let nodes = &mut row.expect("a node that depends on another").1;
            let Some(i) = nodes.iter().position(|x| eval::py_eq(x, &n)) else {
                raise(ErrorKind::AssertionError, "");
            };
            nodes.remove(i);
            if nodes.is_empty() {
                ready.push(m);
            }
        }
    }
    let left = |n: &Obj| (incoming.iter()).any(|(k, nodes)| eval::py_eq(k, n) && !nodes.is_empty());
    if edges.iter().any(|(k, _)| left(k)) {
        raise(ErrorKind::ValueError, "Input has cycles");
    }
    Obj::list(out)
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
            if function.parameters().iter().any(|p| p == "self") {
                // (it looks into the class body for the method so far)
                not_ported("dispatch() of a method");
            }
            let name = Obj::str(&function.name);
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
                not_ported(format!("a new case of SymPy's {}", function.name));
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
    let class = eval::call_global("type", vec![me.clone()], vec![]);
    d.set("obj", me.clone());
    d.set("cls", class);
    Some(call_method(d, args.clone()))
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

/// Whether `o.name` is one of the methods below.
pub fn is_dispatcher_method(o: &Obj, name: &str) -> bool {
    dispatcher(o).is_some()
        && matches!(
            name,
            "add" | "register" | "reorder" | "dispatch" | "resolve"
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
        "resolve" => match given.pos.as_slice() {
            [types] => choose(d, &signature(types)).unwrap_or(Obj::None),
            _ => type_error("Dispatcher.resolve() takes 2 positional arguments"),
        },
        "__str__" | "__repr__" => match d.get("name") {
            Obj::Str(n) => Obj::str(&format!("<dispatched {n}>")),
            _ => return None,
        },
        _ => return None,
    })
}
