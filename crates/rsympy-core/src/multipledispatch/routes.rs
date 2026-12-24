//! Routes of `sympy.multipledispatch` (see `parsing::areas`). A dispatcher
//! is an [`Instance`] with the attributes SymPy's has; the methods read a
//! [`Dispatcher`] from those, and write what they changed.

use std::rc::Rc;

use crate::error::not_ported;
use crate::parsing::areas::Area;
use crate::parsing::dispatch as py;
use crate::parsing::eval::{self, Args, type_error, type_name};
use crate::parsing::instance::Instance;
use crate::parsing::pyobj::Obj;
use crate::py::PyDict;

use super::classes::Class;
use super::conflict::{self, Ambiguities, Signature};
use super::dispatcher::{self, Body, Dispatcher, Func, Function, OnAmbiguity, Type};
use super::utils::{Item, expand_tuples};

pub(crate) static AREA: Area = Area {
    call,
    method,
    call_object,
    ..Area::NONE
};

const DISPATCHER: &str = "sympy.multipledispatch.dispatcher.Dispatcher";
const METHOD_DISPATCHER: &str = "sympy.multipledispatch.dispatcher.MethodDispatcher";
const RAISE: &str = "sympy.multipledispatch.dispatcher.RaiseNotImplementedError";

/// The classes with state.
pub(crate) const CLASSES: [&str; 3] = [DISPATCHER, METHOD_DISPATCHER, RAISE];

// ---------------------------------------------------------------------------
// reading and writing

/// A tuple of classes that `issubclass` is asked about.
fn signature(o: &Obj) -> Signature {
    let class = |c: &Obj| {
        Class::from_obj(c).unwrap_or_else(|| type_error("issubclass() arg 1 must be a class"))
    };
    py::iterate(o).iter().map(class).collect()
}

fn signatures(o: &Obj) -> Vec<Signature> {
    py::iterate(o).iter().map(signature).collect()
}

fn classes(sig: &[Class]) -> Vec<Obj> {
    sig.iter().map(Class::to_obj).collect()
}

fn item<T>(o: &Obj, one: &impl Fn(&Obj) -> T) -> Item<T> {
    match o {
        Obj::Tuple(t) => Item::Tuple(t.iter().map(|o| item(o, one)).collect()),
        o => Item::One(one(o)),
    }
}

/// `types`, as they are given to `add`.
fn types(items: &[Obj]) -> Vec<Item<Type>> {
    let one = |o: &Obj| match (Class::from_obj(o), o) {
        (Some(c), _) => Ok(c),
        (None, Obj::Str(s)) => Err(s.to_string()),
        (None, o) => Err(format!("{o:?}")),
    };
    items.iter().map(|o| item(o, &one)).collect()
}

/// A function object.
fn function(o: &Obj) -> Func {
    if let Obj::Inst(i) = o
        && i.is(RAISE)
        && let Obj::Inst(d) = i.get("dispatcher")
        && let Obj::Str(name) = d.get("name")
    {
        return dispatcher::raise_not_implemented_error(&name, Some(o.clone()));
    }
    let f = o.clone();
    Rc::new(Function {
        name: type_name(o),
        info: None,
        body: Body::Run(Box::new(move |args, kwargs| {
            eval::call(&f, args.to_vec(), kwargs.to_vec())
        })),
        object: Some(o.clone()),
    })
}

fn functions(o: &Obj) -> PyDict<Signature, Func> {
    let Obj::Dict(d) = o else {
        not_ported("a dispatcher whose functions are in no dict");
    };
    let d = d.borrow();
    d.iter().map(|(k, f)| (signature(k), function(f))).collect()
}

fn read(i: &Rc<Instance>) -> Dispatcher {
    let text = |o: Obj| match o {
        Obj::Str(s) => Some(s.to_string()),
        Obj::None => None,
        o => not_ported(format!("a dispatcher with the name or doc {o:?}")),
    };
    let d = Dispatcher::from_parts(
        &text(i.get("name")).unwrap_or_else(|| not_ported("a dispatcher with no name")),
        text(i.get("doc")).as_deref(),
        i.is(METHOD_DISPATCHER),
        functions(&i.get("funcs")),
        signatures(&i.get("ordering")),
        functions(&i.get("_cache")),
    );
    if let (Some(obj), Some(cls)) = (i.find("obj"), i.find("cls")) {
        d.get(obj, cls);
    }
    d
}

/// The object of a function that was registered.
fn object(f: &Func, of: &Rc<Instance>) -> Obj {
    f.object.clone().unwrap_or_else(|| {
        let of = Obj::Inst(of.clone());
        Obj::Inst(Instance::new(RAISE, Obj::None, vec![("dispatcher", of)]))
    })
}

fn write(d: &Dispatcher, i: &Rc<Instance>) {
    let dict = |funcs: PyDict<Signature, Func>| {
        let pairs = funcs
            .iter()
            .map(|(k, f)| (Obj::tuple(classes(k)), object(f, i)));
        Obj::Dict(Rc::new(std::cell::RefCell::new(pairs.collect())))
    };
    let order = d
        .ordering()
        .iter()
        .map(|s| Obj::tuple(classes(s)))
        .collect();
    i.set("funcs", dict(d.funcs()));
    i.set("ordering", Obj::list(order));
    i.set("_cache", dict(d.cache()));
}

fn pairs(amb: &Ambiguities) -> Obj {
    let pair = |(a, b): &(Signature, Signature)| {
        Obj::tuple(vec![Obj::tuple(classes(a)), Obj::tuple(classes(b))])
    };
    Obj::Set(Rc::new(amb.iter().map(pair).collect()))
}

/// `on_ambiguity`, for changes to the dispatcher `of`.
fn on_ambiguity(f: Option<Obj>, of: Option<Rc<Instance>>) -> OnAmbiguity {
    match f {
        None => dispatcher::ambiguity_warn(),
        Some(Obj::Entry(e)) if e.target == "sympy.multipledispatch.dispatcher.ambiguity_warn" => {
            dispatcher::ambiguity_warn()
        }
        Some(Obj::Entry(e))
            if e.target
                == "sympy.multipledispatch.dispatcher.ambiguity_register_error_ignore_dup" =>
        {
            dispatcher::ambiguity_register_error_ignore_dup()
        }
        Some(f) => Rc::new(move |d, amb| {
            let Some(of) = &of else {
                not_ported("restart_ordering with this function");
            };
            write(d, of);
            eval::call(&f, vec![Obj::Inst(of.clone()), pairs(amb)], vec![]);
        }),
    }
}

// ---------------------------------------------------------------------------
// the hooks

/// A dispatcher.
fn instance(o: &Obj) -> Option<&Rc<Instance>> {
    match o {
        Obj::Inst(i) if i.is(DISPATCHER) || i.is(METHOD_DISPATCHER) => Some(i),
        _ => None,
    }
}

fn found(f: Option<Func>, of: &Rc<Instance>) -> Obj {
    f.map_or(Obj::None, |f| object(&f, of))
}

/// `dispatcher(*args)`.
fn call_object(obj: &Obj, args: Args) -> Result<Obj, Args> {
    if let Obj::Inst(i) = obj
        && i.is(RAISE)
    {
        let types: Signature = args.pos.iter().map(Class::type_of).collect();
        return Ok(function(obj).call(&types, &args.pos, &args.kw));
    }
    let Some(i) = instance(obj) else {
        return Err(args);
    };
    let d = read(i);
    let answer = d.call(&args.pos, &args.kw);
    write(&d, i);
    Ok(answer)
}

fn method(obj: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    let Some(i) = instance(obj) else {
        return Err(args);
    };
    let args_types = |args: &Args| args.pos.iter().map(Class::type_of).collect::<Signature>();
    Ok(match name {
        "__call__" => return call_object(obj, args),
        "add" => {
            let [sig, func, handler] = args.bind(["signature", "func", "on_ambiguity"], 2);
            let (sig, func) = (sig.expect("required"), func.expect("required"));
            let Obj::Tuple(sig) = &sig else {
                not_ported("Dispatcher.add with a signature that is no tuple");
            };
            let d = read(i);
            let handler = on_ambiguity(handler, Some(i.clone()));
            d.add(&types(sig), &function(&func), &handler);
            write(&d, i);
            Obj::None
        }
        "reorder" => {
            let [handler] = args.bind(["on_ambiguity"], 0);
            let d = read(i);
            d.reorder(&on_ambiguity(handler, Some(i.clone())));
            write(&d, i);
            Obj::None
        }
        "dispatch" => {
            args.no_more_keywords();
            let sig = signature(&Obj::tuple(args.pos));
            found(read(i).dispatch(&sig), i)
        }
        "dispatch_iter" => {
            args.no_more_keywords();
            let sig = signature(&Obj::tuple(args.pos));
            let found = read(i).dispatch_iter(&sig);
            Obj::list(found.iter().map(|f| object(f, i)).collect())
        }
        "resolve" => {
            let [sig] = args.bind(["types"], 1);
            found(read(i).resolve(&signature(&sig.expect("required"))), i)
        }
        "_help" => {
            args.no_more_keywords();
            let doc = read(i).help(&args_types(&args));
            doc.map_or(Obj::None, |d| Obj::str(&d))
        }
        "_source" | "source" => {
            if name == "_source" {
                args.no_more_keywords();
            }
            let text = read(i).source(&args_types(&args));
            if name == "source" {
                not_ported("printing to the screen");
            }
            Obj::str(&text)
        }
        _ => return Err(args),
    })
}

fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    let Some(name) = target.strip_prefix("sympy.multipledispatch.") else {
        return Err(args);
    };
    Ok(match name {
        "dispatcher.Dispatcher" | "dispatcher.MethodDispatcher" => {
            let [name, doc] = args.bind(["name", "doc"], 1);
            let name = name.expect("required");
            let empty = || Obj::Dict(Rc::default());
            let attributes = vec![
                ("__name__", name.clone()),
                ("name", name),
                ("funcs", empty()),
                ("ordering", Obj::list(vec![])),
                ("_cache", empty()),
                ("doc", doc.unwrap_or(Obj::None)),
            ];
            Obj::Inst(Instance::new(target, Obj::None, attributes))
        }
        "dispatcher.halt_ordering" => {
            let [] = args.bind([], 0);
            dispatcher::halt_ordering();
            Obj::None
        }
        "dispatcher.restart_ordering" => {
            let [handler] = args.bind(["on_ambiguity"], 0);
            dispatcher::restart_ordering(&on_ambiguity(handler, None));
            Obj::None
        }
        "dispatcher.str_signature" => {
            let [sig] = args.bind(["sig"], 1);
            let sig = signature(&sig.expect("required"));
            Obj::str(&dispatcher::str_signature(&sig))
        }
        "conflict.supercedes" | "conflict.consistent" | "conflict.ambiguous" => {
            let [a, b] = args.bind(["a", "b"], 2);
            let a = signature(&a.expect("required"));
            let b = signature(&b.expect("required"));
            Obj::Bool(match name {
                "conflict.supercedes" => conflict::supercedes(&a, &b),
                "conflict.consistent" => conflict::consistent(&a, &b),
                _ => conflict::ambiguous(&a, &b),
            })
        }
        "conflict.ambiguities" => {
            let [sigs] = args.bind(["signatures"], 1);
            pairs(&conflict::ambiguities(&signatures(
                &sigs.expect("required"),
            )))
        }
        "conflict.super_signature" => {
            let [sigs] = args.bind(["signatures"], 1);
            let sigs = signatures(&sigs.expect("required"));
            Obj::list(classes(&conflict::super_signature(&sigs)))
        }
        "conflict.ordering" => {
            let [sigs] = args.bind(["signatures"], 1);
            let order = conflict::ordering(&signatures(&sigs.expect("required")));
            Obj::list(order.iter().map(|s| Obj::tuple(classes(s))).collect())
        }
        "conflict.edge" if args.pos.len() == 2 && args.kw.is_empty() => {
            let (a, b) = (signature(&args.pos[0]), signature(&args.pos[1]));
            Obj::Bool(conflict::edge(&a, &b))
        }
        "utils.expand_tuples" => {
            let [l] = args.bind(["L"], 1);
            let items = match l.expect("required") {
                Obj::List(l) => l.borrow().clone(),
                Obj::Tuple(l) => l.to_vec(),
                o => not_ported(format!("expand_tuples of a {}", type_name(&o))),
            };
            let items: Vec<Item<Obj>> = items.iter().map(|o| item(o, &Obj::clone)).collect();
            let expanded = expand_tuples(&items);
            Obj::list(expanded.iter().map(|t| back(t)).collect())
        }
        "dispatcher.MDNotImplementedError" => not_ported("exceptions as objects"),
        _ => return Err(args),
    })
}

fn back(items: &[Item<Obj>]) -> Obj {
    let one = |i: &Item<Obj>| match i {
        Item::One(o) => o.clone(),
        Item::Tuple(t) => back(t),
    };
    Obj::tuple(items.iter().map(one).collect())
}

/// A new process.
pub(crate) fn reset() {
    super::classes::reset();
    super::dispatcher::reset();
    super::core::reset();
}
