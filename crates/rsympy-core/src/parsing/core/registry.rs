//! `ClassFactRegistry` of `sympy.assumptions.sathandlers`, and the facts
//! that `sympy.assumptions.satask` takes from the one SymPy fills.

use std::rc::Rc;

use crate::error::not_ported;
use crate::parsing::eval::{Args, py_eq};
use crate::parsing::instance::{Inst, Instance};
use crate::parsing::objects;
use crate::parsing::pyobj::Obj;
use crate::parsing::pyrun::Closure;
use crate::parsing::{dispatch, routes};

use super::required;

const REGISTRY: &str = "sympy.assumptions.sathandlers.ClassFactRegistry";
const MODULE: &str = "sympy.assumptions.sathandlers";

pub(super) const CLASSES: &[&str] = &[REGISTRY];

pub(super) fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match target {
        REGISTRY => {
            args.bind::<0>([], 0);
            let empty = || objects::facts::default_dict("frozenset", vec![]);
            let attributes = vec![("singlefacts", empty()), ("multifacts", empty())];
            Obj::Inst(Instance::new(REGISTRY, Obj::None, attributes))
        }
        _ => return Err(args),
    })
}

pub(super) fn method(o: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    let Obj::Inst(i) = o else {
        return Err(args);
    };
    if !i.is(REGISTRY) {
        return Err(args);
    }
    let made = |name: &str, key: &str, v: Obj| {
        let captured = vec![(key.to_string(), v), ("self".to_string(), o.clone())];
        let name = format!("ClassFactRegistry.{name}.<locals>._");
        Closure::object(MODULE, &name, 0, captured)
    };
    Ok(match name {
        "register" => {
            let [cls] = args.bind(["cls"], 1).map(required);
            made(name, "cls", cls)
        }
        "multiregister" => {
            args.no_more_keywords();
            made(name, "classes", Obj::tuple(args.pos))
        }
        _ => return Err(args),
    })
}

/// `func` as one more of the facts of `cls` in a dict of the registry.
fn add(facts: &Obj, cls: &Obj, func: &Obj) {
    let mut all = functions(&dispatch::subscript(facts, cls));
    unite(&mut all, vec![func.clone()]);
    put(facts, cls, all);
}

fn put(facts: &Obj, cls: &Obj, all: Vec<Obj>) {
    let Obj::Inst(i) = facts else {
        unreachable!("a defaultdict")
    };
    dispatch::set_subscript(&i.base(), cls, &Obj::FrozenSet(Rc::new(all)));
}

fn functions(o: &Obj) -> Vec<Obj> {
    match o {
        Obj::FrozenSet(v) | Obj::Set(v) => v.to_vec(),
        _ => not_ported("a registry of other than sets"),
    }
}

fn unite(all: &mut Vec<Obj>, more: Vec<Obj>) {
    for f in more {
        if !all.iter().any(|g| py_eq(&f, g)) {
            all.push(f);
        }
    }
}

/// `registry(expr)`: the facts that the functions for its class give.
pub(in crate::parsing) fn call_registry(registry: &Obj, mut args: Args) -> Obj {
    let e = required(args.bind::<1>(["expr"], 1).into_iter().next().flatten());
    let class = super::super::eval::getattr(&e, "__class__");
    let both = subscript(registry, &class).expect("a registry");
    let both = dispatch::iterate(&both);
    let call = |h: &Obj| dispatch::call(h, vec![e.clone()], vec![]);
    let mut found = Vec::new();
    unite(&mut found, functions(&both[0]).iter().map(call).collect());
    for h in functions(&both[1]) {
        unite(&mut found, dispatch::iterate(&call(&h)));
    }
    Obj::Set(Rc::new(found))
}

/// What the functions that `register` and `multiregister` return do.
pub(crate) fn call_closure(f: &Closure, func: &Obj) -> Option<Obj> {
    if f.module != MODULE {
        return None;
    }
    let captured = f.captured.borrow();
    let get = |name: &str| (captured.iter().find(|(k, _)| k == name)).map(|(_, v)| v.clone());
    let registry = get("self")?;
    if let Some(cls) = get("cls") {
        add(&dispatch::attribute(&registry, "singlefacts"), &cls, func);
    } else {
        let facts = dispatch::attribute(&registry, "multifacts");
        for cls in dispatch::iterate(&get("classes")?) {
            add(&facts, &cls, func);
        }
    }
    Some(func.clone())
}

/// `registry(expr)`.
pub(super) fn call_object(o: &Obj, mut args: Args) -> Result<Obj, Args> {
    let class = match (o, args.pos.as_slice()) {
        (Obj::Inst(i), [e]) if i.is(REGISTRY) => {
            let f = dispatch::object("builtins.type", true);
            dispatch::call(&f, vec![e.clone()], vec![])
        }
        _ => return Err(args),
    };
    let e = args.bind(["expr"], 1).map(required);
    let handlers = subscript(o, &class).expect("a registry");
    let [one, many] = &dispatch::iterate(&handlers)[..] else {
        unreachable!("a pair")
    };
    let call = |h: &Obj| dispatch::call(h, e.to_vec(), vec![]);
    let mut facts = Vec::new();
    unite(&mut facts, functions(one).iter().map(call).collect());
    for h in functions(many) {
        unite(&mut facts, dispatch::iterate(&call(&h)));
    }
    Ok(Obj::Set(Rc::new(facts)))
}

pub(super) fn subscript(o: &Obj, key: &Obj) -> Option<Obj> {
    let Obj::Inst(i) = o else {
        return None;
    };
    if !i.is(REGISTRY) {
        return None;
    }
    let of = |i: &Rc<Inst>, name: &str| {
        let facts = i.get(name);
        let mut found = functions(&dispatch::subscript(&facts, key));
        for k in dispatch::iterate(&facts) {
            if routes::issubclass(key, &k) {
                unite(&mut found, functions(&dispatch::subscript(&facts, &k)));
            }
        }
        Obj::FrozenSet(Rc::new(found))
    };
    Some(Obj::tuple(vec![of(i, "singlefacts"), of(i, "multifacts")]))
}
