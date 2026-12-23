//! `sympy/multipledispatch`: choosing a function by the types of its
//! arguments.
//!
//! A `Dispatcher` is an [`Instance`] with the attributes that SymPy's has.

use std::rc::Rc;

use crate::error::{ErrorKind, not_ported, raise, reraise};
use crate::parsing::dispatch;
use crate::parsing::eval::{self, Args, type_error};
use crate::parsing::instance::Instance;
use crate::parsing::pyobj::Obj;

use super::classes::{self, issubclass};

/// The class of a dispatched function.
pub const DISPATCHER: &str = "sympy.multipledispatch.dispatcher.Dispatcher";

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

/// The functions of `sympy.multipledispatch.conflict`.
pub(super) fn call(target: &str, args: &Args) -> Option<Obj> {
    let name = target.strip_prefix("sympy.multipledispatch.conflict.")?;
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
        ("ambiguities", [s]) => {
            let v = all(s);
            for (i, a) in v.iter().enumerate() {
                for b in &v[..i] {
                    let broken = v.iter().any(|c| supercedes(c, a) && supercedes(c, b));
                    if ambiguous(a, b) && !broken {
                        // (the hash of the classes, their addresses, orders
                        // a pair)
                        not_ported("the order of an ambiguous pair of signatures");
                    }
                }
            }
            eval::new_set(vec![])
        }
        _ => return None,
    })
}

fn dispatcher(o: &Obj) -> Option<&Rc<Instance>> {
    match o {
        Obj::Inst(i) if i.is(DISPATCHER) => Some(i),
        _ => None,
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

/// `dispatcher(*args, **kwargs)`.
pub(super) fn call_object(o: &Obj, args: Args) -> Result<Obj, Args> {
    let Some(d) = dispatcher(o) else {
        return Err(args);
    };
    let kind = |a: &Obj| eval::call_global("type", vec![a.clone()], vec![]);
    let types: Vec<Obj> = args.pos.iter().map(kind).collect();
    let Obj::Str(name) = d.get("name") else {
        not_ported("a dispatcher whose name is no str");
    };
    let mut cache = match d.get("_cache") {
        Obj::Dict(v) => v.borrow().clone(),
        _ => not_ported("a dispatcher without its cache"),
    };
    let kept = cache.iter().find(|(k, _)| same(&signature(k), &types));
    let f = match kept {
        Some((_, f)) => f.clone(),
        None => {
            let Some(f) = choose(d, &types) else {
                raise(
                    ErrorKind::NotImplementedError,
                    format!(
                        "Could not find signature for {name}: <{}>",
                        str_signature(&types)
                    ),
                );
            };
            cache.push((Obj::tuple(types.clone()), f.clone()));
            d.set("_cache", eval::new_dict(cache));
            f
        }
    };
    match crate::error::catch(|| eval::call(&f, args.pos.clone(), args.kw.clone())) {
        Ok(v) => Ok(v),
        // (MDNotImplementedError, which asks the next function, is one)
        Err(e) if e.kind == ErrorKind::NotImplementedError => {
            not_ported("a dispatched function that raises NotImplementedError")
        }
        Err(e) => reraise(e),
    }
}

/// The methods of a `Dispatcher`.
pub(super) fn method(o: &Obj, name: &str, args: &Args) -> Option<Obj> {
    let d = dispatcher(o)?;
    if !args.kw.is_empty() {
        return None;
    }
    Some(match name {
        "dispatch" => choose(d, &args.pos).unwrap_or(Obj::None),
        "resolve" => match args.pos.as_slice() {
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
