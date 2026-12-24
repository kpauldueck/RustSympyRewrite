//! Routes of `sympy.tensor.indexed` and `sympy.tensor.index_methods`, and
//! of the methods `diff` and `doit`.

use std::rc::Rc;

use rsympy_num::Int;

use crate::derivative;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::functions::{HintValue, Hints};
use crate::generated::{ClassId as C, Tag};
use crate::tensor::index_methods::{self, Key, Structure, Terms};
use crate::tensor::indexed::{self, Options, Strides};

use super::dispatch;
use super::eval::{Args, sympify_expr, type_error, type_name};
use super::pyobj::Obj;
use super::routes::{basic, dict, given};

fn expr(e: Expr) -> Obj {
    Obj::Expr(e)
}

fn optional(e: Option<Expr>) -> Obj {
    e.map_or(Obj::None, expr)
}

fn set(v: Vec<Expr>) -> Obj {
    Obj::Set(Rc::new(v.into_iter().map(expr).collect()))
}

fn int(n: usize) -> Obj {
    Obj::Int(Int::from(n))
}

/// `is_sequence(o)`, with its items: an object that iterates and has a
/// `__getitem__`, but no string.
fn sequence(o: &Obj) -> Option<Vec<Obj>> {
    match o {
        Obj::Tuple(_) | Obj::List(_) | Obj::Dict(_) | Obj::PyRange(..) => {
            Some(dispatch::iterate(o))
        }
        Obj::Expr(e)
            if super::has_attribute(e, "__getitem__") && super::has_attribute(e, "__iter__") =>
        {
            Some(dispatch::iterate(o))
        }
        _ => None,
    }
}

fn sympify_all(v: &[Obj]) -> Vec<Expr> {
    v.iter().map(sympify_expr).collect()
}

/// Calls the function or class called `target`; gives the arguments back if
/// there is no route for it here.
pub(super) fn call_function(target: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match target {
        "sympy.tensor.indexed.Idx" => {
            let [label, range] = args.bind(["label", "range"], 1);
            let range = given(range).map(|r| match &r {
                Obj::List(l) => crate::containers::tuple(sympify_all(&l.borrow())),
                r => sympify_expr(r),
            });
            expr(match label.expect("required") {
                Obj::Str(name) => indexed::idx_named(&name, range.as_ref()),
                label => indexed::idx(&sympify_expr(&label), range.as_ref()),
            })
        }
        "sympy.tensor.indexed.IndexedBase" => {
            let offset = args.take("offset");
            let strides = args.take("strides");
            let mut assumptions = Vec::new();
            // (it takes other keywords and does not look at them)
            args.kw.retain(|(k, v)| {
                if let Some(f) = Fact::from_name(k) {
                    let v = (!matches!(v, Obj::None)).then(|| v.truthy());
                    assumptions.push((f, v));
                }
                k == "label" || k == "shape"
            });
            let [label, shape] = args.bind(["label", "shape"], 1);
            let shape = given(shape)
                .map(|o| sequence(&o).map_or_else(|| vec![sympify_expr(&o)], |v| sympify_all(&v)));
            let options = Options {
                shape,
                assumptions,
                offset: offset.map(|o| basic(Some(o), "an offset")),
                strides: match given(strides) {
                    None => Strides::None,
                    Some(Obj::Str(t)) => Strides::Str(t.to_string()),
                    Some(Obj::Tuple(t)) => Strides::Tuple(sympify_all(&t)),
                    Some(o) => not_ported(format!("strides that are a {}", type_name(&o))),
                },
            };
            expr(match label.expect("required") {
                Obj::Str(name) => indexed::indexed_base_named(&name, options),
                label => indexed::indexed_base_with(&super::eval::sympify_strict(&label), options),
            })
        }
        "sympy.tensor.indexed.Indexed" => {
            args.no_more_keywords();
            let Some((base, indices)) = args.pos.split_first() else {
                type_error("Indexed.__new__() missing 1 required positional argument: 'base'");
            };
            if indices.is_empty() {
                raise(
                    ErrorKind::IndexException,
                    "Indexed needs at least one index.",
                );
            }
            let base = match base {
                Obj::Str(name) => indexed::indexed_base(name, &[]),
                Obj::Expr(e) => e.clone(),
                Obj::Int(_) | Obj::Bool(_) | Obj::Float(_) | Obj::Complex(..) | Obj::None => {
                    type_error("Indexed expects string, Symbol, or IndexedBase as base.")
                }
                o => not_ported(format!("Indexed with a {} as base", type_name(o))),
            };
            expr(indexed::indexed(&base, &sympify_all(indices)))
        }
        "sympy.tensor.index_methods.get_indices" => {
            let [e] = args.bind(["expr"], 1);
            let inds = match e {
                Some(Obj::None) => vec![],
                e => index_methods::get_indices(&basic(e, "get_indices")),
            };
            Obj::tuple(vec![set(inds), no_symmetries()])
        }
        "sympy.tensor.index_methods._get_indices_Mul" => {
            let [e, return_dummies] = args.bind(["expr", "return_dummies"], 1);
            let (inds, dummies) = index_methods::get_indices_mul(&basic(e, "_get_indices_Mul"));
            let mut found = vec![set(inds), no_symmetries()];
            if return_dummies.is_some_and(|r| r.truthy()) {
                found.push(Obj::tuple(dummies.into_iter().map(expr).collect()));
            }
            Obj::tuple(found)
        }
        "sympy.tensor.index_methods._get_indices_Add"
        | "sympy.tensor.index_methods._get_indices_Pow" => {
            let [e] = args.bind(["expr"], 1);
            let e = basic(e, "_get_indices_Add and _get_indices_Pow");
            let add = target.ends_with("_Add");
            if add != e.is_Add() || !add && !(e.is_Pow() || e.is_cls(C::Exp)) {
                not_ported(format!("{target} of a {}", e.class_name()));
            }
            Obj::tuple(vec![set(index_methods::get_indices(&e)), no_symmetries()])
        }
        "sympy.tensor.index_methods.get_contraction_structure" => {
            let [e] = args.bind(["expr"], 1);
            structure(index_methods::get_contraction_structure(&basic(
                e,
                "get_contraction_structure",
            )))
        }
        "sympy.tensor.index_methods._remove_repeated" => {
            let [inds] = args.bind(["inds"], 1);
            let (u, r) = unique_and_repeated(&inds.expect("required"));
            Obj::tuple(vec![Obj::Set(Rc::new(u)), Obj::tuple(r)])
        }
        "sympy.tensor.index_methods._unique_and_repeated" => {
            let [inds] = args.bind(["inds"], 1);
            let (u, r) = unique_and_repeated(&inds.expect("required"));
            Obj::tuple(vec![Obj::list(u), Obj::list(r)])
        }
        "sympy.core.function.diff" => {
            if args.pos.is_empty() {
                type_error("diff() missing 1 required positional argument: 'f'");
            }
            if !matches!(args.pos[0], Obj::Expr(_) | Obj::Array(_))
                || args.pos.iter().any(|o| matches!(o, Obj::Matrix(_)))
            {
                return Err(args);
            }
            match args.pos.remove(0) {
                Obj::Expr(f) => expr(diff(&f, args, true)),
                Obj::Array(a) => expr(diff(&a.borrow().to_expr(), args, true)),
                o => not_ported(format!("diff of a {}", type_name(&o))),
            }
        }
        "sympy.core.function.Subs" => {
            // (it takes assumptions and does not look at them)
            args.kw
                .retain(|(k, _)| matches!(&**k, "expr" | "variables" | "point"));
            let [e, variables, point] = args.bind(["expr", "variables", "point"], 3);
            let items = |o: Option<Obj>| {
                let o = o.expect("required");
                sequence(&o).map_or_else(|| vec![sympify_expr(&o)], |v| sympify_all(&v))
            };
            let (variables, point) = (items(variables), items(point));
            expr(crate::subs_node::subs_seq(
                &sympify_expr(&e.expect("required")),
                variables,
                point,
            ))
        }
        _ => return Err(args),
    })
}

/// `cls(*args, **kwargs)` for the classes of `sympy.tensor.indexed`.
pub(super) fn construct(cls: C, args: Args) -> Expr {
    let name = crate::generated::CLASSES[cls as usize].name;
    match call_function(&format!("sympy.tensor.indexed.{name}"), args) {
        Ok(Obj::Expr(e)) => e,
        _ => unreachable!("{name} makes an expression"),
    }
}

fn no_symmetries() -> Obj {
    dict(std::iter::empty::<(Expr, Obj)>(), Obj::Expr)
}

fn structure(d: Structure) -> Obj {
    let key = |k: Key| match k {
        Key::None => Obj::None,
        Key::Indices(v) => Obj::tuple(v.into_iter().map(expr).collect()),
        Key::Expr(e) => expr(e),
    };
    let value = |v: Terms| match v {
        Terms::Set(v) => set(v),
        Terms::Nested(v) => Obj::list(v.into_iter().map(structure).collect()),
        Terms::Plain(e) => expr(e),
    };
    dict(d.0.into_iter().map(|(k, v)| (k, value(v))), key)
}

/// `f.diff(*symbols, **assumptions)`; `function`: `diff(f, ...)`.
fn diff(f: &Expr, mut args: Args, function: bool) -> Expr {
    let evaluate = args.take("evaluate").is_none_or(|v| v.truthy());
    let mut options = derivative::Options {
        evaluate,
        ..derivative::EVALUATED
    };
    if let Some(v) = args.take("simplify") {
        options.simplify = v.truthy();
    }
    if !args.kw.is_empty() {
        not_ported("diff with these keywords");
    }
    let symbols = variables(&args.pos);
    if function {
        derivative::diff_function(f, &symbols, options)
    } else {
        derivative::diff_with(f, &symbols, options)
    }
}

/// The variables of a derivative, a list as a Tuple: `Derivative` takes
/// either in the same way.
pub(crate) fn variables(v: &[Obj]) -> Vec<Expr> {
    let items = |v: &[Obj]| crate::containers::tuple(variables(v));
    v.iter()
        .map(|o| match o {
            Obj::List(l) => items(&l.borrow()),
            Obj::Tuple(t) => items(t),
            Obj::UndefFunction(f) => super::eval::type_error(format!(
                "cannot differentiate wrt UndefinedFunction: {}",
                f.name
            )),
            o => sympify_expr(o),
        })
        .collect()
}

/// Whether [`subscript`] knows `e[...]`.
pub(super) fn has_subscript(e: &Expr) -> bool {
    e.is_cls(C::IndexedBase)
}

/// `e[idx]`.
pub(super) fn subscript(e: &Expr, idx: &Obj) -> Obj {
    let indices = sequence(idx).unwrap_or_else(|| vec![idx.clone()]);
    if indices.is_empty() {
        // (the rank is checked first)
        return expr(indexed::getitem(e, &[]));
    }
    expr(indexed::getitem(e, &sympify_all(&indices)))
}

/// `e.name` for the attributes this module knows.
pub(super) fn attribute(e: &Expr, name: &str) -> Option<Obj> {
    let v = match (e.cls(), name) {
        (C::Idx, "lower") => optional(indexed::lower(e).cloned()),
        (C::Idx, "upper") => optional(indexed::upper(e).cloned()),
        (C::Idx | C::IndexedBase, "label") => expr(e.arg(0).clone()),
        (C::Idx, "name") => Obj::str(&indexed::idx_name(e)),
        (C::IndexedBase, "name") => Obj::str(&e.arg(0).to_string()),
        (C::IndexedBase, "shape") => optional(indexed::base_shape(e).cloned()),
        (C::IndexedBase, "offset") => expr(indexed::offset(e)),
        (C::IndexedBase | C::Indexed, "assumptions0") => {
            // (an Indexed copies those of its base)
            let base = if e.is_cls(C::Indexed) {
                indexed::base(e)
            } else {
                e
            };
            let known = base.assumptions_kb().items(false).into_iter();
            crate::parsing::objects::dict(
                known
                    .filter_map(|(f, v)| Some((Obj::str(f.name()), Obj::Bool(v?))))
                    .collect(),
            )
        }
        (C::IndexedBase, "strides") => match indexed::strides(e) {
            Strides::None => Obj::None,
            Strides::Str(t) => Obj::str(&t),
            Strides::Tuple(v) => {
                if v.iter().any(|x| x.is_Integer()) {
                    // (the attribute has Python's ints)
                    not_ported("strides that are integers");
                }
                Obj::tuple(v.into_iter().map(expr).collect())
            }
        },
        (C::Indexed, "name") => Obj::str(&e.to_string()),
        (C::Indexed, "base") => expr(indexed::base(e).clone()),
        (C::Indexed, "indices") => {
            Obj::tuple(indexed::indices(e).iter().cloned().map(expr).collect())
        }
        (C::Indexed, "rank") => int(indexed::rank(e)),
        (C::Indexed, "shape") => expr(indexed::shape(e)),
        (C::Indexed, "ranges") => Obj::list(
            indexed::ranges(e)
                .into_iter()
                .map(|r| {
                    r.map_or(Obj::None, |(lo, hi)| {
                        Obj::tuple(vec![optional(lo), optional(hi)])
                    })
                })
                .collect(),
        ),
        _ => return None,
    };
    Some(v)
}

/// The methods of [`call_method`].
pub(super) const METHODS: &[&str] = &["diff", "doit"];

/// Whether `e.name` can be handed out as a bound method.
pub(super) fn is_method_of(e: &Expr, name: &str) -> bool {
    match name {
        "diff" => e.is_a(Tag::Expr) || e.is_a(Tag::BooleanFunction),
        "doit" => true,
        _ => false,
    }
}

/// `e.name(*args, **kwargs)` for [`METHODS`].
pub(crate) fn call_method(e: &Expr, name: &str, mut args: Args) -> Obj {
    match name {
        "diff" => expr(diff(e, args, false)),
        "doit" => {
            if !args.pos.is_empty() {
                type_error("doit() takes 1 positional argument");
            }
            let mut hints = Hints::default();
            for (k, v) in std::mem::take(&mut args.kw) {
                match v {
                    Obj::Bool(b) => hints.set(&k, HintValue::Bool(b)),
                    _ => not_ported(format!("doit with this {k}")),
                }
            }
            expr(e.doit(&hints))
        }
        _ => not_ported(format!("the method {name}")),
    }
}

/// `_unique_and_repeated(inds)`.
fn unique_and_repeated(inds: &Obj) -> (Vec<Obj>, Vec<Obj>) {
    let mut all: Vec<(Obj, bool)> = Vec::new();
    for i in dispatch::iterate(inds) {
        match all.iter_mut().find(|(j, _)| super::eval::py_eq(j, &i)) {
            Some((_, once)) => *once = false,
            None => all.push((i, true)),
        }
    }
    let (unique, repeated): (Vec<_>, Vec<_>) = all.into_iter().partition(|(_, once)| *once);
    let first = |v: Vec<(Obj, bool)>| v.into_iter().map(|(i, _)| i).collect();
    (first(unique), first(repeated))
}
