//! Routes to `sympy.tensor.indexed`, `index_methods` and `functions` (see
//! [`super::routes`]).

use std::cell::RefCell;
use std::rc::Rc;

use super::eval::{self, Args, sympify_expr, type_error};
use super::pyobj::Obj;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::generated::{ClassId as C, Tag};
use crate::tensor::{self, Contractions, Key, Terms};

fn attribute_error(message: &str) -> ! {
    raise(ErrorKind::AttributeError, message)
}

fn required(o: Option<Obj>) -> Obj {
    o.expect("required")
}

fn given(o: Option<Obj>) -> Option<Obj> {
    o.filter(|o| !matches!(o, Obj::None))
}

/// The items of a sequence, `None` for what `is_sequence` is false for.
fn sequence(o: &Obj) -> Option<Vec<Obj>> {
    match o {
        Obj::Tuple(_) | Obj::List(_) => Some(super::dispatch::iterate(o)),
        Obj::Expr(e) if e.is_cls(C::Tuple) => Some(super::dispatch::iterate(o)),
        Obj::Expr(e) if !eval::is_plain(e) && !e.is_cls(C::Order) => {
            not_ported(format!("is_sequence of a {}", e.class_name()))
        }
        Obj::Expr(_) | Obj::Int(_) | Obj::Bool(_) | Obj::Float(_) | Obj::Str(_) | Obj::None => None,
        o => not_ported(format!("is_sequence of a {}", eval::type_name(o))),
    }
}

/// `base[index]` for an `IndexedBase`.
pub(super) fn getitem(base: &Expr, index: &Obj) -> Expr {
    let indices = match sequence(index) {
        // (the rank is looked at before they are sympified)
        Some(v) => v,
        None => vec![index.clone()],
    };
    if let Some(shape) = tensor::base_shape(base)
        && !shape.args().is_empty()
        && shape.args().len() != indices.len()
    {
        raise(ErrorKind::IndexException, "Rank mismatch.");
    }
    if indices.is_empty() {
        raise(
            ErrorKind::IndexException,
            "Indexed needs at least one index.",
        );
    }
    tensor::getitem(base, indices.iter().map(sympify_expr).collect())
}

fn dict(items: Vec<(Obj, Obj)>) -> Obj {
    Obj::Dict(Rc::new(RefCell::new(items)))
}

fn set(items: Vec<Expr>) -> Obj {
    Obj::Set(Rc::new(items.into_iter().map(Obj::Expr).collect()))
}

fn contractions(d: Contractions) -> Obj {
    let items = d.into_iter().map(|(k, v)| {
        let k = match k {
            Key::None => Obj::None,
            Key::Indices(v) => Obj::tuple(v.into_iter().map(Obj::Expr).collect()),
            Key::Term(e) => Obj::Expr(e),
        };
        let v = match v {
            Terms::Set(v) => set(v),
            Terms::Nested(v) => Obj::list(v.into_iter().map(contractions).collect()),
            Terms::Piecewise(e) => Obj::Expr(e),
        };
        (k, v)
    });
    dict(items.collect())
}

fn new_indexed_base(mut args: Args) -> Obj {
    let known: Vec<(String, Obj)> = args
        .kw
        .extract_if(.., |(k, _)| Fact::from_name(k).is_some())
        .collect();
    // (they are keyword-only)
    if args.kw.iter().any(|(k, _)| k == "offset" || k == "strides") {
        not_ported("IndexedBase with an offset or strides");
    }
    let [label, shape] = args.bind(["label", "shape"], 1);
    let facts = eval::function_assumptions(&known);
    let label = match required(label) {
        Obj::Str(name) => crate::symbol::symbol_with(&name, &facts),
        o @ Obj::Expr(_) => sympify_expr(&o),
        // an Iterable
        o @ Obj::Tuple(_) => return Obj::Expr(eval::sympify_strict(&o)),
        o @ (Obj::List(_) | Obj::Set(_) | Obj::Dict(_)) => {
            return Obj::Expr(eval::sympify_strict(&o));
        }
        o => eval::sympify_strict(&o),
    };
    if matches!(label.cls(), C::Tuple | C::Dict | C::FiniteSet) {
        return Obj::Expr(label);
    }
    if label.is_a(Tag::Set) {
        not_ported(format!("IndexedBase of a {}", label.class_name()));
    }
    let shape = given(shape).map(|o| {
        let items = sequence(&o).unwrap_or_else(|| vec![o]);
        crate::construct::raw(C::Tuple, items.iter().map(sympify_expr).collect())
    });
    Obj::Expr(tensor::indexed_base(&label, shape, &facts))
}

/// `cls(*args, **kwargs)` for the classes of `sympy.tensor.indexed`.
pub(super) fn construct(cls: crate::generated::ClassId, args: Args) -> Expr {
    let name = crate::generated::CLASSES[cls as usize].name;
    match call_function(&format!("sympy.tensor.indexed.{name}"), args) {
        Ok(Obj::Expr(e)) => e,
        _ => unreachable!("{name} makes an expression"),
    }
}

/// See [`super::routes::call_function`].
pub(super) fn call_function(target: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(
        match target.strip_prefix("sympy.tensor.").unwrap_or_default() {
            "indexed.IndexedBase" => new_indexed_base(args),
            "indexed.Indexed" => {
                if args.pos.is_empty() {
                    type_error("Indexed.__new__() missing 1 required positional argument: 'base'");
                }
                args.no_more_keywords();
                let base = args.pos.remove(0);
                if args.pos.is_empty() {
                    raise(
                        ErrorKind::IndexException,
                        "Indexed needs at least one index.",
                    );
                }
                let base = match &base {
                    Obj::Str(name) => crate::symbol::symbol(name),
                    Obj::Expr(e) => e.clone(),
                    Obj::Int(_) | Obj::Bool(_) | Obj::Float(_) | Obj::None => {
                        type_error("The base can only be replaced with a string, Symbol, ...")
                    }
                    o => not_ported(format!("Indexed with a {} as base", eval::type_name(o))),
                };
                Obj::Expr(tensor::indexed(&base, args.sympify()))
            }
            "indexed.Idx" => {
                let [label, range] = args.bind(["label", "range"], 1);
                let label = match required(label) {
                    Obj::Str(name) => crate::symbol::symbol_with(&name, &[(Fact::Integer, true)]),
                    Obj::None => attribute_error("'NoneType' object has no attribute 'is_Number'"),
                    o => sympify_expr(&o),
                };
                let range = match given(range) {
                    // (sympify leaves a list a list)
                    Some(Obj::List(l)) => Some(sympify_expr(&Obj::tuple(l.borrow().clone()))),
                    o => o.map(|o| sympify_expr(&o)),
                };
                Obj::Expr(tensor::idx(&label, range.as_ref()))
            }
            "index_methods.get_indices" => {
                let [e] = args.bind(["expr"], 1);
                let inds = match required(e) {
                    Obj::None => Vec::new(),
                    o => tensor::get_indices(&expr(&o)),
                };
                Obj::tuple(vec![set(inds), dict(Vec::new())])
            }
            "index_methods.get_contraction_structure" => {
                let [e] = args.bind(["expr"], 1);
                contractions(tensor::get_contraction_structure(&expr(&required(e))))
            }
            "functions.TensorProduct" => {
                let evaluate = args
                    .take("evaluate")
                    .map_or_else(crate::ctx::evaluate, |o| o.truthy());
                args.no_more_keywords();
                Obj::Expr(tensor::tensor_product(args.sympify(), evaluate))
            }
            _ => return Err(args),
        },
    )
}

fn expr(o: &Obj) -> Expr {
    match o {
        Obj::Expr(e) => e.clone(),
        o => attribute_error(&format!(
            "'{}' object has no attribute 'is_Atom'",
            eval::type_name(o)
        )),
    }
}

/// `getattr(e, name)` for `IndexedBase`, `Indexed` and `Idx`.
pub(super) fn attribute(e: &Expr, name: &str) -> Option<Obj> {
    let or_none = |e: Option<Expr>| e.map_or(Obj::None, Obj::Expr);
    let str_of = |e: &Expr| match e.name() {
        Some(name) if e.is_a(Tag::Symbol) => Obj::str(name),
        _ => Obj::str(&e.to_string()),
    };
    Some(match (e.cls(), name) {
        (C::IndexedBase | C::Idx, "label") => Obj::Expr(e.arg(0).clone()),
        (C::IndexedBase | C::Idx, "name") => str_of(e.arg(0)),
        (C::IndexedBase, "shape") => or_none(tensor::base_shape(e).cloned()),
        (C::IndexedBase, "offset" | "strides") => {
            not_ported("the offset and the strides of an IndexedBase")
        }
        (C::Idx, "lower") => or_none(tensor::idx_bounds(e).0),
        (C::Idx, "upper") => or_none(tensor::idx_bounds(e).1),
        (C::Indexed, "name") => Obj::str(&e.to_string()),
        (C::Indexed, "base") => Obj::Expr(e.arg(0).clone()),
        (C::Indexed, "indices") => {
            Obj::tuple(e.args()[1..].iter().cloned().map(Obj::Expr).collect())
        }
        (C::Indexed, "rank") => Obj::Int((e.args().len() as i64 - 1).into()),
        (C::Indexed, "shape") => Obj::Expr(tensor::shape(e)),
        (C::Indexed, "ranges") => Obj::list(
            tensor::ranges(e)
                .into_iter()
                .map(|r| match r {
                    None => Obj::None,
                    Some((lo, hi)) => Obj::tuple(vec![or_none(lo), or_none(hi)]),
                })
                .collect(),
        ),
        _ => return None,
    })
}
