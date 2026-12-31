//! The views of a dict that `Dict.keys()`, `.values()` and `.items()` give,
//! and plain `object()`s.

use std::cell::RefCell;
use std::rc::Rc;

use crate::containers;
use crate::error::ErrorKind;
use crate::generated::ClassId as C;
use crate::parsing::ast::Kind;
use crate::parsing::dispatch;
use crate::parsing::eval::{self, Args, py_eq};
use crate::parsing::instance::{self, Instance};
use crate::parsing::pydict::PyDict;
use crate::parsing::pyobj::Obj;
use crate::parsing::pyrun;
use crate::relational::CmpOp;

const KEYS: &str = "builtins.dict_keys";
const VALUES: &str = "builtins.dict_values";
const ITEMS: &str = "builtins.dict_items";

pub(super) const OBJECT: &str = "builtins.object";

pub(super) const CLASSES: &[&str] = &[OBJECT];

/// How the recordings write a view.
pub(crate) fn text(i: &Instance) -> Option<String> {
    let name = match i.path() {
        KEYS => "Keys_",
        VALUES => "Values_",
        ITEMS => "ItemsView_",
        _ => return None,
    };
    Some(format!(
        "{name}({})",
        instance::encode(&Obj::list(items(i)))
    ))
}

/// `d.keys()`, `d.values()` or `d.items()` for the pairs of `d`.
pub(crate) fn of_pairs<'a>(name: &str, pairs: impl Iterator<Item = &'a (Obj, Obj)>) -> Obj {
    let (path, items): (_, Vec<Obj>) = match name {
        "keys" => (KEYS, pairs.map(|(k, _)| k.clone()).collect()),
        "values" => (VALUES, pairs.map(|(_, v)| v.clone()).collect()),
        _ => {
            let pair = |(k, v): &(Obj, Obj)| Obj::tuple(vec![k.clone(), v.clone()]);
            (ITEMS, pairs.map(pair).collect())
        }
    };
    Obj::Inst(Instance::with_base(path, Obj::list(items)))
}

/// The same for a dict of Python: a view that sees what changes in it.
pub(crate) fn of_dict(name: &str, d: &Rc<RefCell<PyDict>>) -> Obj {
    let path = match name {
        "keys" => KEYS,
        "values" => VALUES,
        _ => ITEMS,
    };
    Obj::Inst(Instance::with_base(path, Obj::Dict(d.clone())))
}

/// The view that `o` is.
fn view(o: &Obj) -> Option<&Instance> {
    match o {
        Obj::Inst(i) if matches!(i.path(), KEYS | VALUES | ITEMS) => Some(i),
        _ => None,
    }
}

/// Whether `o` is what `dict.keys()` or `dict.items()` gives.
fn is_set(o: &Obj) -> bool {
    view(o).is_some_and(|i| !i.is(VALUES))
}

/// What a view holds now.
fn items(i: &Instance) -> Vec<Obj> {
    let Obj::Dict(d) = i.base() else {
        return dispatch::iterate(&i.base());
    };
    let d = d.borrow();
    match i.path() {
        KEYS => d.iter().map(|(k, _)| k.clone()).collect(),
        VALUES => d.iter().map(|(_, v)| v.clone()).collect(),
        _ => {
            let pair = |(k, v): &(Obj, Obj)| Obj::tuple(vec![k.clone(), v.clone()]);
            d.iter().map(pair).collect()
        }
    }
}

pub(crate) fn len(i: &Instance) -> usize {
    match i.base() {
        Obj::Dict(d) => d.borrow().len(),
        _ => items(i).len(),
    }
}

/// `'dict_keys([...])'`
pub(crate) fn repr(i: &Instance) -> String {
    let list = Obj::list(items(i));
    format!("{}({})", i.class_name(), pyrun::text(&list, "repr"))
}

/// `x in o`
pub(super) fn contains(o: &Obj, x: &Obj) -> Option<bool> {
    let i = view(o)?;
    Some(match (i.base(), i.path()) {
        (d @ Obj::Dict(_), KEYS) => eval::contains(&d, x),
        (Obj::Dict(d), ITEMS) => match x {
            Obj::Tuple(t) if let [k, v] = t.as_slice() => {
                eval::check_hashable(k);
                let d = d.borrow();
                d.position(k).is_some_and(|i| eval::py_eq(&d[i].1, v))
            }
            _ => false,
        },
        _ => items(i).iter().any(|y| eval::py_eq(y, x)),
    })
}

pub(crate) fn is_view(o: &Obj) -> bool {
    view(o).is_some()
}

/// The items of a set of Python, or of a view that is like one.
fn set_items(o: &Obj) -> Option<Vec<Obj>> {
    match o {
        Obj::Set(v) | Obj::FrozenSet(v) => Some(v.to_vec()),
        o => is_set(o).then(|| dispatch::iterate(o)),
    }
}

/// `a < b` and the others of two sets, one of them a view.
pub(super) fn order(op: CmpOp, a: &Obj, b: &Obj) -> Option<Obj> {
    if !is_set(a) && !is_set(b) {
        return None;
    }
    let (x, y) = (set_items(a)?, set_items(b)?);
    // (`all_contained_in`)
    let within = |x: &[Obj], b: &Obj| x.iter().all(|x| eval::contains(b, x));
    Some(Obj::Bool(match op {
        CmpOp::Lt => x.len() < y.len() && within(&x, b),
        CmpOp::Le => x.len() <= y.len() && within(&x, b),
        CmpOp::Gt => x.len() > y.len() && within(&y, a),
        CmpOp::Ge => x.len() >= y.len() && within(&y, a),
    }))
}

/// `a & b`, `a | b`, `a - b` and `a ^ b` for what `dict.keys()` and
/// `dict.items()` give.
pub(in crate::parsing) fn set_operation(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    if !matches!(op, Kind::BitAnd | Kind::BitOr | Kind::BitXor | Kind::Sub) {
        return None;
    }
    if !is_set(a) && !is_set(b) {
        return None;
    }
    let set = |o: &Obj| eval::new_set(dispatch::iterate(o));
    Some(eval::binop(op, &set(a), &set(b)))
}

/// `a == b` where one of them is what `dict.keys()` or `dict.items()` gives and
/// the other is that or a set.
pub(in crate::parsing) fn same_set(a: &Obj, b: &Obj) -> Option<bool> {
    let view = |o: &Obj| matches!(o, Obj::Inst(i) if i.is(KEYS) || i.is(ITEMS));
    let set = |o: &Obj| view(o) || matches!(o, Obj::Set(_) | Obj::FrozenSet(_));
    if !(view(a) && set(b) || set(a) && view(b)) {
        return None;
    }
    let (x, y) = (dispatch::iterate(a), dispatch::iterate(b));
    // (mostly they have the same order)
    let same = |(i, v): (usize, &Obj)| py_eq(v, &y[i]) || y.iter().any(|w| py_eq(v, w));
    Some(x.len() == y.len() && x.iter().enumerate().all(same))
}

pub(super) fn method(o: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    if let Some(i) = view(o)
        && matches!(name, "index" | "count" | "append" | "sort" | "copy" | "get")
    {
        crate::error::raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute '{name}'", i.class_name()),
        );
    }
    if name == "isdisjoint" && is_set(o) {
        let [other] = args.bind(["other"], 1);
        let mut other = dispatch::iterate(&other.expect("required")).into_iter();
        return Ok(Obj::Bool(!other.any(|x| contains(o, &x) == Some(true))));
    }
    // (`preorder_traversal(e).skip()`, which is a list outside of Python code)
    if matches!(o, Obj::List(_)) && name == "skip" && args.pos.is_empty() && args.kw.is_empty() {
        return Ok(Obj::None);
    }
    if let Obj::Iter(it) = o
        && name == "skip"
        && args.pos.is_empty()
        && it.skip()
    {
        return Ok(Obj::None);
    }
    let Obj::Expr(e) = o else {
        return Err(args);
    };
    if !e.is_cls(C::Dict) || !matches!(name, "keys" | "values" | "items") {
        return Err(args);
    }
    args.bind::<0>([], 0);
    let items = containers::dict_items(e).into_iter();
    let pairs: Vec<_> = items.map(|(k, v)| (Obj::Expr(k), Obj::Expr(v))).collect();
    Ok(of_pairs(name, pairs.iter()))
}

/// A view has no `[i]`.
pub(super) fn subscript(o: &Obj) -> Option<Obj> {
    let i = view(o)?;
    crate::error::raise(
        ErrorKind::TypeError,
        format!("'{}' object is not subscriptable", i.class_name()),
    )
}

pub(super) fn iterate(o: &Obj) -> Option<Vec<Obj>> {
    view(o).map(items)
}

fn is_object(o: &Obj) -> bool {
    matches!(o, Obj::Inst(i) if i.is(OBJECT))
}

/// An `object()` has no operators, and no SymPy object takes it.
pub(super) fn binop(a: &Obj, b: &Obj) -> Option<Obj> {
    let own = |o: &Obj| is_view(o) || matches!(o, Obj::List(_) | Obj::Tuple(_) | Obj::Int(_));
    if (is_view(a) || is_view(b)) && own(a) && own(b) {
        crate::error::raise(ErrorKind::TypeError, "unsupported operand type(s)");
    }
    let plain = |o: &Obj| is_object(o) || matches!(o, Obj::Expr(_) | Obj::Int(_));
    if (is_object(a) || is_object(b)) && plain(a) && plain(b) {
        crate::error::raise(ErrorKind::TypeError, "unsupported operand type(s)");
    }
    None
}

pub(super) fn eq(a: &Obj, b: &Obj) -> Option<bool> {
    // (two views of values are equal when they are the same object, and no
    // view is a list)
    if view(a).or(view(b)).is_some() {
        return match (a, b) {
            (Obj::Inst(x), Obj::Inst(y)) if Rc::ptr_eq(x, y) => Some(true),
            (Obj::Py(_), _) | (_, Obj::Py(_)) => None,
            (Obj::Inst(_), Obj::Inst(_)) if view(a).is_none() || view(b).is_none() => None,
            _ => Some(match (set_items(a), set_items(b)) {
                (Some(x), Some(y)) => x.len() == y.len() && x.iter().all(|x| eval::contains(b, x)),
                _ => false,
            }),
        };
    }
    match (a, b) {
        (Obj::Inst(x), Obj::Inst(y)) if is_object(a) && is_object(b) => Some(Rc::ptr_eq(x, y)),
        (Obj::Expr(_), o) | (o, Obj::Expr(_)) if is_object(o) => Some(false),
        _ => None,
    }
}
