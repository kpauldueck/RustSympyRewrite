//! The views of a dict that `Dict.keys()`, `.values()` and `.items()` give,
//! and plain `object()`s.

use crate::containers;
use crate::error::ErrorKind;
use crate::generated::ClassId as C;
use crate::parsing::ast::Kind;
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, py_eq};
use crate::parsing::instance::{self, Instance};
use crate::parsing::pyobj::Obj;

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
    Some(format!("{name}({})", instance::encode(&i.base())))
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

/// `a & b`, `a | b`, `a - b` and `a ^ b` for what `dict.keys()` and
/// `dict.items()` give.
pub(in crate::parsing) fn set_operation(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    if !matches!(op, Kind::BitAnd | Kind::BitOr | Kind::BitXor | Kind::Sub) {
        return None;
    }
    let view = |o: &Obj| matches!(o, Obj::Inst(i) if i.is(KEYS) || i.is(ITEMS));
    if !view(a) && !view(b) {
        return None;
    }
    let set = |o: &Obj| crate::parsing::eval::new_set(crate::parsing::dispatch::iterate(o));
    Some(crate::parsing::eval::binop(op, &set(a), &set(b)))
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

pub(super) fn iterate(o: &Obj) -> Option<Vec<Obj>> {
    match o {
        Obj::Inst(i) if matches!(i.path(), KEYS | VALUES | ITEMS) => {
            Some(crate::parsing::dispatch::iterate(&i.base()))
        }
        _ => None,
    }
}

fn is_object(o: &Obj) -> bool {
    matches!(o, Obj::Inst(i) if i.is(OBJECT))
}

/// An `object()` has no operators, and no SymPy object takes it.
pub(super) fn binop(a: &Obj, b: &Obj) -> Option<Obj> {
    let plain = |o: &Obj| is_object(o) || matches!(o, Obj::Expr(_) | Obj::Int(_));
    if (is_object(a) || is_object(b)) && plain(a) && plain(b) {
        crate::error::raise(ErrorKind::TypeError, "unsupported operand type(s)");
    }
    None
}

pub(super) fn eq(a: &Obj, b: &Obj) -> Option<bool> {
    match (a, b) {
        (Obj::Inst(x), Obj::Inst(y)) if is_object(a) && is_object(b) => {
            Some(std::rc::Rc::ptr_eq(x, y))
        }
        (Obj::Expr(_), o) | (o, Obj::Expr(_)) if is_object(o) => Some(false),
        _ => None,
    }
}
