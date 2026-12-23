//! Python's operators on the values the objects of this package hold: the
//! initial conditions may be ints, floats or expressions, and `1/2` and
//! `S(1)/2` are different things.

use std::cell::RefCell;
use std::rc::Rc;

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::parsing::{Obj, dispatch};

pub(super) type List = Rc<RefCell<Vec<Obj>>>;

/// An object printed by `str` (which is also its `repr`).
pub(crate) type Shown = String;

pub(super) fn add(a: &Obj, b: &Obj) -> Obj {
    dispatch::binary("+", a, b)
}

pub(super) fn sub(a: &Obj, b: &Obj) -> Obj {
    dispatch::binary("-", a, b)
}

pub(super) fn mul(a: &Obj, b: &Obj) -> Obj {
    dispatch::binary("*", a, b)
}

pub(super) fn div(a: &Obj, b: &Obj) -> Obj {
    dispatch::binary("/", a, b)
}

pub(super) fn pow(a: &Obj, b: &Obj) -> Obj {
    dispatch::binary("**", a, b)
}

pub(super) fn neg(a: &Obj) -> Obj {
    dispatch::unary("-", a)
}

/// `bool(a <op> b)`.
pub(super) fn test(op: &str, a: &Obj, b: &Obj) -> bool {
    dispatch::binary(op, a, b).truthy()
}

pub(super) fn eq(a: &Obj, b: &Obj) -> bool {
    test("==", a, b)
}

pub(super) fn num(i: i64) -> Obj {
    Obj::Int(i.into())
}

/// `sympify(o)`, an expression.
pub(super) fn sym(o: &Obj) -> Expr {
    match crate::parsing::sympify_obj(o) {
        Obj::Expr(e) => e,
        o => not_ported(format!("a holonomic function with the value {o:?}")),
    }
}

/// `int(o)` as a machine integer.
pub(super) fn int(o: &Obj) -> i64 {
    let v = match o {
        Obj::Int(i) => i.as_i64(),
        o => match dispatch::call(
            &dispatch::object("builtins.int", true),
            vec![o.clone()],
            vec![],
        ) {
            Obj::Int(i) => i.as_i64(),
            _ => None,
        },
    };
    v.unwrap_or_else(|| not_ported("a number of this size in a holonomic function"))
}

/// An int where Python wants an index (`range(n)`).
pub(super) fn index(o: &Obj) -> i64 {
    match o {
        Obj::Int(_) => int(o),
        Obj::Expr(e) if e.is_Integer() => int(o),
        o => raise(
            ErrorKind::TypeError,
            format!("{o:?} cannot be interpreted as an integer"),
        ),
    }
}

/// `len(o)`.
pub(super) fn len(o: &Obj) -> usize {
    match o {
        Obj::List(l) => l.borrow().len(),
        Obj::Dict(d) => d.borrow().len(),
        Obj::Tuple(t) => t.len(),
        o => raise(
            ErrorKind::TypeError,
            format!("object {o:?} of this type has no len()"),
        ),
    }
}

/// `list(o)`; the keys of a dict.
pub(super) fn items(o: &Obj) -> Vec<Obj> {
    if matches!(o, Obj::None) {
        raise(ErrorKind::TypeError, "'NoneType' object is not iterable");
    }
    dispatch::iterate(o)
}

/// `d[key]`, `None` without the key.
pub(super) fn get(d: &[(Obj, Obj)], key: &Obj) -> Option<Obj> {
    d.iter().find(|(k, _)| eq(k, key)).map(|(_, v)| v.clone())
}

/// `d[key] = v`.
pub(super) fn set(d: &mut Vec<(Obj, Obj)>, key: Obj, v: Obj) {
    match d.iter_mut().find(|(k, _)| eq(k, &key)) {
        Some(slot) => slot.1 = v,
        None => d.push((key, v)),
    }
}

pub(super) fn dict(pairs: Vec<(Obj, Obj)>) -> Obj {
    Obj::Dict(Rc::new(RefCell::new(pairs)))
}

/// `o.name` of an object that has no such attribute.
pub(super) fn no_attribute(o: &Obj, name: &str) -> ! {
    raise(
        ErrorKind::AttributeError,
        format!("{o:?} has no attribute '{name}'"),
    )
}

/// `sstr(o)`.
pub(super) fn sstr(o: &Obj) -> String {
    let f = dispatch::object("sympy.printing.str.sstr", false);
    match dispatch::call(&f, vec![o.clone()], vec![]) {
        Obj::Str(s) => s.to_string(),
        o => unreachable!("sstr gave {o:?}"),
    }
}
