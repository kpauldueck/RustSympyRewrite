//! `sympy.plotting.intervalmath.interval_membership`.

use std::rc::Rc;

use crate::assume::{fuzzy_and, fuzzy_not, fuzzy_or, fuzzy_xor};
use crate::error::{ErrorKind, raise};
use crate::parsing::eval::Args;
use crate::parsing::instance::{Inst, int};
use crate::parsing::protocol::isinstance;
use crate::parsing::pyobj::{Obj, PyIter};
use crate::physics::pyval::{V, tup, v};

pub(super) const PATH: &str = "sympy.plotting.intervalmath.interval_membership.intervalMembership";

/// `intervalMembership(a, b)`.
pub(super) fn new(a: Obj, b: Obj) -> Obj {
    let obj = Inst::bare(PATH);
    obj.set("_wrapped", tup(vec![a, b]).0);
    Obj::Inst(obj)
}

/// `fuzzy_bool(x)`: anything else than a truth value is unknown.
fn fuzzy_bool(x: &V) -> Option<bool> {
    let truth = [true, false];
    truth.into_iter().find(|b| x.cmp("==", Obj::Bool(*b)))
}

pub(super) fn fuzzy(x: Option<bool>) -> Obj {
    x.map_or(Obj::None, Obj::Bool)
}

/// `fuzzy_and([a, b])`.
pub(super) fn both(a: &V, b: &V) -> Obj {
    fuzzy(fuzzy_and([fuzzy_bool(a), fuzzy_bool(b)]))
}

pub(super) fn method(name: &str, obj: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    let wrapped = V(obj.find("_wrapped").unwrap_or(Obj::None));
    Some(match name {
        "__init__" => {
            let [a, b] = args.bind(["a", "b"], 2).map(|x| x.expect("required"));
            obj.set("_wrapped", tup(vec![a, b]).0);
            Obj::None
        }
        "__getitem__" => {
            let [i] = args.bind(["i"], 1).map(|x| x.expect("required"));
            wrapped.at(i).0
        }
        "__len__" => int(2),
        "__iter__" => {
            let items: Vec<Obj> = wrapped.items().into_iter().map(|x| x.0).collect();
            Obj::Iter(Rc::new(PyIter::new(items.into_iter())))
        }
        "__str__" | "__repr__" => Obj::str(&format!(
            "intervalMembership({}, {})",
            wrapped.at(0).str(),
            wrapped.at(1).str()
        )),
        "__and__" | "__or__" | "__xor__" => {
            let [other] = args.bind(["other"], 1).map(|x| x.expect("required"));
            if !isinstance(&other, PATH) {
                raise(
                    ErrorKind::ValueError,
                    format!("The comparison is not supported for {}.", v(&other).str()),
                );
            }
            let other = v(other);
            let first = [&wrapped, &other].map(|x| fuzzy_bool(&x.at(0)));
            let first = match name {
                "__and__" => fuzzy_and(first),
                "__or__" => fuzzy_or(first),
                _ => fuzzy_xor(first),
            };
            new(fuzzy(first), both(&wrapped.at(1), &other.at(1)))
        }
        "__invert__" => new(
            fuzzy(fuzzy_not(fuzzy_bool(&wrapped.at(0)))),
            wrapped.at(1).0,
        ),
        "__eq__" | "__ne__" => {
            let [other] = args.bind(["other"], 1).map(|x| x.expect("required"));
            wrapped
                .op(if name == "__eq__" { "==" } else { "!=" }, other)
                .0
        }
        _ => return None,
    })
}
