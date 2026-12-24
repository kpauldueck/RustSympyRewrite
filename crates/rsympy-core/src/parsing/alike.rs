//! Comparing objects by all that they hold, for the replay of SymPy's tests.

use std::cell::RefCell;
use std::rc::Rc;

use super::instance::{Instance, class_path};
use super::numberfields;
use super::pyobj::Obj;

thread_local! {
    /// The pairs of objects that are being compared: objects can hold each
    /// other.
    static OPEN: RefCell<Vec<(*const Instance, *const Instance)>> = RefCell::default();
}

/// Whether two values are of the same types and hold the same, attributes
/// included. The items of sets may come in any order. (Which of the objects
/// inside are one and the same is not looked at.)
pub fn alike(a: &Obj, b: &Obj) -> bool {
    let all =
        |x: &[Obj], y: &[Obj]| x.len() == y.len() && x.iter().zip(y).all(|(p, q)| alike(p, q));
    if let (Some(x), Some(y)) = (numberfields::instance(a), numberfields::instance(b)) {
        return instances(&x, &y);
    }
    match (a, b) {
        (Obj::None, Obj::None) => true,
        (Obj::Bool(x), Obj::Bool(y)) => x == y,
        (Obj::Int(x), Obj::Int(y)) => x == y,
        (Obj::Float(x), Obj::Float(y)) => x.to_bits() == y.to_bits(),
        (Obj::Str(x), Obj::Str(y)) => x == y,
        (Obj::Expr(x), Obj::Expr(y)) => {
            x == y && crate::testing::encode(x) == crate::testing::encode(y)
        }
        (Obj::Entry(x), Obj::Entry(y)) => x.target == y.target,
        (Obj::Tuple(x), Obj::Tuple(y)) => all(x, y),
        (Obj::List(x), Obj::List(y)) => all(&x.borrow(), &y.borrow()),
        (Obj::Dict(x), Obj::Dict(y)) => {
            let (x, y) = (x.borrow(), y.borrow());
            x.len() == y.len()
                && x.iter()
                    .zip(y.iter())
                    .all(|((k, v), (l, w))| alike(k, l) && alike(v, w))
        }
        (Obj::Set(x), Obj::Set(y)) | (Obj::FrozenSet(x), Obj::FrozenSet(y)) => {
            // (items of a set that are alike are equal, so there are no two)
            x.len() == y.len() && x.iter().all(|p| y.iter().any(|q| alike(p, q)))
        }
        (
            Obj::Elem(_) | Obj::Domain(_) | Obj::Ring(_) | Obj::Field(_) | Obj::Dmp(_) | Obj::Py(_),
            _,
        ) => {
            let text =
                |o: &Obj| {
                    let t = crate::testing::with_sorted_terms(|| crate::testing::encode_obj(o));
                    t.map(|(class, t)| (class, crate::testing::number_objects(&t)))
                };
            text(a).is_some_and(|x| text(b) == Some(x))
        }
        (Obj::Inst(x), Obj::Inst(y)) => instances(x, y),
        (Obj::MadeClass(_), Obj::MadeClass(_)) => class_path(a) == class_path(b),
        (Obj::Order(x), Obj::Order(y)) => x == y,
        _ => false,
    }
}

fn instances(a: &Rc<Instance>, b: &Rc<Instance>) -> bool {
    let pair = (Rc::as_ptr(a), Rc::as_ptr(b));
    if OPEN.with_borrow(|o| o.contains(&pair)) {
        return true;
    }
    OPEN.with_borrow_mut(|o| o.push(pair));
    let same = hold_the_same(a, b);
    OPEN.with_borrow_mut(|o| o.pop());
    same
}

fn hold_the_same(a: &Instance, b: &Instance) -> bool {
    let (x, y) = (a.attributes(), b.attributes());
    a.path() == b.path()
        && alike(&a.base(), &b.base())
        && x.len() == y.len()
        && x.iter()
            .zip(&y)
            .all(|((k, v), (l, w))| k == l && alike(v, w))
}
