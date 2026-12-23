//! Comparing objects by all that they hold, for the replay of SymPy's tests.

use super::instance::{Instance, class_path};
use super::pyobj::Obj;
use super::pyrun::PyObj;

/// Whether two values are of the same types and hold the same, attributes
/// included. The items of sets may come in any order. (Which of the objects
/// inside are one and the same is not looked at.)
pub fn alike(a: &Obj, b: &Obj) -> bool {
    let all =
        |x: &[Obj], y: &[Obj]| x.len() == y.len() && x.iter().zip(y).all(|(p, q)| alike(p, q));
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
        (Obj::Inst(x), Obj::Inst(y)) => instances(x, y),
        (Obj::MadeClass(_), Obj::MadeClass(_)) => class_path(a) == class_path(b),
        (Obj::Lambda(x), Obj::Lambda(y)) => {
            x.source.is_some()
                && x.source == y.source
                && named(&x.captured(), &y.captured())
                && all(&x.defaults.borrow(), &y.defaults.borrow())
                && named(&x.keyword_defaults.borrow(), &y.keyword_defaults.borrow())
        }
        (Obj::Py(x), Obj::Py(y)) if let (PyObj::Native(m), PyObj::Native(n)) = (&**x, &**y) => {
            m.target == n.target && all(&m.captured, &n.captured)
        }
        (Obj::Py(x), Obj::Py(y)) => match (x.class(), y.class()) {
            (Some(x), Some(y)) => match (&x.source, &y.source) {
                (Some((s, names)), Some((t, more))) => s == t && named(names, more),
                _ => false,
            },
            _ => false,
        },
        _ => false,
    }
}

/// The same names with values that are alike.
fn named(x: &[(String, Obj)], y: &[(String, Obj)]) -> bool {
    x.len() == y.len()
        && x.iter()
            .zip(y)
            .all(|((k, v), (l, w))| k == l && alike(v, w))
}

fn instances(a: &Instance, b: &Instance) -> bool {
    let (x, y) = (a.attributes(), b.attributes());
    a.path() == b.path()
        && alike(&a.base(), &b.base())
        && x.len() == y.len()
        && x.iter()
            .zip(&y)
            .all(|((k, v), (l, w))| k == l && alike(v, w))
}
