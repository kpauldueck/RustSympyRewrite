//! Comparing objects by all that they hold, for the replay of SymPy's tests.

use std::cell::RefCell;
use std::rc::Rc;

use super::instance::{Instance, class_path};
use super::numberfields;
use super::pyobj::Obj;

/// Whether two values are of the same types and hold the same, attributes
/// included. The items of sets may come in any order. Objects may refer to
/// each other in circles; where one object comes again in `a`, it has to be
/// one and the same object in `b` too.
pub fn alike(a: &Obj, b: &Obj) -> bool {
    Pairs::default().alike(a, b)
}

/// The objects taken to be each other's counterparts so far.
#[derive(Default)]
struct Pairs(RefCell<Vec<(u64, u64)>>);

impl Pairs {
    fn alike(&self, a: &Obj, b: &Obj) -> bool {
        let all = |x: &[Obj], y: &[Obj]| {
            x.len() == y.len() && x.iter().zip(y).all(|(p, q)| self.alike(p, q))
        };
        if let (Some(x), Some(y)) = (numberfields::instance(a), numberfields::instance(b)) {
            return self.instances(&x, &y);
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
                        .all(|((k, v), (l, w))| self.alike(k, l) && self.alike(v, w))
            }
            (Obj::Set(x), Obj::Set(y)) | (Obj::FrozenSet(x), Obj::FrozenSet(y)) => {
                // (items of a set that are alike are equal, so there are no two)
                x.len() == y.len()
                    && x.iter().all(|p| {
                        y.iter().any(|q| {
                            let before = self.0.borrow().len();
                            let same = self.alike(p, q);
                            if !same {
                                self.0.borrow_mut().truncate(before);
                            }
                            same
                        })
                    })
            }
            (
                Obj::Elem(_)
                | Obj::Domain(_)
                | Obj::Ring(_)
                | Obj::Field(_)
                | Obj::Dmp(_)
                | Obj::Py(_),
                _,
            ) => {
                let text =
                    |o: &Obj| crate::testing::with_sorted_terms(|| crate::testing::encode_obj(o));
                text(a).is_some_and(|x| text(b) == Some(x))
            }
            (Obj::Order(x), Obj::Order(y)) => x == y,
            (Obj::Inst(x), Obj::Inst(y)) => self.instances(x, y),
            (Obj::MadeClass(_), Obj::MadeClass(_)) => class_path(a) == class_path(b),
            (Obj::Matrix(x), Obj::Matrix(y)) => {
                crate::testing::encode_matrix(&x.borrow())
                    == crate::testing::encode_matrix(&y.borrow())
            }
            _ => false,
        }
    }

    fn instances(&self, a: &Rc<Instance>, b: &Rc<Instance>) -> bool {
        let known = |p: &(u64, u64)| p.0 == a.id || p.1 == b.id;
        let known = self.0.borrow().iter().copied().find(known);
        if let Some(pair) = known {
            // (compared before, or being compared further out)
            return pair == (a.id, b.id);
        }
        self.0.borrow_mut().push((a.id, b.id));
        let (x, y) = (a.attributes(), b.attributes());
        a.path() == b.path()
            && self.alike(&a.base(), &b.base())
            && x.len() == y.len()
            && x.iter()
                .zip(&y)
                .all(|((k, v), (l, w))| k == l && self.alike(v, w))
    }
}
