//! Comparing objects by all that they hold, for the replay of SymPy's tests.

use std::rc::Rc;

use super::instance::{Instance, begin_answer, class_path};
use super::numberfields;
use super::pyobj::Obj;
use super::pyrun::{Function, PyObj};
use super::routes_modules::{self, Parts};
use crate::expr::Expr;
use crate::testing::encode;

/// Whether two values are of the same types and hold the same, attributes
/// included. The items of sets may come in any order. Objects may refer to
/// each other in circles; where one object comes again in `a`, it has to be
/// one and the same object in `b` too.
pub fn alike(a: &Obj, b: &Obj) -> bool {
    Comparison::default().alike(a, b)
}

/// [`alike`], but for the order of the items of dicts.
pub fn alike_unordered(a: &Obj, b: &Obj) -> bool {
    let mut c = Comparison {
        any_order: true,
        ..Comparison::default()
    };
    c.alike(a, b)
}

/// Whether SymPy makes this tuple in the order of its items' hash values
/// (`_HASH_ORDER` in oracle/suite/codec.py).
fn hash_order(class: &str, attribute: &str) -> bool {
    matches!(
        (class, attribute),
        ("sympy.core.logic.And" | "sympy.core.logic.Or", "args")
            | ("sympy.physics.units.unitsystem.UnitSystem", "_units")
    )
}

/// Whether nothing changes such an object or asks which of two equal ones it
/// is. How many of them SymPy makes can depend on the order of a set.
fn is_value(i: &Instance) -> bool {
    i.path().starts_with("sympy.core.logic.")
        || i.path() == "sympy.assumptions.cnf.Literal"
        || routes_modules::is_value(i.path())
        || matches!(i.base(), Obj::Tuple(_)) && i.attributes().is_empty()
}

#[derive(Default)]
struct Comparison {
    any_order: bool,
    /// The objects taken to be each other's counterparts so far ([`is_value`]
    /// tells which do not matter).
    pairs: Vec<(u64, u64)>,
    /// The addresses of the functions, and the numbers of the values, that
    /// are being compared: one can hold itself.
    open: Vec<(usize, usize)>,
}

impl Comparison {
    fn all(&mut self, x: &[Obj], y: &[Obj]) -> bool {
        x.len() == y.len() && x.iter().zip(y).all(|(p, q)| self.alike(p, q))
    }

    /// [`Self::alike`] for two that need not be each other's counterparts.
    fn attempt(&mut self, a: &Obj, b: &Obj) -> bool {
        let before = self.pairs.len();
        let same = self.alike(a, b);
        if !same {
            self.pairs.truncate(before);
        }
        same
    }

    fn alike(&mut self, a: &Obj, b: &Obj) -> bool {
        if let (Some(x), Some(y)) = (numberfields::instance(a), numberfields::instance(b)) {
            return self.instances(&x, &y);
        }
        if routes_modules::is_ours(a) && routes_modules::is_ours(b) {
            let part = |o: &Obj| Parts::default().of(o).expect("it is ours");
            return self.instances(&part(a), &part(b));
        }
        match (a, b) {
            (Obj::None, Obj::None) => true,
            (Obj::Bool(x), Obj::Bool(y)) => x == y,
            (Obj::Int(x), Obj::Int(y)) => x == y,
            (Obj::Float(x), Obj::Float(y)) => x.to_bits() == y.to_bits(),
            (Obj::Str(x), Obj::Str(y)) => x == y,
            (Obj::Expr(x), Obj::Expr(y)) => {
                let text = |e: &Expr| {
                    begin_answer(); // (the numbers of objects start over)
                    encode(e)
                };
                x == y && text(x) == text(y)
            }
            (Obj::Entry(x), Obj::Entry(y)) => x.target == y.target,
            (Obj::UndefFunction(_), Obj::UndefFunction(_)) => super::eval::py_eq(a, b),
            (Obj::Tuple(x), Obj::Tuple(y)) => self.all(x, y),
            (Obj::List(x), Obj::List(y)) => self.all(&x.borrow(), &y.borrow()),
            (Obj::Dict(x), Obj::Dict(y)) => self.dicts(&x.borrow(), &y.borrow()),
            (Obj::Set(x), Obj::Set(y)) | (Obj::FrozenSet(x), Obj::FrozenSet(y)) => {
                // (items of a set that are alike are equal, so there are no
                // two)
                x.len() == y.len() && x.iter().all(|p| y.iter().any(|q| self.attempt(p, q)))
            }
            (
                Obj::Elem(_)
                | Obj::Domain(_)
                | Obj::Ring(_)
                | Obj::Field(_)
                | Obj::Dmp(_)
                | Obj::Py(_)
                | Obj::Array(_),
                _,
            ) => {
                let text = |o: &Obj| {
                    begin_answer(); // (as above)
                    crate::testing::with_sorted_terms(|| crate::testing::encode_obj(o))
                };
                text(a).is_some_and(|x| text(b) == Some(x))
            }
            (Obj::Matrix(x), Obj::Matrix(y)) => {
                let (x, y) = (x.borrow(), y.borrow());
                let items = |v: Vec<Expr>| v.into_iter().map(Obj::Expr).collect::<Vec<_>>();
                (x.cls, x.rows(), x.cols()) == (y.cls, y.rows(), y.cols())
                    && self.all(&items(x.flat()), &items(y.flat()))
            }
            (Obj::Order(x), Obj::Order(y)) => x == y,
            (Obj::Inst(x), Obj::Inst(y)) => self.instances(x, y),
            (Obj::MadeClass(_), Obj::MadeClass(_)) => class_path(a) == class_path(b),
            (Obj::Lambda(x), Obj::Lambda(y)) => self.within(x, y, Self::functions),
            (Obj::Run(x), Obj::Run(y))
                if let (PyObj::Native(m), PyObj::Native(n)) = (&**x, &**y) =>
            {
                m.target == n.target && self.all(&m.captured, &n.captured)
            }
            (Obj::Run(x), Obj::Run(y))
                if let (PyObj::Closure(f), PyObj::Closure(g)) = (&**x, &**y) =>
            {
                Rc::ptr_eq(x, y)
                    || (&f.module, &f.name, f.index) == (&g.module, &g.name, g.index)
                        && self.named(&f.captured.borrow(), &g.captured.borrow())
            }
            (Obj::Run(x), Obj::Run(y)) => match (x.class(), y.class()) {
                (Some(x), Some(y)) => match (&x.source, &y.source) {
                    (Some((s, names)), Some((t, more))) => s == t && self.named(names, more),
                    _ => false,
                },
                _ => false,
            },
            _ => false,
        }
    }

    fn dicts(&mut self, x: &[(Obj, Obj)], y: &[(Obj, Obj)]) -> bool {
        if x.len() != y.len() {
            return false;
        }
        let before = self.pairs.len();
        let mut items = x.iter().zip(y);
        if items.all(|((k, v), (l, w))| self.alike(k, l) && self.alike(v, w)) {
            return true;
        }
        self.pairs.truncate(before);
        self.any_order
            && x.iter().all(|(k, v)| {
                y.iter()
                    .any(|(l, w)| self.attempt(k, l) && self.attempt(v, w))
            })
    }

    /// The same names with values that are alike.
    fn named(&mut self, x: &[(String, Obj)], y: &[(String, Obj)]) -> bool {
        x.len() == y.len()
            && x.iter()
                .zip(y)
                .all(|((k, v), (l, w))| k == l && self.alike(v, w))
    }

    fn instances(&mut self, a: &Instance, b: &Instance) -> bool {
        if is_value(a) {
            // (a quotient ring's zero and one hold it)
            return self.within_pair((a.id as usize, b.id as usize), |c| c.contents(a, b));
        }
        let known = |p: &&(u64, u64)| p.0 == a.id || p.1 == b.id;
        if let Some(pair) = self.pairs.iter().find(known) {
            // (compared before, or being compared further out)
            return *pair == (a.id, b.id);
        }
        self.pairs.push((a.id, b.id));
        self.contents(a, b)
    }

    /// The same class, base and attributes.
    fn contents(&mut self, a: &Instance, b: &Instance) -> bool {
        let (x, y) = (a.attributes(), b.attributes());
        a.path() == b.path()
            && self.alike(&a.base(), &b.base())
            && x.len() == y.len()
            && x.iter().zip(&y).all(|((k, v), (l, w))| {
                k == l
                    && match (v, w) {
                        (Obj::Tuple(v), Obj::Tuple(w)) if hash_order(a.path(), k) => {
                            v.len() == w.len()
                                && v.iter().all(|p| w.iter().any(|q| self.attempt(p, q)))
                        }
                        _ => self.alike(v, w),
                    }
            })
    }

    fn functions(&mut self, a: &Function, b: &Function) -> bool {
        a.source.is_some()
            && a.source == b.source
            && self.named(&a.captured(), &b.captured())
            && self.all(&a.defaults.borrow(), &b.defaults.borrow())
            && self.named(&a.keyword_defaults.borrow(), &b.keyword_defaults.borrow())
    }

    /// `same(a, b)`, or true while that is being asked.
    fn within<T>(&mut self, a: &Rc<T>, b: &Rc<T>, same: fn(&mut Self, &T, &T) -> bool) -> bool {
        let pair = (Rc::as_ptr(a) as usize, Rc::as_ptr(b) as usize);
        self.within_pair(pair, |c| same(c, a, b))
    }

    fn within_pair(&mut self, pair: (usize, usize), same: impl FnOnce(&mut Self) -> bool) -> bool {
        if self.open.contains(&pair) {
            return true;
        }
        self.open.push(pair);
        let out = same(self);
        self.open.pop();
        out
    }
}
