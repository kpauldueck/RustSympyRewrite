//! The pairs of a Python `dict`, in the order they came, with a hash table.
//!
//! [`PyDict`] reads as the `Vec` of its pairs; [`PyDict::position`] and
//! [`PyDict::put`] find a key without looking at every one.

use std::cell::RefCell;
use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hash, Hasher};
use std::ops::{Deref, DerefMut};
use std::rc::{Rc, Weak};

use crate::expr::FxHasher;
use crate::generated::{ClassId as C, Tag};

use super::eval::py_eq;
use super::pyobj::Obj;

type Pair = (Obj, Obj);

/// Below this many pairs the keys are compared one by one.
const SMALL: usize = 8;

#[derive(Default)]
struct Index {
    by_hash: HashMap<u64, Vec<u32>, BuildHasherDefault<FxHasher>>,
    /// The places of the keys without a [`hash_of`].
    others: Vec<u32>,
}

impl Index {
    fn add(&mut self, place: usize, key: &Obj) {
        let place = u32::try_from(place).expect("a dict that fits");
        match hash_of(key) {
            Some(h) => self.by_hash.entry(h).or_default().push(place),
            None => self.others.push(place),
        }
    }

    fn of<'a>(keys: impl Iterator<Item = &'a Obj>) -> Index {
        let mut index = Index::default();
        for (i, k) in keys.enumerate() {
            index.add(i, k);
        }
        index
    }

    /// The places of the keys that may equal one with this hash.
    fn candidates(&self, hash: u64) -> impl Iterator<Item = usize> {
        let same = self.by_hash.get(&hash).into_iter().flatten();
        same.chain(&self.others).map(|&i| i as usize)
    }
}

/// The items of a set, to look many objects up in.
pub(super) struct Keys<'a> {
    items: &'a [Obj],
    index: Option<Index>,
}

impl<'a> Keys<'a> {
    pub(super) fn new(items: &'a [Obj]) -> Keys<'a> {
        Keys {
            items,
            index: (items.len() >= SMALL).then(|| Index::of(items.iter())),
        }
    }

    pub(super) fn has(&self, o: &Obj) -> bool {
        match (&self.index, hash_of(o)) {
            (Some(index), Some(h)) => (index.candidates(h)).any(|i| py_eq(&self.items[i], o)),
            _ => self.items.iter().any(|x| py_eq(x, o)),
        }
    }
}

/// The items without those that equal an earlier one.
pub(super) fn distinct(items: Vec<Obj>) -> Vec<Obj> {
    let mut index = Index::default();
    let mut out: Vec<Obj> = Vec::with_capacity(items.len());
    for o in items {
        let again = match hash_of(&o) {
            Some(h) => index.candidates(h).any(|i| py_eq(&out[i], &o)),
            None => out.iter().any(|x| py_eq(x, &o)),
        };
        if !again {
            index.add(out.len(), &o);
            out.push(o);
        }
    }
    out
}

/// `o in set`, with the table of the last large set that was asked.
pub(super) fn set_has(set: &Rc<Vec<Obj>>, o: &Obj) -> bool {
    /// Below this length no table is kept.
    const LARGE: usize = 32;
    thread_local! {
        // (the `Weak` keeps the address from being another set's)
        static LAST: RefCell<Option<(Weak<Vec<Obj>>, Index)>> = const { RefCell::new(None) };
    }
    let hash = if set.len() < LARGE { None } else { hash_of(o) };
    let Some(hash) = hash else {
        return set.iter().any(|x| py_eq(x, o));
    };
    let candidates: Vec<usize> = LAST.with_borrow_mut(|last| {
        if !matches!(last, Some((of, _)) if of.as_ptr() == Rc::as_ptr(set)) {
            *last = Some((Rc::downgrade(set), Index::of(set.iter())));
        }
        let (_, index) = last.as_ref().expect("just set");
        index.candidates(hash).collect()
    });
    candidates.into_iter().any(|i| py_eq(&set[i], o))
}

/// The pairs of a `dict`.
#[derive(Default)]
pub struct PyDict {
    pairs: Vec<Pair>,
    /// Made when it is needed, and thrown away by any change that is not
    /// made with [`PyDict::put`] or [`PyDict::set_value`].
    index: RefCell<Option<Index>>,
}

/// A number that is the same for equal objects, for the kinds of keys that
/// are common; `None` for one that has to be compared with every key.
///
/// Objects with different numbers are not equal, whatever their types are:
/// `1`, `1.0`, `True` and `Integer(1)` have the same one.
pub(super) fn hash_of(o: &Obj) -> Option<u64> {
    let mut h = FxHasher::default();
    write_hash(o, &mut h).then(|| h.finish())
}

fn write_hash(o: &Obj, h: &mut FxHasher) -> bool {
    let whole = |i: &rsympy_num::Int, h: &mut FxHasher| {
        0u8.hash(h);
        i.hash(h);
        true
    };
    match o {
        Obj::Int(i) => whole(i, h),
        Obj::Bool(b) => whole(&rsympy_num::Int::from(*b as i64), h),
        Obj::Str(s) => {
            1u8.hash(h);
            s.hash(h);
            true
        }
        Obj::Tuple(t) => {
            2u8.hash(h);
            t.len().hash(h);
            t.iter().all(|x| write_hash(x, h))
        }
        Obj::Expr(e) if e.is_Integer() => whole(&e.p(), h),
        // (their `==` is that of the trees, and they equal no other object)
        Obj::Expr(e)
            if e.is_a(Tag::Symbol)
                || matches!(e.cls(), C::Add | C::Mul | C::Pow)
                || e.is_a(Tag::Function) =>
        {
            3u8.hash(h);
            e.hash(h);
            true
        }
        _ => false,
    }
}

impl PyDict {
    /// The place of the key that equals `key`.
    pub fn position(&self, key: &Obj) -> Option<usize> {
        let one_by_one = || self.pairs.iter().position(|(k, _)| py_eq(k, key));
        if self.pairs.len() < SMALL {
            return one_by_one();
        }
        let Some(hash) = hash_of(key) else {
            return one_by_one();
        };
        // (comparing may run Python code, which may read this dict)
        let candidates: Vec<usize> = (self.index.borrow_mut())
            .get_or_insert_with(|| Index::of(self.pairs.iter().map(|p| &p.0)))
            .candidates(hash)
            .collect();
        (candidates.into_iter()).find(|&i| py_eq(&self.pairs[i].0, key))
    }

    /// The value of the key that equals `key`.
    pub fn get_key(&self, key: &Obj) -> Option<&Obj> {
        self.position(key).map(|i| &self.pairs[i].1)
    }

    /// `self[key] = value`: an equal key stays as it is.
    pub fn put(&mut self, key: Obj, value: Obj) {
        match self.position(&key) {
            Some(i) => self.pairs[i].1 = value,
            None => self.push_new(key, value),
        }
    }

    /// Another value for the pair at `place`.
    pub fn set_value(&mut self, place: usize, value: Obj) {
        self.pairs[place].1 = value;
    }

    /// `self[key] = value` for a key that the dict does not have.
    pub fn push_new(&mut self, key: Obj, value: Obj) {
        if let Some(index) = self.index.get_mut() {
            index.add(self.pairs.len(), &key);
        }
        self.pairs.push((key, value));
    }

    /// Takes the last pair.
    pub fn pop_last(&mut self) -> Option<Pair> {
        self.index.take();
        self.pairs.pop()
    }
}

impl Deref for PyDict {
    type Target = Vec<Pair>;

    fn deref(&self) -> &Vec<Pair> {
        &self.pairs
    }
}

impl DerefMut for PyDict {
    fn deref_mut(&mut self) -> &mut Vec<Pair> {
        self.index.take();
        &mut self.pairs
    }
}

impl Clone for PyDict {
    fn clone(&self) -> PyDict {
        self.pairs.clone().into()
    }
}

impl From<Vec<Pair>> for PyDict {
    fn from(pairs: Vec<Pair>) -> PyDict {
        PyDict {
            pairs,
            index: RefCell::new(None),
        }
    }
}

impl FromIterator<Pair> for PyDict {
    fn from_iter<I: IntoIterator<Item = Pair>>(pairs: I) -> PyDict {
        Vec::from_iter(pairs).into()
    }
}

impl IntoIterator for PyDict {
    type Item = Pair;
    type IntoIter = std::vec::IntoIter<Pair>;

    fn into_iter(self) -> Self::IntoIter {
        self.pairs.into_iter()
    }
}
