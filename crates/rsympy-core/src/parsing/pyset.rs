//! The items of a Python `set` or `frozenset`.
//!
//! Every name of a set sees its changes, and whoever reads the items holds
//! plain references: a change only adds an item behind the others or marks
//! one as gone, so no item ever moves.

use std::cell::{Cell, OnceCell, RefCell};
use std::rc::Rc;

use super::eval::py_eq;
use super::pydict::{Index, SMALL, hash_of};
use super::pyobj::Obj;

/// The items added later: each block has room for twice as many as the one
/// before it.
type Blocks = [OnceCell<Box<[OnceCell<Obj>]>>; 28];

const FIRST_BLOCK: usize = 8;

/// The items that are gone.
#[derive(Default)]
struct Gone {
    count: usize,
    bits: Vec<u64>,
}

#[derive(Default)]
struct Items {
    /// The items it was made with.
    given: Vec<Obj>,
    added: OnceCell<Box<Blocks>>,
    /// How many places are in use, those of items that are gone included.
    places: Cell<usize>,
    /// Everything before this place is gone.
    start: Cell<usize>,
    gone: RefCell<Gone>,
    index: RefCell<Option<Index>>,
}

/// A `set`; a clone is the same set, not a copy.
#[derive(Clone, Default)]
pub struct PySet(Rc<Items>);

/// The block and the place in it of the `n`th item that was added.
fn block(n: usize) -> (usize, usize) {
    let k = (n / FIRST_BLOCK + 1).ilog2() as usize;
    (k, n - FIRST_BLOCK * ((1 << k) - 1))
}

impl Items {
    /// The item at a place in use.
    fn at(&self, place: usize) -> &Obj {
        if let Some(o) = self.given.get(place) {
            return o;
        }
        let (k, i) = block(place - self.given.len());
        let item = self.added.get().and_then(|b| b[k].get()?[i].get());
        item.expect("a place in use")
    }

    fn is_gone(&self, place: usize) -> bool {
        if place < self.start.get() {
            return true;
        }
        let gone = self.gone.borrow();
        gone.count > 0
            && gone
                .bits
                .get(place / 64)
                .is_some_and(|b| b >> (place % 64) & 1 == 1)
    }
}

impl PySet {
    /// A set of these items, no two of which are equal.
    pub fn new(items: Vec<Obj>) -> PySet {
        PySet(Rc::new(Items {
            places: Cell::new(items.len()),
            given: items,
            ..Items::default()
        }))
    }

    pub fn iter(&self) -> Iter<'_> {
        Iter {
            items: &self.0,
            next: self.0.start.get(),
        }
    }

    pub fn len(&self) -> usize {
        self.0.places.get() - self.0.start.get() - self.0.gone.borrow().count
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn first(&self) -> Option<&Obj> {
        self.iter().next()
    }

    pub fn to_vec(&self) -> Vec<Obj> {
        self.iter().cloned().collect()
    }

    /// Another set with the same items.
    pub fn copy(&self) -> PySet {
        PySet::new(self.to_vec())
    }

    /// Whether they are one set.
    pub fn is(&self, other: &PySet) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
    }

    /// `id(self)`.
    pub(super) fn address(&self) -> usize {
        Rc::as_ptr(&self.0).addr()
    }

    fn place_of(&self, o: &Obj) -> Option<usize> {
        let all = &*self.0;
        let places = all.start.get()..all.places.get();
        let same = |i: &usize| !all.is_gone(*i) && py_eq(all.at(*i), o);
        let hash = if places.len() < SMALL {
            None
        } else {
            hash_of(o)
        };
        let Some(hash) = hash else {
            return places.into_iter().find(same);
        };
        // (comparing may run Python code, which may read this set)
        let candidates: Vec<usize> = (all.index.borrow_mut())
            .get_or_insert_with(|| {
                let mut index = Index::default();
                for i in places {
                    index.add(i, all.at(i));
                }
                index
            })
            .candidates(hash)
            .collect();
        candidates.into_iter().find(same)
    }

    /// `o in self`
    pub fn has(&self, o: &Obj) -> bool {
        self.place_of(o).is_some()
    }

    /// `self.add(o)`
    pub fn add(&self, o: Obj) {
        if self.has(&o) {
            return;
        }
        let all = &*self.0;
        let place = all.places.get();
        if let Some(index) = all.index.borrow_mut().as_mut() {
            index.add(place, &o);
        }
        let (k, i) = block(place - all.given.len());
        let blocks = all.added.get_or_init(Default::default);
        let block = blocks[k].get_or_init(|| {
            let room = FIRST_BLOCK << k;
            std::iter::repeat_with(OnceCell::new).take(room).collect()
        });
        assert!(block[i].set(o).is_ok(), "a new place");
        all.places.set(place + 1);
    }

    /// Takes `o` out, if it is there.
    pub fn discard(&self, o: &Obj) -> bool {
        let place = self.place_of(o);
        if let Some(place) = place {
            let mut gone = self.0.gone.borrow_mut();
            if gone.bits.len() <= place / 64 {
                gone.bits.resize(place / 64 + 1, 0);
            }
            gone.bits[place / 64] |= 1 << (place % 64);
            gone.count += 1;
        }
        if self.is_empty() {
            self.clear();
        }
        place.is_some()
    }

    pub fn clear(&self) {
        self.0.start.set(self.0.places.get());
        self.0.gone.take();
        self.0.index.take();
    }
}

impl From<Vec<Obj>> for PySet {
    fn from(items: Vec<Obj>) -> PySet {
        PySet::new(items)
    }
}

impl FromIterator<Obj> for PySet {
    fn from_iter<I: IntoIterator<Item = Obj>>(items: I) -> PySet {
        PySet::new(Vec::from_iter(items))
    }
}

/// The items of a [`PySet`], in the order they came.
#[derive(Clone)]
pub struct Iter<'a> {
    items: &'a Items,
    next: usize,
}

impl<'a> Iterator for Iter<'a> {
    type Item = &'a Obj;

    fn next(&mut self) -> Option<&'a Obj> {
        while self.next < self.items.places.get() {
            let place = self.next;
            self.next += 1;
            if !self.items.is_gone(place) {
                return Some(self.items.at(place));
            }
        }
        None
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        // (the set may change while it is read)
        (
            0,
            Some(self.items.places.get() - self.next.min(self.items.places.get())),
        )
    }
}

impl<'a> IntoIterator for &'a PySet {
    type Item = &'a Obj;
    type IntoIter = Iter<'a>;

    fn into_iter(self) -> Iter<'a> {
        self.iter()
    }
}

#[cfg(debug_assertions)]
pub(crate) mod tests {
    use super::*;
    use rsympy_num::Int;

    fn int(i: i64) -> Obj {
        Obj::Int(Int::from(i))
    }

    fn numbers(s: &PySet) -> Vec<i64> {
        let number = |o: &Obj| match o {
            Obj::Int(i) => i.as_i64().unwrap(),
            _ => unreachable!(),
        };
        s.iter().map(number).collect()
    }

    pub(crate) fn changes_are_seen_by_every_name() {
        let s = PySet::new(vec![int(3), int(5)]);
        let other = s.clone();
        let copy = s.copy();
        for i in 0..100 {
            s.add(int(i));
        }
        assert_eq!(other.len(), 100);
        assert_eq!(numbers(&copy), [3, 5]);
        assert_eq!(numbers(&s)[..4], [3, 5, 0, 1]);
        for i in (0..100).filter(|i| i % 7 > 0) {
            assert!(other.discard(&int(i)));
            assert!(!other.discard(&int(i)));
        }
        assert_eq!(
            numbers(&s),
            [0, 7, 14, 21, 28, 35, 42, 49, 56, 63, 70, 77, 84, 91, 98]
        );
        assert!(s.has(&int(49)) && !s.has(&int(50)));
        s.add(int(50));
        assert!(s.has(&int(50)));
        assert_eq!(other.len(), 16);
        other.clear();
        assert!(s.is_empty() && s.first().is_none() && !s.has(&int(49)));
        s.add(int(49));
        assert_eq!(numbers(&other), [49]);
    }

    pub(crate) fn blocks_have_no_holes() {
        let places: Vec<_> = (0..1000).map(block).collect();
        for w in places.windows(2) {
            let ((a, i), (b, j)) = (w[0], w[1]);
            assert!(a == b && j == i + 1 || b == a + 1 && j == 0 && i + 1 == FIRST_BLOCK << a);
        }
    }
}
