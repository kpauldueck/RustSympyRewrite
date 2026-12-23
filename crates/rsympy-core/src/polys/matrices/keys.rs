//! The sets of row and column numbers that `sdm.py` loops over.
//!
//! The order in which it stores the entries of a row is the order of these
//! sets, so they have to be CPython's. Numbers below 8 stand in their own
//! slot of every table: a set of such numbers is in ascending order, and
//! needs no table.

use rsympy_num::Int;

use crate::py::{PyDict, PyIntSet};

/// A `set` of small ints to which nothing is added after it is made.
#[derive(Clone, Debug)]
pub enum Keys {
    /// Of numbers below 8, as bits.
    Small(u8),
    Big(PyIntSet),
}

fn int(k: usize) -> Int {
    Int::from(k as i64)
}

fn index(k: &Int) -> usize {
    k.as_usize().expect("a row or column number")
}

/// The set as bits if all its numbers are below 8.
fn bits(mut keys: impl Iterator<Item = usize>) -> Option<u8> {
    keys.try_fold(0u8, |b, k| (k < 8).then(|| b | 1 << k))
}

impl Keys {
    /// `set(iterable)`.
    pub fn new(keys: impl Iterator<Item = usize> + Clone) -> Keys {
        match bits(keys.clone()) {
            Some(b) => Keys::Small(b),
            None => Keys::Big(keys.map(int).collect()),
        }
    }

    /// `set(d)` of a plain dict.
    pub fn of<V>(d: &PyDict<usize, V>) -> Keys {
        match bits(d.keys().copied()) {
            Some(b) => Keys::Small(b),
            None => Keys::Big(PyIntSet::from_dict(d.len(), d.keys().copied().map(int))),
        }
    }

    /// `d.keys() & e.keys()`.
    pub fn both<V, W>(d: &PyDict<usize, V>, e: &PyDict<usize, W>) -> Keys {
        if e.len() > d.len() {
            let v: Vec<usize> = d.keys().copied().filter(|k| e.contains_key(k)).collect();
            Keys::new(v.into_iter())
        } else {
            let v: Vec<usize> = e.keys().copied().filter(|k| d.contains_key(k)).collect();
            Keys::new(v.into_iter())
        }
    }

    /// `self & d.keys()`.
    pub fn and_keys<V>(&self, d: &PyDict<usize, V>) -> Keys {
        let v: Vec<usize> = if d.len() <= self.len() {
            d.keys().copied().filter(|k| self.contains(*k)).collect()
        } else {
            let mut v = self.list();
            v.retain(|k| d.contains_key(k));
            v
        };
        Keys::new(v.into_iter())
    }

    pub fn len(&self) -> usize {
        match self {
            Keys::Small(b) => b.count_ones() as usize,
            Keys::Big(s) => s.len(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn contains(&self, k: usize) -> bool {
        match self {
            Keys::Small(b) => k < 8 && b >> k & 1 == 1,
            Keys::Big(s) => s.contains(&int(k)),
        }
    }

    /// `self.remove(k)`.
    pub fn remove(&mut self, k: usize) {
        match self {
            Keys::Small(b) => *b &= !(1 << k),
            Keys::Big(s) => {
                s.discard(&int(k));
            }
        }
    }

    /// The numbers in the order `for k in self` gives them.
    pub fn list(&self) -> Vec<usize> {
        match self {
            Keys::Small(b) => (0..8).filter(|k| b >> k & 1 == 1).collect(),
            Keys::Big(s) => s.iter().map(index).collect(),
        }
    }

    fn table(&self) -> PyIntSet {
        match self {
            Keys::Small(_) => self.list().into_iter().map(int).collect(),
            Keys::Big(s) => s.clone(),
        }
    }

    /// `self & other`.
    pub fn and(&self, other: &Keys) -> Vec<usize> {
        match (self, other) {
            (Keys::Small(a), Keys::Small(b)) => Keys::Small(a & b).list(),
            // (what they share is below 8)
            (Keys::Small(_), s) => {
                let mut v = self.list();
                v.retain(|k| s.contains(*k));
                v
            }
            (_, Keys::Small(_)) => other.and(self),
            (Keys::Big(a), Keys::Big(b)) => a.intersection(b).iter().map(index).collect(),
        }
    }

    /// `self - other`.
    pub fn minus(&self, other: &Keys) -> Vec<usize> {
        match (self, other) {
            (Keys::Small(a), Keys::Small(b)) => Keys::Small(a & !b).list(),
            (Keys::Small(_), s) => {
                let mut v = self.list();
                v.retain(|k| !s.contains(*k));
                v
            }
            (Keys::Big(a), s) => a.difference(&s.table()).iter().map(index).collect(),
        }
    }
}

/// `s & t` with a set that has grown as it went.
pub fn grown_and(s: &PyIntSet, t: &Keys) -> Vec<usize> {
    Keys::Big(s.clone()).and(t)
}

/// `s.add(k)`.
pub fn add(s: &mut PyIntSet, k: usize) {
    s.add(int(k));
}

/// `s.remove(k)`.
pub fn remove(s: &mut PyIntSet, k: usize) {
    s.discard(&int(k));
}

/// The numbers of a set in its order.
pub fn list(s: &PyIntSet) -> Vec<usize> {
    s.iter().map(index).collect()
}
