//! `hash()` and `set` as CPython 3.13 computes and orders them under
//! `PYTHONHASHSEED=0`.
//!
//! SymPy iterates sets of expressions in a few places where the order shows
//! in the answer (the models of [`crate::logic::inference::satisfiable`],
//! the clauses of a CNF). Python seeds the hash of a `str` at random, so
//! there SymPy gives one of several right answers. rsympy gives the one that
//! SymPy gives under seed 0, the seed of every recorded answer: [`expr_hash`]
//! is `hash(e)` and [`PySet`] a `set` with its table, bit by bit.
//!
//! What this cannot reproduce is a set's own history: rsympy does not store
//! an `And`'s `_argset`, so it is rebuilt from the args in their order.

use std::rc::Rc;

use rsympy_num::Int;

use crate::expr::{Data, Expr};
use crate::generated::ClassId as C;

// ---------------------------------------------------------------------------
// hash()

/// `hash(None)`.
pub const HASH_NONE: i64 = 0xfca8_6420;

/// -1 is the error value of C's hash functions.
fn no_minus_one(h: i64) -> i64 {
    if h == -1 { -2 } else { h }
}

/// `hash(s)` for a `str`: SipHash-1-3 of its internal buffer (1, 2 or 4
/// bytes a character, by the widest), with a zero key.
pub fn str_hash(s: &str) -> i64 {
    if s.is_empty() {
        return 0;
    }
    let widest = s.chars().max().expect("not empty") as u32;
    let bytes: Vec<u8> = match widest {
        ..=0xff => s.chars().map(|c| c as u32 as u8).collect(),
        0x100..=0xffff => s
            .chars()
            .flat_map(|c| (c as u32 as u16).to_le_bytes())
            .collect(),
        _ => s.chars().flat_map(|c| (c as u32).to_le_bytes()).collect(),
    };
    no_minus_one(siphash13(&bytes) as i64)
}

fn siphash13(src: &[u8]) -> u64 {
    fn round(v: &mut [u64; 4]) {
        v[0] = v[0].wrapping_add(v[1]);
        v[2] = v[2].wrapping_add(v[3]);
        v[1] = v[1].rotate_left(13) ^ v[0];
        v[3] = v[3].rotate_left(16) ^ v[2];
        v[0] = v[0].rotate_left(32);
        v[2] = v[2].wrapping_add(v[1]);
        v[0] = v[0].wrapping_add(v[3]);
        v[1] = v[1].rotate_left(17) ^ v[2];
        v[3] = v[3].rotate_left(21) ^ v[0];
        v[2] = v[2].rotate_left(32);
    }
    let mut v = [
        0x736f_6d65_7073_6575,
        0x646f_7261_6e64_6f6d,
        0x6c79_6765_6e65_7261,
        0x7465_6462_7974_6573,
    ];
    let mut chunks = src.chunks_exact(8);
    for c in &mut chunks {
        let m = u64::from_le_bytes(c.try_into().expect("eight bytes"));
        v[3] ^= m;
        round(&mut v);
        v[0] ^= m;
    }
    let mut last = [0u8; 8];
    let rest = chunks.remainder();
    last[..rest.len()].copy_from_slice(rest);
    let b = u64::from_le_bytes(last) | (src.len() as u64) << 56;
    v[3] ^= b;
    round(&mut v);
    v[0] ^= b;
    v[2] ^= 0xff;
    for _ in 0..3 {
        round(&mut v);
    }
    v[0] ^ v[1] ^ v[2] ^ v[3]
}

/// `hash(n)` for an `int`: its residue modulo 2**61 - 1, with its sign.
pub fn int_hash(n: &Int) -> i64 {
    let modulus = Int::from((1u64 << 61) - 1);
    let r = n
        .abs()
        .py_mod(&modulus)
        .expect("nonzero modulus")
        .as_i64()
        .expect("reduced");
    no_minus_one(if n.is_negative() { -r } else { r })
}

/// `hash(x)` for a finite `float`: that of the rational number it is.
fn float_hash(x: f64) -> i64 {
    if x == 0.0 {
        return 0;
    }
    let bits = x.abs().to_bits();
    let (biased, frac) = ((bits >> 52) as i64, bits & ((1 << 52) - 1));
    // |x| = m * 2**e
    let (m, e) = if biased == 0 {
        (frac, -1074)
    } else {
        (frac | 1 << 52, biased - 1075)
    };
    // 2 has order 61 modulo 2**61 - 1: multiplying rotates the 61 bits
    let shift = e.rem_euclid(61) as u32;
    let modulus = (1u64 << 61) - 1;
    let m = m % modulus;
    let r = ((m << shift) & modulus) | if shift == 0 { 0 } else { m >> (61 - shift) };
    let r = if r == modulus { 0 } else { r } as i64;
    no_minus_one(if x < 0.0 { -r } else { r })
}

/// `hash(t)` for a `tuple` of items with these hashes.
pub fn tuple_hash(items: impl IntoIterator<Item = i64>) -> i64 {
    const P1: u64 = 11_400_714_785_074_694_791;
    const P2: u64 = 14_029_467_366_897_019_727;
    const P5: u64 = 2_870_177_450_012_600_261;
    let mut acc = P5;
    let mut len = 0u64;
    for lane in items {
        acc = acc.wrapping_add((lane as u64).wrapping_mul(P2));
        acc = acc.rotate_left(31).wrapping_mul(P1);
        len += 1;
    }
    acc = acc.wrapping_add(len ^ (P5 ^ 3_527_539));
    if acc == u64::MAX {
        return 1_546_275_796;
    }
    acc as i64
}

/// `hash(s)` for a `frozenset` of items with these hashes.
pub fn frozenset_hash(items: impl IntoIterator<Item = i64>) -> i64 {
    let mut hash = 0u64;
    let mut len = 0u64;
    for h in items {
        let h = h as u64;
        hash ^= ((h ^ 89_869_747) ^ (h << 16)).wrapping_mul(3_644_798_167);
        len += 1;
    }
    hash ^= (len + 1).wrapping_mul(1_927_868_237);
    hash ^= (hash >> 11) ^ (hash >> 25);
    hash = hash.wrapping_mul(69_069).wrapping_add(907_133_923);
    if hash == u64::MAX {
        hash = 590_923_713;
    }
    hash as i64
}

/// `hash(e)`, that is `e.__hash__()`; `None` for the classes whose
/// `_hashable_content` is not modelled here.
pub fn expr_hash(e: &Expr) -> Option<i64> {
    let args = |name: Option<&str>| -> Option<i64> {
        let mut items = Vec::with_capacity(e.args().len() + 1);
        items.extend(name.map(str_hash));
        for a in e.args() {
            items.push(expr_hash(a)?);
        }
        Some(tuple_hash(items))
    };
    let name = || str_hash(e.class_name());
    match e.data() {
        Data::None => match e.cls() {
            C::BooleanTrue => Some(1),
            C::BooleanFalse => Some(0),
            C::Reals => expr_hash(&crate::sets::whole_interval()),
            C::Tuple | C::ExprCondPair => args(None),
            // its _args are (FiniteSet(*argset),)
            C::Equivalent => {
                let mut items = vec![str_hash("FiniteSet")];
                for a in crate::compare::ordered(e.args().to_vec()) {
                    items.push(expr_hash(&a)?);
                }
                Some(tuple_hash([name(), tuple_hash(items)]))
            }
            C::Dict => None,
            _ if e.class_name().starts_with("Indexed") => None,
            _ => args(Some(e.class_name())),
        },
        Data::Int(i) => Some(int_hash(i)),
        Data::Rat(r) => Some(tuple_hash([
            name(),
            int_hash(r.numer()),
            int_hash(r.denom()),
        ])),
        Data::Float(..) => {
            let x = crate::numbers::number_float(e);
            x.is_finite().then(|| float_hash(x))
        }
        Data::Sym(s) => {
            if e.is_Wild() {
                return None;
            }
            let mut facts: Vec<(&str, bool)> = s
                .assumptions0
                .items(false)
                .into_iter()
                .map(|(f, v)| (f.name(), v.expect("no None")))
                .collect();
            facts.sort_unstable();
            let mut items = vec![name(), str_hash(&s.name)];
            items.extend(
                facts
                    .into_iter()
                    .map(|(f, v)| tuple_hash([str_hash(f), i64::from(v)])),
            );
            items.extend(s.dummy_index.map(|i| int_hash(&Int::from(i))));
            Some(tuple_hash(items))
        }
        Data::Str(s) => Some(tuple_hash([name(), str_hash(s)])),
        Data::Undef(_) => args(Some(e.class_name())),
        _ => None,
    }
}

/// `hash(self)`. An expression [`expr_hash`] does not know has a number of
/// rsympy's own instead.
pub trait PyHash {
    fn py_hash(&self) -> i64;
}

impl PyHash for i64 {
    /// For an int below 2**61 - 1.
    fn py_hash(&self) -> i64 {
        no_minus_one(*self)
    }
}

impl PyHash for Expr {
    fn py_hash(&self) -> i64 {
        expr_hash(self).unwrap_or_else(|| self.hash_value() as i64)
    }
}

// ---------------------------------------------------------------------------
// set

#[derive(Clone, Debug)]
enum Slot<K> {
    Empty,
    /// What a removed item leaves.
    Dummy,
    Used(K, i64),
}

const MINSIZE: usize = 8;
const LINEAR_PROBES: usize = 9;

/// A Python `set` (`Objects/setobject.c`), which iterates in the order of
/// its hash table's slots.
#[derive(Clone, Debug)]
pub struct PySet<K> {
    table: Vec<Slot<K>>,
    /// Slots used and dummies.
    fill: usize,
    used: usize,
    /// Where `pop` looks first.
    finger: usize,
}

impl<K> Default for PySet<K> {
    fn default() -> Self {
        PySet {
            table: (0..MINSIZE).map(|_| Slot::Empty).collect(),
            fill: 0,
            used: 0,
            finger: 0,
        }
    }
}

impl<K: PyHash + Eq + Clone> PySet<K> {
    /// `set()`.
    pub fn new() -> Self {
        Self::default()
    }

    pub fn len(&self) -> usize {
        self.used
    }

    pub fn is_empty(&self) -> bool {
        self.used == 0
    }

    fn mask(&self) -> usize {
        self.table.len() - 1
    }

    /// The items in iteration order.
    pub fn iter(&self) -> impl Iterator<Item = &K> {
        self.entries().map(|(k, _)| k)
    }

    fn entries(&self) -> impl Iterator<Item = (&K, i64)> {
        self.table.iter().filter_map(|s| match s {
            Slot::Used(k, h) => Some((k, *h)),
            _ => None,
        })
    }

    /// The slot of `k`, or else the empty slot its search ends at.
    fn find(&self, k: &K, hash: i64) -> (usize, bool) {
        let (i, found, _) = self.search(k, hash);
        (i, found)
    }

    /// What [`Self::find`] gives, and the last dummy the search passed, which
    /// is where `set_add_entry` puts a new item.
    fn search(&self, k: &K, hash: i64) -> (usize, bool, Option<usize>) {
        let mut dummy = None;
        let mask = self.mask();
        let mut perturb = hash as u64;
        let mut i = perturb as usize & mask;
        loop {
            let last = if i + LINEAR_PROBES <= mask {
                i + LINEAR_PROBES
            } else {
                i
            };
            for j in i..=last {
                match &self.table[j] {
                    Slot::Empty => return (j, false, dummy),
                    Slot::Used(key, h) if *h == hash && key == k => {
                        return (j, true, dummy);
                    }
                    Slot::Dummy => dummy = Some(j),
                    Slot::Used(..) => {}
                }
            }
            i = next_slot(i, &mut perturb, mask);
        }
    }

    /// `k in s`.
    pub fn contains(&self, k: &K) -> bool {
        self.used > 0 && self.find(k, k.py_hash()).1
    }

    /// `s.add(k)`.
    pub fn add(&mut self, k: K) {
        let hash = k.py_hash();
        self.add_entry(k, hash);
    }

    fn add_entry(&mut self, k: K, hash: i64) {
        let (i, found, dummy) = self.search(&k, hash);
        if found {
            return;
        }
        if let Some(i) = dummy {
            self.table[i] = Slot::Used(k, hash);
            self.used += 1;
            return;
        }
        self.table[i] = Slot::Used(k, hash);
        self.fill += 1;
        self.used += 1;
        if self.fill * 5 >= self.mask() * 3 {
            self.resize(self.growth());
        }
    }

    fn growth(&self) -> usize {
        self.used * if self.used > 50000 { 2 } else { 4 }
    }

    /// `set_table_resize(so, minused)`.
    fn resize(&mut self, minused: usize) {
        let mut size = MINSIZE;
        while size <= minused {
            size <<= 1;
        }
        if size == MINSIZE && self.table.len() == MINSIZE && self.fill == self.used {
            return; // no dummies, so no point doing anything
        }
        let table = (0..size).map(|_| Slot::Empty).collect();
        for s in std::mem::replace(&mut self.table, table) {
            if let Slot::Used(k, h) = s {
                self.insert_clean(k, h);
            }
        }
        self.fill = self.used;
    }

    /// `set_insert_clean`: the item is new and there are no dummies.
    fn insert_clean(&mut self, k: K, hash: i64) {
        let mask = self.mask();
        let mut perturb = hash as u64;
        let mut i = perturb as usize & mask;
        loop {
            let last = if i + LINEAR_PROBES <= mask {
                i + LINEAR_PROBES
            } else {
                i
            };
            if let Some(j) = (i..=last).find(|&j| matches!(self.table[j], Slot::Empty)) {
                self.table[j] = Slot::Used(k, hash);
                return;
            }
            i = next_slot(i, &mut perturb, mask);
        }
    }

    /// `s.discard(k)`; whether it was there.
    pub fn discard(&mut self, k: &K) -> bool {
        let (i, found) = self.find(k, k.py_hash());
        if found {
            self.table[i] = Slot::Dummy;
            self.used -= 1;
        }
        found
    }

    /// `s.pop()`; `None`: `KeyError`.
    pub fn pop(&mut self) -> Option<K> {
        if self.used == 0 {
            return None;
        }
        let mut i = self.finger & self.mask();
        while !matches!(self.table[i], Slot::Used(..)) {
            i = (i + 1) & self.mask();
        }
        self.used -= 1;
        self.finger = i + 1;
        match std::mem::replace(&mut self.table[i], Slot::Dummy) {
            Slot::Used(k, _) => Some(k),
            _ => None,
        }
    }

    /// `s |= other` (`set_merge`).
    pub fn update(&mut self, other: &PySet<K>) {
        if other.used == 0 {
            return;
        }
        if (self.fill + other.used) * 5 >= self.mask() * 3 {
            self.resize((self.used + other.used) * 2);
        }
        if self.fill == 0 && self.mask() == other.mask() && other.fill == other.used {
            self.table = other.table.clone();
            self.fill = other.fill;
            self.used = other.used;
        } else if self.fill == 0 {
            self.fill = other.used;
            self.used = other.used;
            for (k, h) in other.entries() {
                self.insert_clean(k.clone(), h);
            }
        } else {
            for (k, h) in other.entries() {
                self.add_entry(k.clone(), h);
            }
        }
    }

    /// Whether each item is in the first slot of its hash, so that the same
    /// items added in any other order would iterate in this one too.
    pub fn is_settled(&self) -> bool {
        let home = |(i, s): (usize, &Slot<K>)| match s {
            Slot::Used(_, h) => *h as usize & self.mask() == i,
            _ => true,
        };
        self.table.iter().enumerate().all(home)
    }

    /// `s.copy()` or `set(s)`: the table is not always the same.
    pub fn copy(&self) -> PySet<K> {
        let mut out = PySet::new();
        out.update(self);
        out
    }

    /// `s | other`.
    pub fn union(&self, other: &PySet<K>) -> PySet<K> {
        let mut out = self.copy();
        out.update(other);
        out
    }

    /// `s & other`.
    pub fn intersection(&self, other: &PySet<K>) -> PySet<K> {
        let (large, small) = if other.used > self.used {
            (other, self)
        } else {
            (self, other)
        };
        let mut out = PySet::new();
        for (k, h) in small.entries() {
            if large.find(k, h).1 {
                out.add_entry(k.clone(), h);
            }
        }
        out
    }

    /// `s - other`.
    pub fn difference(&self, other: &PySet<K>) -> PySet<K> {
        if self.used >> 2 > other.used {
            let mut out = self.copy();
            out.difference_update(other);
            return out;
        }
        let mut out = PySet::new();
        for (k, h) in self.entries() {
            if !other.find(k, h).1 {
                out.add_entry(k.clone(), h);
            }
        }
        out
    }

    /// `s -= other`.
    pub fn difference_update(&mut self, other: &PySet<K>) {
        if other.used >> 3 > self.used {
            let common = self.intersection(other);
            for k in common.iter() {
                self.discard(k);
            }
        } else {
            for k in other.iter() {
                self.discard(k);
            }
        }
        // If more than 1/4th are dummies, then resize them away.
        if self.fill - self.used > self.mask() / 4 {
            self.resize(self.growth());
        }
    }

    /// `s <= other`.
    fn is_subset(&self, other: &PySet<K>) -> bool {
        self.used <= other.used && self.entries().all(|(k, h)| other.find(k, h).1)
    }
}

/// The slot after `i` in the sequence of a hash.
fn next_slot(i: usize, perturb: &mut u64, mask: usize) -> usize {
    *perturb >>= 5;
    i.wrapping_mul(5)
        .wrapping_add(1)
        .wrapping_add(*perturb as usize)
        & mask
}

impl<K: PyHash + Eq + Clone> FromIterator<K> for PySet<K> {
    /// `set(iterable)` of anything but a set or a dict.
    fn from_iter<I: IntoIterator<Item = K>>(iter: I) -> Self {
        let mut s = PySet::new();
        for k in iter {
            s.add(k);
        }
        s
    }
}

impl<K: PyHash + Eq + Clone> PartialEq for PySet<K> {
    fn eq(&self, other: &Self) -> bool {
        self.used == other.used && self.is_subset(other)
    }
}

impl<K: PyHash + Eq + Clone> Eq for PySet<K> {}

/// A `frozenset`.
#[derive(Clone, Debug)]
pub struct FrozenSet<K> {
    set: Rc<PySet<K>>,
    hash: i64,
}

impl<K: PyHash + Eq + Clone> From<PySet<K>> for FrozenSet<K> {
    /// A set that will not change any more, as a frozenset with the same
    /// table. (`frozenset(s)` for a set `s` is that of `s.copy()`.)
    fn from(set: PySet<K>) -> Self {
        let hash = frozenset_hash(set.entries().map(|(_, h)| h));
        FrozenSet {
            set: Rc::new(set),
            hash,
        }
    }
}

impl<K> std::ops::Deref for FrozenSet<K> {
    type Target = PySet<K>;
    fn deref(&self) -> &PySet<K> {
        &self.set
    }
}

impl<K: PyHash + Eq + Clone> PartialEq for FrozenSet<K> {
    fn eq(&self, other: &Self) -> bool {
        self.hash == other.hash && self.set == other.set
    }
}

impl<K: PyHash + Eq + Clone> Eq for FrozenSet<K> {}

impl<K> PyHash for FrozenSet<K> {
    fn py_hash(&self) -> i64 {
        self.hash
    }
}
