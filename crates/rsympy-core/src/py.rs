//! Python built-ins whose exact behaviour SymPy's results depend on.
//!
//! - [`PyDict`]: a `dict`, which iterates in insertion order. SymPy builds
//!   many results by iterating dicts (`Add.flatten`'s `terms`,
//!   `Mul.flatten`'s `c_powers`, `factor_terms`), so a Rust `HashMap`
//!   would scramble argument order.
//! - [`PyIntSet`]: a `set` of ints, which iterates in hash-table slot
//!   order (`Add.as_content_primitive` loops over one).
//! - [`repr_str`]: `str.__repr__`, used by `srepr` and the oracle's
//!   expression encoding.
//!
//! `list.sort` lives in [`crate::compare`], next to SymPy's sort keys.

pub use rsympy_num::PyDict;

/// A Python `set` of `int`s, iterating in CPython 3.13's
/// order: by slot in the open-addressing table `setobject.c` builds
/// (`PySet_MINSIZE` 8, `LINEAR_PROBES` 9, `PERTURB_SHIFT` 5, resizing to
/// `used*4` once `fill*5 >= mask*3`). A removed entry leaves a dummy slot
/// with the hash -1, which no int has.
#[derive(Clone, Debug)]
pub struct PyIntSet {
    table: Vec<Option<(rsympy_num::Int, u64)>>,
    fill: usize,
    used: usize,
    /// Where `pop` goes on looking.
    finger: usize,
}

const SET_MINSIZE: usize = 8;
const SET_LINEAR_PROBES: usize = 9;
const SET_PERTURB_SHIFT: u32 = 5;

/// The hash of a dummy slot.
const SET_DUMMY: u64 = u64::MAX;

/// `hash(k)` of a Python int: `|k| mod (2**61 - 1)` with the sign of `k`,
/// and -2 for -1.
pub fn py_int_hash(k: &rsympy_num::Int) -> u64 {
    if let Some(small) = k.as_i64()
        && small.unsigned_abs() < (1 << 61) - 1
    {
        return if small == -1 { -2i64 } else { small } as u64;
    }
    let modulus = rsympy_num::Int::from((1u64 << 61) - 1);
    let h = k
        .abs()
        .py_mod(&modulus)
        .expect("nonzero modulus")
        .as_i64()
        .expect("reduced hash fits");
    match k.is_negative() {
        false => h as u64,
        true if h == 1 => -2i64 as u64,
        true => -h as u64,
    }
}

/// `hash(t)` of a tuple whose items have these hashes (`tuplehash`).
pub fn py_tuple_hash(items: &[u64]) -> u64 {
    const PRIME_1: u64 = 11_400_714_785_074_694_791;
    const PRIME_2: u64 = 14_029_467_366_897_019_727;
    const PRIME_5: u64 = 2_870_177_450_012_600_261;
    let acc = items.iter().fold(PRIME_5, |acc, lane| {
        acc.wrapping_add(lane.wrapping_mul(PRIME_2))
            .rotate_left(31)
            .wrapping_mul(PRIME_1)
    });
    match acc.wrapping_add(items.len() as u64 ^ (PRIME_5 ^ 3_527_539)) {
        u64::MAX => 1_546_275_796,
        h => h,
    }
}

/// `hash(e)` of an expression, if it is the same in every process: that of an
/// Integer or of a Tuple of these. All others hash the name of their class.
pub fn py_expr_hash(e: &crate::Expr) -> Option<u64> {
    if e.is_Integer() {
        return Some(py_int_hash(&e.p()));
    }
    if !e.is_cls(crate::ClassId::Tuple) {
        return None;
    }
    let items: Option<Vec<u64>> = e.args().iter().map(py_expr_hash).collect();
    Some(py_tuple_hash(&items?))
}

/// The order in which a `set` of objects with these hashes gives them, as
/// positions in `hashes`. How the table came about is not known: if that
/// matters, the order is the given one when it is possible, else `None`.
pub fn py_set_order(hashes: &[u64]) -> Option<Vec<usize>> {
    let n = hashes.len();
    let number = |i: usize| rsympy_num::Int::from(i as i64);
    let order = |s: &PyIntSet| -> Vec<usize> {
        let at = s.iter().map(|i| i.as_usize().expect("a position"));
        at.collect()
    };
    let given: Vec<usize> = (0..n).collect();
    let mut found: Vec<Vec<usize>> = vec![];
    for backwards in [false, true] {
        let (mut added, mut copied) = (PyIntSet::new(), PyIntSet::new());
        // (`set(other_set)` makes the table large enough at once)
        if n * 5 >= (SET_MINSIZE - 1) * 3 {
            copied.resize(n * 2);
        }
        for k in 0..n {
            let i = if backwards { n - 1 - k } else { k };
            added.add_hashed(number(i), hashes[i]);
            copied.add_hashed(number(i), hashes[i]);
        }
        found.extend([order(&added), order(&copied)]);
    }
    if found.iter().all(|o| *o == found[0]) {
        found.pop()
    } else {
        found.contains(&given).then_some(given)
    }
}

/// The next slot of the probe sequence: `i = (i*5 + 1 + perturb) & mask`.
fn set_next_slot(i: usize, perturb: &mut u64, mask: usize) -> usize {
    *perturb >>= SET_PERTURB_SHIFT;
    (i.wrapping_mul(5)
        .wrapping_add(1)
        .wrapping_add(*perturb as usize))
        & mask
}

impl Default for PyIntSet {
    fn default() -> Self {
        PyIntSet::new()
    }
}

impl PyIntSet {
    /// `set()`.
    pub fn new() -> Self {
        PyIntSet {
            table: vec![None; SET_MINSIZE],
            fill: 0,
            used: 0,
            finger: 0,
        }
    }

    /// `set(d)` of a `dict` with these `len` keys: the table is made large
    /// enough at once.
    pub fn from_dict(len: usize, keys: impl Iterator<Item = rsympy_num::Int>) -> Self {
        let mut s = PyIntSet::new();
        if len * 5 >= (SET_MINSIZE - 1) * 3 {
            s.resize(len * 2);
        }
        for k in keys {
            s.add(k);
        }
        s
    }

    pub fn len(&self) -> usize {
        self.used
    }

    pub fn is_empty(&self) -> bool {
        self.used == 0
    }

    /// The slot holding `k`, or the first free slot of its probe sequence
    /// (`set_add_entry`'s search; the table always has a free slot).
    fn find(&self, k: &rsympy_num::Int, hash: u64) -> (usize, bool) {
        let (j, found, _) = self.search(k, hash);
        (j, found)
    }

    /// What [`Self::find`] gives, and the last dummy slot the search passed,
    /// which `set_add_entry` uses again.
    fn search(&self, k: &rsympy_num::Int, hash: u64) -> (usize, bool, Option<usize>) {
        let mut dummy = None;
        let mask = self.table.len() - 1;
        let mut i = (hash as usize) & mask;
        let mut perturb = hash;
        loop {
            let probes = if i + SET_LINEAR_PROBES <= mask {
                SET_LINEAR_PROBES
            } else {
                0
            };
            for j in i..=i + probes {
                match &self.table[j] {
                    None => return (j, false, dummy),
                    Some((_, SET_DUMMY)) => dummy = Some(j),
                    Some((key, h)) if *h == hash && key == k => return (j, true, dummy),
                    Some(_) => {}
                }
            }
            i = set_next_slot(i, &mut perturb, mask);
        }
    }

    /// `k in s`.
    pub fn contains(&self, k: &rsympy_num::Int) -> bool {
        self.find(k, py_int_hash(k)).1
    }

    /// `s.discard(k)`: whether it was there.
    pub fn discard(&mut self, k: &rsympy_num::Int) -> bool {
        let (j, found) = self.find(k, py_int_hash(k));
        if found {
            self.table[j] = Some((rsympy_num::Int::from(0), SET_DUMMY));
            self.used -= 1;
        }
        found
    }

    /// `s.add(k)` (`set_add_entry`).
    pub fn add(&mut self, k: rsympy_num::Int) {
        let hash = py_int_hash(&k);
        self.add_hashed(k, hash);
    }

    /// `s.add(o)` for an object with this hash that `k` stands for.
    pub fn add_hashed(&mut self, k: rsympy_num::Int, hash: u64) {
        let (j, found, dummy) = self.search(&k, hash);
        if found {
            return;
        }
        if let Some(j) = dummy {
            self.table[j] = Some((k, hash));
            self.used += 1;
            return;
        }
        self.table[j] = Some((k, hash));
        self.fill += 1;
        self.used += 1;
        let mask = self.table.len() - 1;
        if self.fill * 5 >= mask * 3 {
            self.resize(self.growth());
        }
    }

    fn growth(&self) -> usize {
        self.used * if self.used > 50000 { 2 } else { 4 }
    }

    /// `set_table_resize`: the smallest power-of-two table `> minused`,
    /// refilled in old slot order with `set_insert_clean`.
    fn resize(&mut self, minused: usize) {
        let mut newsize = SET_MINSIZE;
        while newsize <= minused {
            newsize <<= 1;
        }
        if newsize == SET_MINSIZE && self.table.len() == newsize && self.fill == self.used {
            return; // No dummies, so no point doing anything.
        }
        let old = std::mem::replace(&mut self.table, vec![None; newsize]);
        for (k, hash) in old.into_iter().flatten().filter(|(_, h)| *h != SET_DUMMY) {
            self.insert_clean(k, hash);
        }
        self.fill = self.used;
    }

    /// `set_insert_clean`: an entry that is not in the table.
    fn insert_clean(&mut self, k: rsympy_num::Int, hash: u64) {
        let mask = self.table.len() - 1;
        let mut perturb = hash;
        let mut i = (hash as usize) & mask;
        let slot = loop {
            if self.table[i].is_none() {
                break i;
            }
            if i + SET_LINEAR_PROBES <= mask
                && let Some(j) = (i + 1..=i + SET_LINEAR_PROBES).find(|&j| self.table[j].is_none())
            {
                break j;
            }
            i = set_next_slot(i, &mut perturb, mask);
        };
        self.table[slot] = Some((k, hash));
    }

    /// `self.update(other)` with a set (`set_merge`).
    pub fn merge(&mut self, other: &PyIntSet) {
        if other.is_empty() {
            return;
        }
        if (self.fill + other.used) * 5 >= (self.table.len() - 1) * 3 {
            self.resize((self.used + other.used) * 2);
        }
        if self.fill == 0 && self.table.len() == other.table.len() && other.fill == other.used {
            self.table.clone_from(&other.table);
            self.fill = other.fill;
            self.used = other.used;
            return;
        }
        let entries = other
            .table
            .iter()
            .flatten()
            .filter(|(_, h)| *h != SET_DUMMY);
        if self.fill == 0 {
            self.fill = other.used;
            self.used = other.used;
            for (k, hash) in entries {
                self.insert_clean(k.clone(), *hash);
            }
        } else {
            for (k, _) in entries {
                self.add(k.clone());
            }
        }
    }

    /// `self.copy()`.
    pub fn copy(&self) -> PyIntSet {
        let mut out = PyIntSet::new();
        out.merge(self);
        out
    }

    /// `self - other` (`set_difference`).
    pub fn difference(&self, other: &PyIntSet) -> PyIntSet {
        if self.used >> 2 > other.used {
            let mut out = self.copy();
            for k in other.iter() {
                out.discard(k);
            }
            // If more than 1/4th are dummies, then resize them away.
            if out.fill - out.used > (out.table.len() - 1) / 4 {
                out.resize(out.growth());
            }
            return out;
        }
        self.iter()
            .filter(|k| !other.contains(k))
            .cloned()
            .collect()
    }

    /// `self.pop()`; `None` when it is empty.
    pub fn pop(&mut self) -> Option<rsympy_num::Int> {
        if self.is_empty() {
            return None;
        }
        let mask = self.table.len() - 1;
        let mut i = self.finger & mask;
        loop {
            if let Some((_, h)) = &self.table[i]
                && *h != SET_DUMMY
            {
                let entry = self.table[i].replace((rsympy_num::Int::from(0), SET_DUMMY));
                self.used -= 1;
                self.finger = i + 1;
                return entry.map(|(k, _)| k);
            }
            i = if i == mask { 0 } else { i + 1 };
        }
    }

    /// Iteration order (`set_next`: by slot).
    pub fn iter(&self) -> impl Iterator<Item = &rsympy_num::Int> {
        self.table
            .iter()
            .flatten()
            .filter(|(_, h)| *h != SET_DUMMY)
            .map(|(k, _)| k)
    }

    /// `self & other` (`set_intersection`): iterates the smaller set
    /// (`other`, unless it is the larger one) and adds its members that the
    /// other set has.
    pub fn intersection(&self, other: &PyIntSet) -> PyIntSet {
        let (so, other) = if other.len() > self.len() {
            (other, self)
        } else {
            (self, other)
        };
        let mut result = PyIntSet::new();
        for k in other.iter() {
            if so.contains(k) {
                result.add(k.clone());
            }
        }
        result
    }
}

impl FromIterator<rsympy_num::Int> for PyIntSet {
    /// `set(iterable)`: `set_add_key` for each item, in order.
    fn from_iter<I: IntoIterator<Item = rsympy_num::Int>>(iter: I) -> Self {
        let mut s = PyIntSet::new();
        for k in iter {
            s.add(k);
        }
        s
    }
}

/// A string that lives as long as the program, one for each text: for the
/// names of attributes.
pub fn intern(s: &str) -> &'static str {
    static NAMES: std::sync::Mutex<std::collections::BTreeSet<&'static str>> =
        std::sync::Mutex::new(std::collections::BTreeSet::new());
    let mut names = NAMES.lock().expect("no panic while it is held");
    if let Some(n) = names.get(s) {
        return n;
    }
    let n: &'static str = Box::leak(s.to_string().into_boxed_str());
    names.insert(n);
    n
}

/// `repr(s)` for a Python `str`.
pub fn repr_str(s: &str) -> String {
    crate::parsing::pyrepr::str_repr(s)
}

#[cfg(debug_assertions)]
pub(crate) mod tests {
    use super::*;

    pub(crate) fn int_set_iterates_like_cpython() {
        let mk = |v: &[i64]| -> PyIntSet { v.iter().map(|&k| rsympy_num::Int::small(k)).collect() };
        let order = |s: &PyIntSet| s.iter().map(|k| k.as_i64().unwrap()).collect::<Vec<_>>();
        // list(set([...])) and list(set(a) & set(b)) in CPython 3.13
        assert_eq!(order(&mk(&[3, 2, 1])), [1, 2, 3]);
        assert_eq!(order(&mk(&[11, 3])), [3, 11]);
        assert_eq!(order(&mk(&[3, 11])), [11, 3]);
        assert_eq!(order(&mk(&[9, 1, 17])), [9, 1, 17]);
        assert_eq!(order(&mk(&[5, 4, 3, 2, 1, 8])), [1, 2, 3, 4, 5, 8]);
        assert_eq!(order(&mk(&[16, 32, 8, 24])), [16, 8, 32, 24]);
        assert_eq!(order(&mk(&[48, 78, 72, 13, 3, 3])), [3, 72, 13, 78, 48]);
        assert_eq!(
            order(&mk(&[91, 5, 13, 15, 25, 44])),
            [5, 44, 13, 15, 25, 91]
        );
        assert_eq!(
            order(&mk(&[38, 11, 2, 14, 63, 77, 12])),
            [2, 38, 11, 12, 77, 14, 63]
        );
        assert_eq!(order(&mk(&[24, 13, 73, 0, 13, 52])), [0, 73, 13, 52, 24]);
        assert_eq!(
            order(&mk(&[17, 13, 1, 33, 1, 15, 66, 7, 20, 10])),
            [1, 33, 66, 7, 10, 13, 15, 17, 20]
        );
        let (a, b) = (mk(&[5, 13, 21, 2]), mk(&[21, 13, 40, 5, 7, 2, 29]));
        assert_eq!(order(&a.intersection(&b)), [5, 2, 21, 13]);
        assert_eq!(order(&b.intersection(&a)), [5, 2, 21, 13]);
        assert!(a.contains(&rsympy_num::Int::small(21)) && !a.contains(&rsympy_num::Int::small(3)));
    }

    pub(crate) fn repr_matches_python() {
        assert_eq!(repr_str("x"), "'x'");
        assert_eq!(repr_str("it's"), "\"it's\"");
        assert_eq!(repr_str("'\""), "'\\'\"'");
        assert_eq!(repr_str("a\\b\n"), "'a\\\\b\\n'");
        assert_eq!(repr_str("\u{1}\u{a0}α"), "'\\x01\\xa0α'");
    }
}

/// How many times `[x]*n` repeats its item, or how long `list(range(n))` is:
/// none for a negative `n`, never fewer than `n` says.
pub(crate) fn repeats(n: &rsympy_num::Int) -> usize {
    use crate::error::{ErrorKind, not_ported, raise};
    if n.is_negative() {
        return 0;
    }
    match n.as_i64() {
        Some(n) if n < 1 << 27 => n as usize,
        Some(_) => not_ported("a list of this length"),
        None => raise(
            ErrorKind::OverflowError,
            "cannot fit 'int' into an index-sized integer",
        ),
    }
}
