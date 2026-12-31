//! A Python `dict`: a hash map that iterates in insertion order.
//!
//! Many SymPy results depend on the order a dict is walked in, so ports use
//! [`PyDict`] and never `HashMap`. Hashing is Fx, which is fast and has no
//! random seed; the hash values are never visible.

use std::borrow::Borrow;
use std::hash::{Hash, Hasher};

/// FxHash: fast and good enough for dict tables.
#[derive(Default)]
struct Fx(u64);

impl Fx {
    fn mix(&mut self, n: u64) {
        self.0 = (self.0.rotate_left(5) ^ n).wrapping_mul(0x51_7c_c1_b7_27_22_0a_95);
    }
}

impl Hasher for Fx {
    fn write(&mut self, bytes: &[u8]) {
        // (four at a time: monomials in many generators are long)
        let mut rest = bytes;
        if bytes.len() >= 64 {
            let mut lanes = [Fx(1), Fx(2), Fx(3), Fx(4)];
            while let Some((block, more)) = rest.split_first_chunk::<32>() {
                let (words, _) = block.as_chunks::<8>();
                for (lane, word) in lanes.iter_mut().zip(words) {
                    lane.mix(u64::from_le_bytes(*word));
                }
                rest = more;
            }
            for lane in lanes {
                self.mix(lane.finish());
            }
        }
        while let Some((word, more)) = rest.split_first_chunk::<8>() {
            self.mix(u64::from_le_bytes(*word));
            rest = more;
        }
        if !rest.is_empty() {
            let mut word = [0; 8];
            word[..rest.len()].copy_from_slice(rest);
            self.mix(u64::from_le_bytes(word));
        }
    }
    fn write_u8(&mut self, n: u8) {
        self.mix(n.into());
    }
    fn write_u16(&mut self, n: u16) {
        self.mix(n.into());
    }
    fn write_u32(&mut self, n: u32) {
        self.mix(n.into());
    }
    fn write_u64(&mut self, n: u64) {
        self.mix(n);
    }
    fn write_i64(&mut self, n: i64) {
        self.mix(n as u64);
    }
    fn write_usize(&mut self, n: usize) {
        self.mix(n as u64);
    }
    fn finish(&self) -> u64 {
        // the low bits choose the slot; the multiply leaves them weak
        self.0 ^ (self.0 >> 32)
    }
}

fn hash_of<Q: Hash + ?Sized>(k: &Q) -> u64 {
    let mut h = Fx::default();
    k.hash(&mut h);
    h.finish()
}

const EMPTY: u32 = u32::MAX;
const DELETED: u32 = u32::MAX - 1;
/// Up to this many entries a dict is searched from end to end.
const LINEAR: usize = 8;

#[derive(Clone)]
struct Entry<K, V> {
    hash: u64,
    key: K,
    value: V,
}

/// A Python `dict`: a hash map that iterates in insertion order.
///
/// As in Python, assigning to an existing key keeps its position, and a
/// key that is removed and inserted again moves to the end.
#[derive(Clone)]
pub struct PyDict<K, V> {
    entries: Vec<Option<Entry<K, V>>>,
    live: usize,
    /// Open addressing: positions in `entries`. Empty while there are at
    /// most [`LINEAR`] entries.
    table: Vec<u32>,
    /// Slots of `table` that are not [`EMPTY`].
    filled: usize,
}

impl<K: Hash + Eq + Clone, V> Default for PyDict<K, V> {
    fn default() -> Self {
        PyDict::new()
    }
}

impl<K: Hash + Eq + Clone + std::fmt::Debug, V: std::fmt::Debug> std::fmt::Debug for PyDict<K, V> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_map().entries(self.iter()).finish()
    }
}

impl<K: Hash + Eq + Clone, V: PartialEq> PartialEq for PyDict<K, V> {
    /// `dict.__eq__`: the same items, in any order.
    fn eq(&self, other: &Self) -> bool {
        self.live == other.live && self.iter().all(|(k, v)| other.get(k) == Some(v))
    }
}

impl<K: Hash + Eq + Clone, V: Eq> Eq for PyDict<K, V> {}

impl<K: Hash + Eq + Clone, V> PyDict<K, V> {
    pub fn new() -> Self {
        PyDict {
            entries: Vec::new(),
            live: 0,
            table: Vec::new(),
            filled: 0,
        }
    }

    /// Room for `n` entries without growing.
    pub fn with_capacity(n: usize) -> Self {
        let mut d = PyDict::new();
        d.entries.reserve_exact(n);
        if n > LINEAR {
            d.table = vec![EMPTY; (n * 4 / 3 + 1).next_power_of_two()];
        }
        d
    }

    pub fn len(&self) -> usize {
        self.live
    }

    pub fn is_empty(&self) -> bool {
        self.live == 0
    }

    pub fn clear(&mut self) {
        *self = PyDict::new();
    }

    fn find<Q>(&self, hash: u64, k: &Q) -> Option<usize>
    where
        K: Borrow<Q>,
        Q: Eq + ?Sized,
    {
        let hit = |i: usize| {
            let e = self.entries[i].as_ref()?;
            (e.hash == hash && e.key.borrow() == k).then_some(i)
        };
        if self.table.is_empty() {
            return (0..self.entries.len()).find_map(hit);
        }
        self.slot(hash, |i| hit(i).is_some())
            .map(|s| self.table[s] as usize)
    }

    /// The slot of `table` whose entry satisfies `hit`.
    fn slot(&self, hash: u64, hit: impl Fn(usize) -> bool) -> Option<usize> {
        let mask = self.table.len() - 1;
        let mut s = hash as usize & mask;
        loop {
            match self.table[s] {
                EMPTY => return None,
                DELETED => {}
                i if hit(i as usize) => return Some(s),
                _ => {}
            }
            s = (s + 1) & mask;
        }
    }

    /// Lays the table out again, dropping removed entries.
    fn rebuild(&mut self) {
        self.entries.retain(Option::is_some);
        self.table.clear();
        self.filled = 0;
        if self.entries.len() < LINEAR {
            return;
        }
        let size = (self.entries.len() * 4).next_power_of_two();
        self.table.resize(size, EMPTY);
        for i in 0..self.entries.len() {
            let hash = self.entries[i].as_ref().expect("retained").hash;
            self.put(hash, i);
        }
    }

    fn put(&mut self, hash: u64, i: usize) {
        let mask = self.table.len() - 1;
        let mut s = hash as usize & mask;
        while self.table[s] != EMPTY {
            s = (s + 1) & mask;
        }
        self.table[s] = u32::try_from(i).expect("fewer than 2**32 entries");
        self.filled += 1;
    }

    fn push(&mut self, hash: u64, key: K, value: V) -> usize {
        let full = if self.table.is_empty() {
            self.entries.len() >= LINEAR
        } else {
            (self.filled + 1) * 4 > self.table.len() * 3
        };
        if full {
            self.rebuild();
        }
        let i = self.entries.len();
        self.entries.push(Some(Entry { hash, key, value }));
        self.live += 1;
        if !self.table.is_empty() {
            self.put(hash, i);
        }
        i
    }

    pub fn contains_key<Q>(&self, k: &Q) -> bool
    where
        K: Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        self.find(hash_of(k), k).is_some()
    }

    /// `d.get(k)`.
    pub fn get<Q>(&self, k: &Q) -> Option<&V>
    where
        K: Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        let i = self.find(hash_of(k), k)?;
        self.entries[i].as_ref().map(|e| &e.value)
    }

    pub fn get_mut<Q>(&mut self, k: &Q) -> Option<&mut V>
    where
        K: Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        let i = self.find(hash_of(k), k)?;
        self.entries[i].as_mut().map(|e| &mut e.value)
    }

    /// `d[k] = v`. Returns the old value; an existing key keeps its place.
    pub fn insert(&mut self, k: K, v: V) -> Option<V> {
        let hash = hash_of(&k);
        if let Some(i) = self.find(hash, &k) {
            let slot = self.entries[i].as_mut().expect("indexed entry");
            return Some(std::mem::replace(&mut slot.value, v));
        }
        self.push(hash, k, v);
        None
    }

    /// `d.setdefault(k, default())`, returning the stored value.
    pub fn setdefault_with(&mut self, k: K, default: impl FnOnce() -> V) -> &mut V {
        let hash = hash_of(&k);
        let i = match self.find(hash, &k) {
            Some(i) => i,
            None => self.push(hash, k, default()),
        };
        &mut self.entries[i].as_mut().expect("indexed entry").value
    }

    /// `d.pop(k, None)` / `del d[k]`.
    pub fn remove<Q>(&mut self, k: &Q) -> Option<V>
    where
        K: Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        let i = self.find(hash_of(k), k)?;
        let e = self.take(i);
        if self.entries.len() > 32 && self.live * 2 < self.entries.len() {
            self.rebuild();
        }
        Some(e.value)
    }

    /// Removes entry `i`, which is there.
    fn take(&mut self, i: usize) -> Entry<K, V> {
        let hash = self.entries[i].as_ref().expect("indexed entry").hash;
        if !self.table.is_empty() {
            let s = self.slot(hash, |j| j == i).expect("indexed entry");
            self.table[s] = DELETED;
        }
        self.live -= 1;
        self.entries[i].take().expect("indexed entry")
    }

    /// `d.items()`, in insertion order.
    pub fn iter(&self) -> impl Iterator<Item = (&K, &V)> {
        self.entries.iter().flatten().map(|e| (&e.key, &e.value))
    }

    pub fn iter_mut(&mut self) -> impl Iterator<Item = (&K, &mut V)> {
        self.entries
            .iter_mut()
            .flatten()
            .map(|e| (&e.key, &mut e.value))
    }

    /// `d.keys()`.
    pub fn keys(&self) -> impl Iterator<Item = &K> {
        self.iter().map(|(k, _)| k)
    }

    /// `d.values()`.
    pub fn values(&self) -> impl Iterator<Item = &V> {
        self.iter().map(|(_, v)| v)
    }

    /// `d.popitem()`: removes and returns the last-inserted item.
    pub fn popitem(&mut self) -> Option<(K, V)> {
        while self.entries.last().is_some_and(Option::is_none) {
            self.entries.pop();
        }
        let e = self.take(self.entries.len().checked_sub(1)?);
        self.entries.pop();
        Some((e.key, e.value))
    }
}

/// The items of a [`PyDict`], in order.
pub struct IntoIter<K, V>(std::iter::Flatten<std::vec::IntoIter<Option<Entry<K, V>>>>);

impl<K, V> Iterator for IntoIter<K, V> {
    type Item = (K, V);
    fn next(&mut self) -> Option<(K, V)> {
        self.0.next().map(|e| (e.key, e.value))
    }
}

impl<K: Hash + Eq + Clone, V> IntoIterator for PyDict<K, V> {
    type Item = (K, V);
    type IntoIter = IntoIter<K, V>;
    fn into_iter(self) -> Self::IntoIter {
        IntoIter(self.entries.into_iter().flatten())
    }
}

impl<K: Hash + Eq + Clone, V> std::ops::Index<&K> for PyDict<K, V> {
    type Output = V;

    /// `d[k]` for a key that is there.
    fn index(&self, k: &K) -> &V {
        self.get(k).expect("a key of the dict")
    }
}

impl<K: Hash + Eq + Clone, V> Extend<(K, V)> for PyDict<K, V> {
    /// `d.update(items)`.
    fn extend<I: IntoIterator<Item = (K, V)>>(&mut self, items: I) {
        for (k, v) in items {
            self.insert(k, v);
        }
    }
}

impl<K: Hash + Eq + Clone, V> FromIterator<(K, V)> for PyDict<K, V> {
    /// `dict(pairs)`: a later duplicate key overwrites the value in place.
    fn from_iter<I: IntoIterator<Item = (K, V)>>(iter: I) -> Self {
        let iter = iter.into_iter();
        let mut d = PyDict::with_capacity(iter.size_hint().0);
        for (k, v) in iter {
            d.insert(k, v);
        }
        d
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn keeps_insertion_order() {
        let mut d: PyDict<&str, i32> = PyDict::new();
        d.insert("b", 1);
        d.insert("a", 2);
        d.insert("b", 3);
        assert_eq!(d.iter().collect::<Vec<_>>(), [(&"b", &3), (&"a", &2)]);
        d.remove("b");
        d.insert("b", 4);
        assert_eq!(d.keys().copied().collect::<Vec<_>>(), ["a", "b"]);
        assert_eq!(d.popitem(), Some(("b", 4)));
    }

    #[test]
    fn agrees_with_a_list_of_pairs() {
        let mut d: PyDict<u64, u64> = PyDict::new();
        let mut l: Vec<(u64, u64)> = Vec::new();
        let mut x = 1u64;
        for _ in 0..20000 {
            x = x
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            let (k, op) = ((x >> 40) % 300, (x >> 60) % 8);
            match op {
                0..=3 => {
                    d.insert(k, x);
                    match l.iter_mut().find(|p| p.0 == k) {
                        Some(p) => p.1 = x,
                        None => l.push((k, x)),
                    }
                }
                4..=6 => {
                    let i = l.iter().position(|p| p.0 == k);
                    assert_eq!(d.remove(&k), i.map(|i| l.remove(i).1));
                }
                _ => assert_eq!(d.popitem(), l.pop()),
            }
            assert_eq!(d.len(), l.len());
            assert_eq!(d.get(&k), l.iter().find(|p| p.0 == k).map(|p| &p.1));
        }
        assert_eq!(d.into_iter().collect::<Vec<_>>(), l);
    }
}
