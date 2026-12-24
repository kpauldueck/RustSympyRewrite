//! Python's `set`, for the places where SymPy takes "the next" item of one.
//!
//! The order of a set of ints, or of tuples of ints, does not depend on the
//! hash seed: it follows from the hashes and from how the table grew. This
//! is `Objects/setobject.c` of CPython 3.13.

const LINEAR_PROBES: usize = 9;
const PERTURB_SHIFT: u32 = 5;
const MINSIZE: usize = 8;

/// `hash(v)`.
pub trait PyHash {
    fn py_hash(&self) -> u64;
}

impl PyHash for usize {
    fn py_hash(&self) -> u64 {
        *self as u64 % ((1 << 61) - 1)
    }
}

/// The hash of a tuple of these.
impl<T: PyHash> PyHash for Vec<T> {
    fn py_hash(&self) -> u64 {
        tuple_hash(self.iter().map(T::py_hash))
    }
}

/// The hash of a pair.
impl<A: PyHash, B: PyHash> PyHash for (A, B) {
    fn py_hash(&self) -> u64 {
        tuple_hash([self.0.py_hash(), self.1.py_hash()].into_iter())
    }
}

/// The hash of a tuple, from those of its items (`tuple_hash`).
fn tuple_hash(items: impl ExactSizeIterator<Item = u64>) -> u64 {
    const P1: u64 = 11400714785074694791;
    const P2: u64 = 14029467366897019727;
    const P5: u64 = 2870177450012600261;
    let mut acc = P5;
    let len = items.len();
    for x in items {
        acc = acc.wrapping_add(x.wrapping_mul(P2));
        acc = acc.rotate_left(31).wrapping_mul(P1);
    }
    acc = acc.wrapping_add(len as u64 ^ (P5 ^ 3527539));
    if acc == u64::MAX { 1546275796 } else { acc }
}

#[derive(Clone)]
enum Slot<T> {
    Empty,
    Dummy,
    Full(u64, T),
}

#[derive(Clone)]
pub struct PySet<T> {
    table: Vec<Slot<T>>,
    fill: usize,
    used: usize,
    finger: usize,
}

impl<T: PyHash + Eq + Clone> Default for PySet<T> {
    fn default() -> Self {
        PySet::new()
    }
}

/// `set(iterable)` for one that is no set.
impl<T: PyHash + Eq + Clone> FromIterator<T> for PySet<T> {
    fn from_iter<I: IntoIterator<Item = T>>(items: I) -> Self {
        let mut s = PySet::new();
        for x in items {
            s.add(x);
        }
        s
    }
}

impl<T: PyHash + Eq + Clone> PySet<T> {
    pub fn new() -> Self {
        PySet {
            table: vec![Slot::Empty; MINSIZE],
            fill: 0,
            used: 0,
            finger: 0,
        }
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

    /// The place of the item, or else (`Err`) the first empty one, and the
    /// last that a removed item left on the way there.
    fn find(&self, x: &T, hash: u64) -> Result<usize, (usize, Option<usize>)> {
        let mut dummy = None;
        let mask = self.mask();
        let mut perturb = hash;
        let mut i = hash as usize & mask;
        loop {
            let probes = if i + LINEAR_PROBES <= mask {
                LINEAR_PROBES
            } else {
                0
            };
            for j in i..=i + probes {
                match &self.table[j] {
                    Slot::Empty => return Err((j, dummy)),
                    Slot::Full(h, y) if *h == hash && y == x => return Ok(j),
                    Slot::Full(..) => {}
                    Slot::Dummy => dummy = Some(j),
                }
            }
            perturb >>= PERTURB_SHIFT;
            i = (i.wrapping_mul(5).wrapping_add(1)).wrapping_add(perturb as usize) & mask;
        }
    }

    pub fn contains(&self, x: &T) -> bool {
        self.find(x, x.py_hash()).is_ok()
    }

    pub fn add(&mut self, x: T) {
        let hash = x.py_hash();
        if let Err((j, dummy)) = self.find(&x, hash) {
            self.used += 1;
            if let Some(j) = dummy {
                self.table[j] = Slot::Full(hash, x);
                return;
            }
            self.table[j] = Slot::Full(hash, x);
            self.fill += 1;
            if self.fill * 5 >= self.mask() * 3 {
                let least = if self.used > 50000 { 2 } else { 4 };
                self.resize(self.used * least);
            }
        }
    }

    /// `set_table_resize`.
    fn resize(&mut self, least: usize) {
        let mut size = MINSIZE;
        while size <= least {
            size <<= 1;
        }
        let old = std::mem::replace(&mut self.table, vec![Slot::Empty; size]);
        self.fill = self.used;
        for slot in old {
            if let Slot::Full(h, x) = slot {
                self.insert_clean(h, x);
            }
        }
    }

    /// `set_insert_clean`: into a table without dummies that lacks `x`.
    fn insert_clean(&mut self, hash: u64, x: T) {
        if let Err((j, _)) = self.find(&x, hash) {
            self.table[j] = Slot::Full(hash, x);
        }
    }

    pub fn discard(&mut self, x: &T) {
        if let Ok(j) = self.find(x, x.py_hash()) {
            self.table[j] = Slot::Dummy;
            self.used -= 1;
        }
    }

    pub fn pop(&mut self) -> Option<T> {
        if self.used == 0 {
            return None;
        }
        let mut i = self.finger & self.mask();
        while !matches!(self.table[i], Slot::Full(..)) {
            i = if i == self.mask() { 0 } else { i + 1 };
        }
        let slot = std::mem::replace(&mut self.table[i], Slot::Dummy);
        self.used -= 1;
        self.finger = i + 1;
        match slot {
            Slot::Full(_, x) => Some(x),
            _ => None,
        }
    }

    pub fn iter(&self) -> impl Iterator<Item = &T> {
        self.table.iter().filter_map(|s| match s {
            Slot::Full(_, x) => Some(x),
            _ => None,
        })
    }

    pub fn to_vec(&self) -> Vec<T> {
        self.iter().cloned().collect()
    }

    /// `self.update(other)` for a set (`set_merge`).
    pub fn update(&mut self, other: &PySet<T>) {
        if other.used == 0 {
            return;
        }
        if (self.fill + other.used) * 5 >= self.mask() * 3 {
            self.resize((self.used + other.used) * 2);
        }
        if self.fill == 0 {
            if self.mask() == other.mask() && other.fill == other.used {
                self.table = other.table.clone();
            } else {
                for slot in &other.table {
                    if let Slot::Full(h, x) = slot {
                        self.insert_clean(*h, x.clone());
                    }
                }
            }
            self.fill = other.used;
            self.used = other.used;
            return;
        }
        for x in other.iter() {
            self.add(x.clone());
        }
    }

    /// `self.copy()`.
    pub fn copy(&self) -> PySet<T> {
        let mut s = PySet::new();
        s.update(self);
        s
    }

    /// `self | other`.
    pub fn union(&self, other: &PySet<T>) -> PySet<T> {
        let mut s = self.copy();
        s.update(other);
        s
    }

    /// `self - other`.
    pub fn difference(&self, other: &PySet<T>) -> PySet<T> {
        if self.used >> 2 > other.used {
            let mut s = self.copy();
            s.difference_update(other);
            return s;
        }
        let mut s = PySet::new();
        for x in self.iter() {
            if !other.contains(x) {
                s.add(x.clone());
            }
        }
        s
    }

    /// `self -= other`.
    pub fn difference_update(&mut self, other: &PySet<T>) {
        for x in other.iter() {
            self.discard(x);
        }
        if self.fill - self.used > self.mask() / 4 {
            let least = if self.used > 50000 { 2 } else { 4 };
            self.resize(self.used * least);
        }
    }

    pub fn same(&self, other: &PySet<T>) -> bool {
        self.used == other.used && self.iter().all(|x| other.contains(x))
    }
}
