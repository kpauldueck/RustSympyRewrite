//! `sympy.utilities.enumerative`: partitions of a multiset, by Knuth's
//! algorithm 7.1.2.5M and SymPy's bounded versions of it.
//!
//! The arrays are read and written with Python's rules (a negative index
//! counts from the end, one beyond it is an `IndexError`), since SymPy's
//! versions rely on them: `enum_small(m, 1)` runs with `lpart = -1`.

use std::collections::HashMap;

use rsympy_num::Int;

use crate::error::{ErrorKind, raise};

/// `PartComponent`: one component of one part.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PartComponent {
    /// The component's number.
    pub c: i64,
    /// How many of it are not in earlier parts.
    pub u: i64,
    /// How many of it are in this part.
    pub v: i64,
}

/// The place of `list[i]`.
fn place(len: usize, i: i64) -> usize {
    let at = if i < 0 { i + len as i64 } else { i };
    if !(0..len as i64).contains(&at) {
        raise(ErrorKind::IndexError, "list index out of range");
    }
    at as usize
}

/// The places of `list[a:b]`.
pub(super) fn slice(len: usize, a: i64, b: i64) -> std::ops::Range<usize> {
    let clamp = |i: i64| {
        let i = if i < 0 { i + len as i64 } else { i };
        i.clamp(0, len as i64) as usize
    };
    clamp(a)..clamp(b).max(clamp(a))
}

/// The attributes of a `MultisetPartitionTraverser` that its algorithms
/// use.
#[derive(Clone, Debug, Default)]
pub struct State {
    pub f: Vec<i64>,
    pub lpart: i64,
    pub pstack: Vec<PartComponent>,
    pub k1: i64,
    pub k2: i64,
    pub p1: i64,
    pub discarded: i64,
    pub pcount: Int,
    /// Whether `_initialize_enumeration` made `f` and `pstack`.
    pub made: bool,
}

/// `[(pkey, count), ...]` of one level of `count_partitions`.
pub type Level = Vec<(Vec<i64>, Int)>;

impl State {
    /// `_initialize_enumeration(multiplicities)`.
    pub fn initialize(&mut self, multiplicities: &[i64]) {
        let num_components = multiplicities.len() as i64;
        let cardinality: i64 = multiplicities.iter().sum();
        self.made = true;
        self.pstack =
            vec![PartComponent::default(); (num_components * cardinality + 1).max(0) as usize];
        self.f = vec![0; (cardinality + 1).max(0) as usize];
        for (j, &k) in multiplicities.iter().enumerate() {
            let at = place(self.pstack.len(), j as i64);
            self.pstack[at] = PartComponent {
                c: j as i64,
                u: k,
                v: k,
            };
        }
        self.set_f(0, 0);
        self.set_f(1, num_components);
        self.lpart = 0;
    }

    fn f(&self, i: i64) -> i64 {
        self.f[place(self.f.len(), i)]
    }

    fn set_f(&mut self, i: i64, v: i64) {
        let at = place(self.f.len(), i);
        self.f[at] = v;
    }

    fn ps(&mut self, i: i64) -> &mut PartComponent {
        let at = place(self.pstack.len(), i);
        &mut self.pstack[at]
    }

    /// `(component, how often)` of each part: what `list_visitor` reads.
    pub fn parts(&self) -> Vec<Vec<(usize, i64)>> {
        (0..=self.lpart)
            .map(|i| {
                self.pstack[slice(self.pstack.len(), self.f(i), self.f(i + 1))]
                    .iter()
                    .filter(|ps| ps.v > 0)
                    .map(|ps| (ps.c as usize, ps.v))
                    .collect()
            })
            .collect()
    }

    /// The places of `top_part()`.
    pub fn top(&self) -> std::ops::Range<usize> {
        slice(
            self.pstack.len(),
            self.f(self.lpart),
            self.f(self.lpart + 1),
        )
    }

    /// `spread_part_multiplicity()`.
    pub fn spread(&mut self) -> bool {
        let (a, base) = (self.f(self.lpart), self.f(self.lpart + 1));
        let mut k = base;
        let mut changed = false;
        for j in a..base {
            let p = *self.ps(j);
            let u = p.u - p.v;
            self.ps(k).u = u;
            if u == 0 {
                changed = true;
                continue;
            }
            // (j is not k, but may be the same place)
            let p = *self.ps(j);
            self.ps(k).c = p.c;
            let v = if changed {
                u
            } else if self.ps(k).u < p.v {
                changed = true;
                self.ps(k).u
            } else {
                p.v
            };
            self.ps(k).v = v;
            k += 1;
        }
        if k > base {
            self.lpart += 1;
            self.set_f(self.lpart + 1, k);
        }
        k > base
    }

    /// `decrement_part(self.top_part())`.
    fn decrement(&mut self) -> bool {
        let top = self.top();
        decrement_part(&mut self.pstack[top])
    }

    /// `decrement_part_small(self.top_part(), ub)`.
    fn decrement_small(&mut self, ub: i64) -> bool {
        let top = self.top();
        let mut part = self.pstack[top.clone()].to_vec();
        let r = self.decrement_part_small(&mut part, ub);
        self.pstack[top].copy_from_slice(&part);
        r
    }

    /// `decrement_part_large(self.top_part(), amt, lb)`.
    fn decrement_large(&mut self, amt: i64, lb: i64) -> bool {
        let top = self.top();
        decrement_part_large(&mut self.pstack[top], self.lpart, amt, lb)
    }

    /// `decrement_part_small(part, ub)`.
    pub fn decrement_part_small(&mut self, part: &mut [PartComponent], ub: i64) -> bool {
        let lpart = self.lpart;
        if lpart >= ub - 1 {
            self.p1 += 1;
            return false;
        }
        for j in (0..part.len()).rev() {
            if j == 0 && (part[0].v - 1) * (ub - lpart) < part[0].u {
                self.k1 += 1;
                return false;
            }
            if j == 0 && part[j].v > 1 || j > 0 && part[j].v > 0 {
                part[j].v -= 1;
                for p in &mut part[j + 1..] {
                    p.v = p.u;
                }
                if part.len() > 1
                    && part[1].v == 0
                    && part[0].u - part[0].v == (ub - lpart - 1) * part[0].v
                {
                    self.k2 += 1;
                    return false;
                }
                return true;
            }
        }
        false
    }

    /// `count_partitions_slow(multiplicities)`.
    pub fn count_slow(&mut self, multiplicities: &[i64]) {
        self.pcount = Int::from(0);
        self.initialize(multiplicities);
        loop {
            while self.spread() {}
            self.pcount = &self.pcount + &Int::from(1);
            while !self.decrement() {
                if self.lpart == 0 {
                    return;
                }
                self.lpart -= 1;
            }
        }
    }

    /// `count_partitions(multiplicities)`, with `dp_stack` and `dp_map`:
    /// the counts of the top parts met so far, kept from call to call.
    pub fn count(&mut self, multiplicities: &[i64], stack: &mut Vec<Level>, map: &mut DpMap) {
        self.pcount = Int::from(0);
        stack.clear();
        self.initialize(multiplicities);
        stack.push(vec![(self.part_key(), Int::from(0))]);
        loop {
            while self.spread() {
                let pkey = self.part_key();
                if let Some(n) = map.get(&pkey) {
                    self.pcount = &(&self.pcount + n) - &Int::from(1);
                    self.lpart -= 1;
                    break;
                }
                stack.push(vec![(pkey, self.pcount.clone())]);
            }
            self.pcount = &self.pcount + &Int::from(1);
            while !self.decrement() {
                let Some(level) = stack.pop() else {
                    raise(ErrorKind::IndexError, "pop from empty list");
                };
                for (key, oldcount) in level {
                    map.set(key, &self.pcount - &oldcount);
                }
                if self.lpart == 0 {
                    return;
                }
                self.lpart -= 1;
            }
            let pkey = self.part_key();
            let Some(level) = stack.last_mut() else {
                raise(ErrorKind::IndexError, "list index out of range");
            };
            level.push((pkey, self.pcount.clone()));
        }
    }

    /// `part_key(self.top_part())`.
    fn part_key(&self) -> Vec<i64> {
        part_key(&self.pstack[self.top()])
    }
}

/// `part_key(part)`.
pub fn part_key(part: &[PartComponent]) -> Vec<i64> {
    part.iter().flat_map(|p| [p.u, p.v]).collect()
}

/// `dp_map`: a dict, in the order of insertion.
#[derive(Default)]
pub struct DpMap {
    pub items: Vec<(Vec<i64>, Int)>,
    places: HashMap<Vec<i64>, usize>,
}

impl DpMap {
    fn get(&self, key: &[i64]) -> Option<&Int> {
        self.places.get(key).map(|&i| &self.items[i].1)
    }

    pub fn set(&mut self, key: Vec<i64>, n: Int) {
        match self.places.get(&key) {
            Some(&i) => self.items[i].1 = n,
            None => {
                self.places.insert(key.clone(), self.items.len());
                self.items.push((key, n));
            }
        }
    }
}

/// `decrement_part(part)`.
pub fn decrement_part(part: &mut [PartComponent]) -> bool {
    for j in (0..part.len()).rev() {
        if j == 0 && part[j].v > 1 || j > 0 && part[j].v > 0 {
            part[j].v -= 1;
            for p in &mut part[j + 1..] {
                p.v = p.u;
            }
            return true;
        }
    }
    false
}

/// `decrement_part_large(part, amt, lb)`.
pub fn decrement_part_large(part: &mut [PartComponent], lpart: i64, amt: i64, lb: i64) -> bool {
    if amt == 1 && !decrement_part(part) {
        return false;
    }
    let min_unalloc = lb - lpart;
    if min_unalloc <= 0 {
        return true;
    }
    let total_mult: i64 = part.iter().map(|p| p.u).sum();
    let total_alloc: i64 = part.iter().map(|p| p.v).sum();
    if total_mult <= min_unalloc {
        return false;
    }
    let mut deficit = min_unalloc - (total_mult - total_alloc);
    if deficit <= 0 {
        return true;
    }
    for i in (0..part.len()).rev() {
        if i == 0 {
            if part[0].v <= deficit {
                return false;
            }
            part[0].v -= deficit;
            return true;
        }
        if part[i].v >= deficit {
            part[i].v -= deficit;
            return true;
        }
        deficit -= part[i].v;
        part[i].v = 0;
    }
    false
}

/// Which partitions a generator gives.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Which {
    /// `multiset_partitions_taocp(m)`
    Taocp,
    /// `enum_all(m)`
    All,
    /// `enum_small(m, ub)`: at most `ub` parts.
    Small(i64),
    /// `enum_large(m, lb)`: more than `lb` parts.
    Large(i64),
    /// `enum_range(m, lb, ub)`: `lb < number of parts <= ub`.
    Range(i64, i64),
}

/// One of these generators, stopped at a `yield`.
pub struct Generator {
    which: Which,
    multiplicities: Vec<i64>,
    started: bool,
    /// The local names of `multiset_partitions_taocp`.
    a: i64,
    b: i64,
}

impl Generator {
    pub fn new(which: Which, multiplicities: Vec<i64>) -> Generator {
        Generator {
            which,
            multiplicities,
            started: false,
            a: 0,
            b: 0,
        }
    }

    /// Runs to the next `yield`; `false` at the end.
    pub fn resume(&mut self, s: &mut State) -> bool {
        if self.which == Which::Taocp {
            return self.taocp(s);
        }
        if self.started {
            if !self.backtrack(s) {
                return false;
            }
        } else {
            self.started = true;
            let total = || self.multiplicities.iter().sum::<i64>();
            if self.which != Which::All {
                s.discarded = 0;
            }
            match self.which {
                Which::Small(ub) if ub <= 0 => return false,
                Which::Large(lb) if lb >= total() => return false,
                Which::Range(lb, ub) if ub <= 0 || lb >= total() => return false,
                _ => {}
            }
            s.initialize(&self.multiplicities);
            if let Which::Large(lb) | Which::Range(lb, _) = self.which {
                s.decrement_large(0, lb);
            }
        }
        while !self.expand(s) {
            if !self.backtrack(s) {
                return false;
            }
        }
        true
    }

    /// The `spread_part_multiplicity` loop: whether the partition is good.
    fn expand(&self, s: &mut State) -> bool {
        let (lb, ub) = match self.which {
            Which::Taocp | Which::All => (None, None),
            Which::Small(ub) => (None, Some(ub)),
            Which::Large(lb) => (Some(lb), None),
            Which::Range(lb, ub) => (Some(lb), Some(ub)),
        };
        while s.spread() {
            if lb.is_some_and(|lb| !s.decrement_large(0, lb)) {
                s.discarded += 1;
                return false;
            }
            if let Some(ub) = ub
                && s.lpart >= ub
            {
                s.discarded += 1;
                s.lpart = ub - 2;
                return false;
            }
        }
        true
    }

    /// The loop that decrements, dropping parts that cannot be.
    fn backtrack(&self, s: &mut State) -> bool {
        loop {
            let done = match self.which {
                Which::Taocp | Which::All => s.decrement(),
                Which::Small(ub) => s.decrement_small(ub),
                Which::Large(lb) => s.decrement_large(1, lb),
                // decrement_part_range
                Which::Range(lb, ub) => s.decrement_small(ub) && s.decrement_large(0, lb),
            };
            if done {
                return true;
            }
            if s.lpart == 0 {
                return false;
            }
            s.lpart -= 1;
        }
    }

    /// `multiset_partitions_taocp(multiplicities)`.
    fn taocp(&mut self, s: &mut State) -> bool {
        if self.started {
            // M5
            loop {
                let mut j = self.b - 1;
                while s.ps(j).v == 0 {
                    j -= 1;
                }
                if j == self.a && s.ps(j).v == 1 {
                    // M6
                    if s.lpart == 0 {
                        return false;
                    }
                    s.lpart -= 1;
                    self.b = self.a;
                    self.a = s.f(s.lpart);
                } else {
                    s.ps(j).v -= 1;
                    for k in j + 1..self.b {
                        let u = s.ps(k).u;
                        s.ps(k).v = u;
                    }
                    break;
                }
            }
        } else {
            self.started = true;
            s.initialize(&self.multiplicities);
            self.a = 0;
            self.b = self.multiplicities.len() as i64;
        }
        loop {
            // M2, M3
            let mut k = self.b;
            let mut x = false;
            for j in self.a..self.b {
                let p = *s.ps(j);
                s.ps(k).u = p.u - p.v;
                let u = s.ps(k).u;
                if u == 0 {
                    x = true;
                    continue;
                }
                let p = *s.ps(j);
                s.ps(k).c = p.c;
                if x {
                    s.ps(k).v = u;
                } else {
                    s.ps(k).v = p.v.min(u);
                    x = u < s.ps(j).v;
                }
                k += 1;
            }
            if k <= self.b {
                return true;
            }
            self.a = self.b;
            self.b = k;
            s.lpart += 1;
            s.set_f(s.lpart + 1, self.b);
        }
    }
}

/// Shows `visit` each partition of `Generator::new(which, multiplicities)`.
pub fn visit(which: Which, multiplicities: &[i64], visit: &mut dyn FnMut(&State)) {
    let mut s = State::default();
    let mut g = Generator::new(which, multiplicities.to_vec());
    while g.resume(&mut s) {
        visit(&s);
    }
}

/// `MultisetPartitionTraverser().count_partitions(multiplicities)`.
pub fn count_partitions(multiplicities: &[i64]) -> Int {
    let mut s = State::default();
    s.count(multiplicities, &mut vec![], &mut DpMap::default());
    s.pcount
}
