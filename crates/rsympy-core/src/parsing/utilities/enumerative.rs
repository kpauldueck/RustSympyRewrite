//! `sympy.utilities.enumerative`: partitions of a multiset, by Knuth's
//! algorithm 7.1.2.5M and SymPy's bounded versions of it.
//!
//! SymPy's generators yield `[f, lpart, pstack]`, lists they go on to
//! change; here a visitor sees the state at each stop.

/// One component of one part.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PartComponent {
    /// The component's number.
    pub c: usize,
    /// How many of it are not in earlier parts.
    pub u: i64,
    /// How many of it are in this part.
    pub v: i64,
}

/// `[f, lpart, pstack]`, and what a `MultisetPartitionTraverser` counts.
#[derive(Clone, Debug, Default)]
pub struct State {
    pub f: Vec<usize>,
    pub lpart: usize,
    pub pstack: Vec<PartComponent>,
    /// How often the tests of `decrement_part_small` helped.
    pub k1: i64,
    pub k2: i64,
    pub p1: i64,
    /// How many partitions were given up half way.
    pub discarded: i64,
}

/// `part_key(part)` and the count when it was seen.
pub type Seen = (Vec<i64>, i64);

/// What `count_partitions` remembers between calls.
#[derive(Clone, Debug, Default)]
pub struct Counts {
    pub dp_stack: Vec<Vec<Seen>>,
    /// `dp_map`, in the order of its keys.
    pub dp_map: Vec<Seen>,
    places: std::collections::HashMap<Vec<i64>, usize>,
}

impl Counts {
    pub fn new(dp_map: Vec<Seen>) -> Counts {
        let places = dp_map.iter().enumerate();
        Counts {
            dp_stack: Vec::new(),
            places: places.map(|(i, (k, _))| (k.clone(), i)).collect(),
            dp_map,
        }
    }

    fn insert(&mut self, key: Vec<i64>, count: i64) {
        match self.places.get(&key) {
            Some(&i) => self.dp_map[i].1 = count,
            None => {
                self.places.insert(key.clone(), self.dp_map.len());
                self.dp_map.push((key, count));
            }
        }
    }
}

impl State {
    /// `_initialize_enumeration(multiplicities)`: the counters stay.
    fn start(&mut self, multiplicities: &[i64]) {
        let new = State::new(multiplicities);
        (self.f, self.lpart, self.pstack) = (new.f, 0, new.pstack);
    }

    fn new(multiplicities: &[i64]) -> State {
        let m = multiplicities.len();
        let n = multiplicities.iter().sum::<i64>() as usize;
        let mut pstack = vec![PartComponent::default(); n * m + 1];
        for (j, &k) in multiplicities.iter().enumerate() {
            pstack[j] = PartComponent { c: j, u: k, v: k };
        }
        let mut f = vec![0; (n + 1).max(2)];
        f[1] = m;
        State {
            f,
            pstack,
            ..State::default()
        }
    }

    /// `(component, how often)` of each part: what `list_visitor` and
    /// `factoring_visitor` read.
    pub fn parts(&self) -> Vec<Vec<(usize, i64)>> {
        (0..=self.lpart)
            .map(|i| {
                self.pstack[self.f[i]..self.f[i + 1]]
                    .iter()
                    .filter(|ps| ps.v > 0)
                    .map(|ps| (ps.c, ps.v))
                    .collect()
            })
            .collect()
    }

    fn top_part(&mut self) -> &mut [PartComponent] {
        let (a, b) = (self.f[self.lpart], self.f[self.lpart + 1]);
        &mut self.pstack[a..b]
    }

    /// `MultisetPartitionTraverser.spread_part_multiplicity()`.
    fn spread(&mut self) -> bool {
        let (a, base) = (self.f[self.lpart], self.f[self.lpart + 1]);
        let mut k = base;
        let mut changed = false;
        for j in a..base {
            let p = self.pstack[j];
            let u = p.u - p.v;
            self.pstack[k].u = u;
            if u == 0 {
                changed = true;
                continue;
            }
            self.pstack[k].c = p.c;
            if changed || u < p.v {
                self.pstack[k].v = u;
                changed = true;
            } else {
                self.pstack[k].v = p.v;
            }
            k += 1;
        }
        if k > base {
            self.lpart += 1;
            self.f[self.lpart + 1] = k;
        }
        k > base
    }

    /// `decrement_part(self.top_part())`.
    fn decrement(&mut self) -> bool {
        let part = self.top_part();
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

    /// `decrement_part_small(self.top_part(), ub)`.
    fn decrement_small(&mut self, ub: i64) -> bool {
        let lpart = self.lpart as i64;
        if lpart >= ub - 1 {
            self.p1 += 1;
            return false;
        }
        let part = self.top_part();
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
                let too_many = part.len() > 1
                    && part[1].v == 0
                    && part[0].u - part[0].v == (ub - lpart - 1) * part[0].v;
                self.k2 += i64::from(too_many);
                return !too_many;
            }
        }
        false
    }

    /// `decrement_part_large(self.top_part(), amt, lb)`.
    fn decrement_large(&mut self, amt: i64, lb: i64) -> bool {
        if amt == 1 && !self.decrement() {
            return false;
        }
        let min_unalloc = lb - self.lpart as i64;
        if min_unalloc <= 0 {
            return true;
        }
        let part = self.top_part();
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
}

/// `multiset_partitions_taocp(multiplicities)`.
pub fn multiset_partitions_taocp(multiplicities: &[i64], visit: &mut dyn FnMut(&State)) {
    State::default().enum_all(multiplicities, visit);
}

/// The states of [`multiset_partitions_taocp`], one at a time.
pub fn states(multiplicities: &[i64]) -> impl Iterator<Item = State> + use<> {
    let mut s = State::new(multiplicities);
    let mut first = true;
    std::iter::from_fn(move || {
        if !std::mem::take(&mut first) && !s.go_on() {
            return None;
        }
        while s.spread() {}
        Some(s.clone())
    })
}

/// `count_partitions(multiplicities)`: how many partitions there are.
pub fn count_partitions(multiplicities: &[i64]) -> i64 {
    State::default().count_partitions(multiplicities, &mut Counts::default())
}

impl State {
    /// `MultisetPartitionTraverser().enum_all(multiplicities)`, which visits
    /// the partitions of algorithm M in the same order.
    pub fn enum_all(&mut self, multiplicities: &[i64], visit: &mut dyn FnMut(&State)) {
        self.start(multiplicities);
        loop {
            while self.spread() {}
            visit(self);
            if !self.go_on() {
                return;
            }
        }
    }

    /// From one partition towards the next: `false` after the last.
    fn go_on(&mut self) -> bool {
        while !self.decrement() {
            if self.lpart == 0 {
                return false;
            }
            self.lpart -= 1;
        }
        true
    }

    /// `enum_small(multiplicities, ub)`: at most `ub` parts.
    pub fn enum_small(&mut self, multiplicities: &[i64], ub: i64, visit: &mut dyn FnMut(&State)) {
        self.discarded = 0;
        if ub <= 0 {
            return;
        }
        self.start(multiplicities);
        loop {
            let mut good = true;
            while self.spread() {
                if self.lpart as i64 >= ub {
                    good = false;
                    self.discarded += 1;
                    // (`lpart` is `ub`, so with `ub` 1 SymPy sets -1 and the
                    // next decrement looks at an empty part)
                    if ub == 1 {
                        return;
                    }
                    self.lpart = (ub - 2) as usize;
                    break;
                }
            }
            if good {
                visit(self);
            }
            while !self.decrement_small(ub) {
                if self.lpart == 0 {
                    return;
                }
                self.lpart -= 1;
            }
        }
    }

    /// `enum_large(multiplicities, lb)`: more than `lb` parts.
    pub fn enum_large(&mut self, multiplicities: &[i64], lb: i64, visit: &mut dyn FnMut(&State)) {
        self.discarded = 0;
        if lb >= multiplicities.iter().sum() {
            return;
        }
        self.start(multiplicities);
        self.decrement_large(0, lb);
        loop {
            let mut good = true;
            while self.spread() {
                if !self.decrement_large(0, lb) {
                    good = false;
                    self.discarded += 1;
                    break;
                }
            }
            if good {
                visit(self);
            }
            while !self.decrement_large(1, lb) {
                if self.lpart == 0 {
                    return;
                }
                self.lpart -= 1;
            }
        }
    }

    /// `enum_range(multiplicities, lb, ub)`: `lb < number of parts <= ub`.
    pub fn enum_range(
        &mut self,
        multiplicities: &[i64],
        lb: i64,
        ub: i64,
        visit: &mut dyn FnMut(&State),
    ) {
        self.discarded = 0;
        if ub <= 0 || lb >= multiplicities.iter().sum() {
            return;
        }
        self.start(multiplicities);
        self.decrement_large(0, lb);
        loop {
            let mut good = true;
            while self.spread() {
                if !self.decrement_large(0, lb) {
                    good = false;
                    self.discarded += 1;
                    break;
                } else if self.lpart as i64 >= ub {
                    good = false;
                    self.discarded += 1;
                    if ub == 1 {
                        return; // (see enum_small)
                    }
                    self.lpart = (ub - 2) as usize;
                    break;
                }
            }
            if good {
                visit(self);
            }
            while !(self.decrement_small(ub) && self.decrement_large(0, lb)) {
                if self.lpart == 0 {
                    return;
                }
                self.lpart -= 1;
            }
        }
    }

    /// `count_partitions_slow(multiplicities)`.
    pub fn count_partitions_slow(&mut self, multiplicities: &[i64]) -> i64 {
        let mut n = 0;
        self.enum_all(multiplicities, &mut |_| n += 1);
        n
    }

    /// `count_partitions(multiplicities)`, which keeps the counts of equal
    /// top parts in `memo`.
    pub fn count_partitions(&mut self, multiplicities: &[i64], memo: &mut Counts) -> i64 {
        self.start(multiplicities);
        let mut pcount = 0;
        memo.dp_stack = vec![vec![(self.part_key(), 0)]];
        loop {
            while self.spread() {
                let k = self.part_key();
                if let Some(&i) = memo.places.get(&k) {
                    pcount += memo.dp_map[i].1 - 1;
                    self.lpart -= 1;
                    break;
                }
                memo.dp_stack.push(vec![(k, pcount)]);
            }
            pcount += 1;
            while !self.decrement() {
                for (k, old) in memo.dp_stack.pop().expect("one for each part") {
                    memo.insert(k, pcount - old);
                }
                if self.lpart == 0 {
                    return pcount;
                }
                self.lpart -= 1;
            }
            let k = self.part_key();
            memo.dp_stack
                .last_mut()
                .expect("the top part's")
                .push((k, pcount));
        }
    }

    /// `part_key(self.top_part())`.
    fn part_key(&mut self) -> Vec<i64> {
        self.top_part().iter().flat_map(|p| [p.u, p.v]).collect()
    }
}
