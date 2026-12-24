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

/// `[f, lpart, pstack]`.
#[derive(Clone, Debug, Default)]
pub struct State {
    pub f: Vec<usize>,
    pub lpart: usize,
    pub pstack: Vec<PartComponent>,
}

impl State {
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
            lpart: 0,
            pstack,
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
            return false;
        }
        let part = self.top_part();
        for j in (0..part.len()).rev() {
            if j == 0 && (part[0].v - 1) * (ub - lpart) < part[0].u {
                return false;
            }
            if j == 0 && part[j].v > 1 || j > 0 && part[j].v > 0 {
                part[j].v -= 1;
                for p in &mut part[j + 1..] {
                    p.v = p.u;
                }
                return !(part.len() > 1
                    && part[1].v == 0
                    && part[0].u - part[0].v == (ub - lpart - 1) * part[0].v);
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
    // Step M1 (Initialize): the entire multiset in one part.
    let mut s = State::new(multiplicities);
    // the current stack frame is from a to b - 1
    let (mut a, mut b) = (0, multiplicities.len());
    loop {
        loop {
            // Step M2 (Subtract v from u)
            let mut k = b;
            let mut x = false;
            for j in a..b {
                let p = s.pstack[j];
                let u = p.u - p.v;
                s.pstack[k].u = u;
                if u == 0 {
                    x = true;
                    continue;
                }
                s.pstack[k].c = p.c;
                if x {
                    s.pstack[k].v = u;
                } else {
                    s.pstack[k].v = p.v.min(u);
                    // x is True iff v has changed
                    x = u < p.v;
                }
                k += 1;
            }
            // Step M3 (Push if nonzero.)
            if k == b {
                break;
            }
            (a, b) = (b, k);
            s.lpart += 1;
            s.f[s.lpart + 1] = b;
        }
        // M4 Visit a partition
        visit(&s);
        // M5 (Decrease v)
        loop {
            let j = (a..b).rfind(|&j| s.pstack[j].v != 0).expect("a part");
            if j > a || s.pstack[j].v != 1 {
                s.pstack[j].v -= 1;
                for p in &mut s.pstack[j + 1..b] {
                    p.v = p.u;
                }
                break;
            }
            // M6 (Backtrack)
            if s.lpart == 0 {
                return;
            }
            s.lpart -= 1;
            b = a;
            a = s.f[s.lpart];
        }
    }
}

/// `MultisetPartitionTraverser().enum_all(multiplicities)`, which visits
/// the partitions of algorithm M in the same order.
pub fn enum_all(multiplicities: &[i64], visit: &mut dyn FnMut(&State)) {
    let mut s = State::new(multiplicities);
    loop {
        while s.spread() {}
        visit(&s);
        while !s.decrement() {
            if s.lpart == 0 {
                return;
            }
            s.lpart -= 1;
        }
    }
}

/// `enum_small(multiplicities, ub)`: at most `ub` parts.
pub fn enum_small(multiplicities: &[i64], ub: i64, visit: &mut dyn FnMut(&State)) {
    if ub <= 0 {
        return;
    }
    let mut s = State::new(multiplicities);
    loop {
        let mut good = true;
        while s.spread() {
            if s.lpart as i64 >= ub {
                good = false;
                // (`lpart` is `ub`, so with `ub` 1 SymPy sets -1 and the
                // next decrement looks at an empty part)
                if ub == 1 {
                    return;
                }
                s.lpart = (ub - 2) as usize;
                break;
            }
        }
        if good {
            visit(&s);
        }
        while !s.decrement_small(ub) {
            if s.lpart == 0 {
                return;
            }
            s.lpart -= 1;
        }
    }
}

/// `enum_large(multiplicities, lb)`: more than `lb` parts.
pub fn enum_large(multiplicities: &[i64], lb: i64, visit: &mut dyn FnMut(&State)) {
    if lb >= multiplicities.iter().sum() {
        return;
    }
    let mut s = State::new(multiplicities);
    s.decrement_large(0, lb);
    loop {
        let mut good = true;
        while s.spread() {
            if !s.decrement_large(0, lb) {
                good = false;
                break;
            }
        }
        if good {
            visit(&s);
        }
        while !s.decrement_large(1, lb) {
            if s.lpart == 0 {
                return;
            }
            s.lpart -= 1;
        }
    }
}

/// `enum_range(multiplicities, lb, ub)`: `lb < number of parts <= ub`.
pub fn enum_range(multiplicities: &[i64], lb: i64, ub: i64, visit: &mut dyn FnMut(&State)) {
    if ub <= 0 || lb >= multiplicities.iter().sum() {
        return;
    }
    let mut s = State::new(multiplicities);
    s.decrement_large(0, lb);
    loop {
        let mut good = true;
        while s.spread() {
            if !s.decrement_large(0, lb) {
                good = false;
                break;
            } else if s.lpart as i64 >= ub {
                good = false;
                if ub == 1 {
                    return; // (see enum_small)
                }
                s.lpart = (ub - 2) as usize;
                break;
            }
        }
        if good {
            visit(&s);
        }
        while !(s.decrement_small(ub) && s.decrement_large(0, lb)) {
            if s.lpart == 0 {
                return;
            }
            s.lpart -= 1;
        }
    }
}

/// `count_partitions(multiplicities)`: how many partitions there are.
pub fn count_partitions(multiplicities: &[i64]) -> u64 {
    // SymPy's version keeps the counts of equal top parts; so does this.
    use std::collections::HashMap;
    let key =
        |s: &mut State| -> Vec<i64> { s.top_part().iter().flat_map(|p| [p.u, p.v]).collect() };
    let mut map: HashMap<Vec<i64>, u64> = HashMap::new();
    let mut s = State::new(multiplicities);
    let mut pcount = 0;
    let mut stack = vec![vec![(key(&mut s), 0)]];
    loop {
        while s.spread() {
            let k = key(&mut s);
            if let Some(n) = map.get(&k) {
                pcount += n - 1;
                s.lpart -= 1;
                break;
            }
            stack.push(vec![(k, pcount)]);
        }
        pcount += 1;
        while !s.decrement() {
            for (k, old) in stack.pop().expect("one for each part") {
                map.insert(k, pcount - old);
            }
            if s.lpart == 0 {
                return pcount;
            }
            s.lpart -= 1;
        }
        let k = key(&mut s);
        stack.last_mut().expect("the top part's").push((k, pcount));
    }
}
