//! `combinatorics.perm_groups`: `PermutationGroup`.

use rsympy_num::InOrder;
use rsympy_num::{HashMap, HashSet};
use std::cell::{Cell, OnceCell, RefCell};
use std::rc::Rc;

use rsympy_ntheory::FactorOpts;
use rsympy_num::Int;

use super::perm::{self as pm, Af};
use super::pyset::PySet;
use crate::ctx::with_nt;
use crate::error::{ErrorKind, not_ported, raise};

/// A permutation by its array form.
pub type P = Rc<Af>;

fn value_error(m: impl Into<String>) -> ! {
    raise(ErrorKind::ValueError, m)
}

fn index_error() -> ! {
    raise(ErrorKind::IndexError, "list index out of range")
}

fn big(i: usize) -> Int {
    Int::from(i as i64)
}

/// `p * q`.
pub fn mul(p: &P, q: &P) -> P {
    Rc::new(pm::mul(p, q))
}

/// `p**-1`.
pub fn inv(p: &P) -> P {
    Rc::new(pm::invert(p))
}

/// `rmul(*abc)` of array forms.
pub fn rmul(abc: &[&P]) -> P {
    let forms: Vec<&[usize]> = abc.iter().map(|p| &p[..]).collect();
    Rc::new(pm::rmuln(&forms))
}

pub fn power(p: &P, n: &Int) -> P {
    Rc::new(pm::pow(p, n))
}

fn identity(n: usize) -> P {
    Rc::new(pm::identity(n))
}

fn image(p: &P, i: usize) -> usize {
    match p.get(i) {
        Some(&j) => j,
        None => index_error(),
    }
}

/// `factorint(n)` as pairs.
pub fn factors(n: &Int) -> Vec<(Int, u64)> {
    with_nt(|nt| rsympy_ntheory::factorint(nt, n, &FactorOpts::default()))
        .iter()
        .map(|(p, e)| (p.clone(), e))
        .collect()
}

/// `randrange(n)`.
pub fn randrange(n: &Int) -> Int {
    if !n.is_positive() {
        value_error("empty range for randrange()");
    }
    with_nt(|nt| nt.rng.randbelow(n))
}

fn below(n: usize) -> usize {
    randrange(&big(n)).as_usize().expect("an index")
}

// ---------------------------------------------------------------------------
// orbits

/// The points of `_orbit(degree, generators, alpha)` as they are found.
pub fn orbit_list(degree: usize, gens: &[P], alpha: usize) -> Vec<usize> {
    let mut used = vec![false; degree];
    match used.get_mut(alpha) {
        Some(u) => *u = true,
        None => index_error(),
    }
    let mut orb = vec![alpha];
    let mut k = 0;
    while k < orb.len() {
        let b = orb[k];
        k += 1;
        for g in gens {
            let t = image(g, b);
            if !used[t] {
                used[t] = true;
                orb.push(t);
            }
        }
    }
    orb
}

/// `_orbit(degree, generators, alpha)`.
pub fn orbit(degree: usize, gens: &[P], alpha: usize) -> PySet<usize> {
    orbit_list(degree, gens, alpha).into_iter().collect()
}

/// `_orbits(degree, generators)`.
pub fn orbits(degree: usize, gens: &[P]) -> Vec<PySet<usize>> {
    let mut seen = vec![false; degree];
    let mut out = Vec::new();
    for i in 0..degree {
        if !seen[i] {
            let orb = orbit_list(degree, gens, i);
            for &x in &orb {
                seen[x] = true;
            }
            out.push(orb.into_iter().collect());
        }
    }
    out
}

/// A transversal: for each point of an orbit, an element that takes the
/// first point there, and the generators whose product it is.
#[derive(Clone, Default)]
pub struct Transversal {
    /// The points as they were found.
    pub points: Vec<usize>,
    at: Vec<Option<P>>,
    /// `slp`: the places of the generators, the last one applied first.
    pub words: Vec<Vec<usize>>,
}

impl Transversal {
    /// The one with these elements and words, by point.
    pub fn of(degree: usize, items: Vec<(usize, P, Vec<usize>)>) -> Transversal {
        let mut t = Transversal {
            points: vec![],
            at: vec![None; degree],
            words: vec![vec![]; degree],
        };
        for (point, element, word) in items {
            t.points.push(point);
            t.at[point] = Some(element);
            t.words[point] = word;
        }
        t
    }

    /// `_orbit_transversal(degree, generators, alpha, pairs=True, slp=True)`.
    pub fn new(degree: usize, gens: &[P], alpha: usize) -> Transversal {
        let mut t = Transversal {
            points: vec![alpha],
            at: vec![None; degree],
            words: vec![vec![]; degree],
        };
        if alpha >= degree {
            index_error();
        }
        t.at[alpha] = Some(identity(degree));
        // gens.index(gen)
        let first: Vec<usize> = (0..gens.len())
            .map(|i| (0..=i).find(|&j| gens[j] == gens[i]).expect("itself"))
            .collect();
        let mut k = 0;
        while k < t.points.len() {
            let x = t.points[k];
            k += 1;
            for (g, &index) in gens.iter().zip(&first) {
                let y = image(g, x);
                if t.at[y].is_none() {
                    let px = t.at[x].as_ref().expect("found");
                    t.at[y] = Some(rmul(&[g, px]));
                    let mut word = vec![index];
                    word.extend(&t.words[x]);
                    t.words[y] = word;
                    t.points.push(y);
                }
            }
        }
        t
    }

    pub fn has(&self, x: usize) -> bool {
        self.at.get(x).is_some_and(Option::is_some)
    }

    pub fn get(&self, x: usize) -> &P {
        match self.at.get(x) {
            Some(Some(p)) => p,
            _ => raise(ErrorKind::KeyError, x.to_string()),
        }
    }

    /// `dict.items()`.
    pub fn items(&self) -> impl Iterator<Item = (usize, &P)> {
        self.points.iter().map(|&x| (x, self.get(x)))
    }

    /// A transversal that is given as a dict.
    pub fn given(degree: usize, items: Vec<(usize, P)>) -> Transversal {
        let mut t = Transversal {
            points: vec![],
            at: vec![None; degree],
            words: vec![vec![]; degree],
        };
        for (x, p) in items {
            t.points.push(x);
            t.at[x] = Some(p);
        }
        t
    }
}

/// `_stabilizer(degree, generators, alpha)`.
pub fn stabilizer(degree: usize, gens: &[P], alpha: usize) -> Vec<P> {
    let mut orb = vec![alpha];
    let mut table: Vec<Option<(P, P)>> = vec![None; degree];
    if alpha >= degree {
        index_error();
    }
    table[alpha] = Some((identity(degree), identity(degree)));
    let mut out: Vec<P> = Vec::new();
    let mut known: HashSet<P> = HashSet::default();
    let mut k = 0;
    while k < orb.len() {
        let b = orb[k];
        k += 1;
        for g in gens {
            let t = image(g, b);
            let here = table[b].as_ref().expect("found").0.clone();
            match &table[t] {
                None => {
                    let p = rmul(&[g, &here]);
                    let q = inv(&p);
                    table[t] = Some((p, q));
                    orb.push(t);
                }
                Some((_, back)) => {
                    let s = rmul(&[back, g, &here]);
                    if known.insert(s.clone()) {
                        out.push(s);
                    }
                }
            }
        }
    }
    out
}

// ---------------------------------------------------------------------------
// combinatorics.util

/// `_base_ordering(base, degree)`.
pub fn base_ordering(base: &[usize], degree: usize) -> Vec<i64> {
    let mut out = vec![0; degree];
    for (i, &b) in base.iter().enumerate() {
        match out.get_mut(b) {
            Some(x) => *x = i as i64,
            None => index_error(),
        }
    }
    let mut current = base.len() as i64;
    for (i, x) in out.iter_mut().enumerate() {
        if !base.contains(&i) {
            *x = current;
            current += 1;
        }
    }
    out
}

/// `_check_cycles_alt_sym(perm)`.
pub fn check_cycles_alt_sym(af: &[usize]) -> bool {
    let n = af.len();
    let mut used = vec![false; n];
    let mut total = 0;
    for i in 0..n / 2 {
        if !used[i] && i + total < n / 2 {
            let mut len = 1;
            used[i] = true;
            let mut j = i;
            while af[j] != i {
                len += 1;
                j = af[j];
                used[j] = true;
            }
            total += len;
            if len > n / 2 && len + 2 < n && rsympy_ntheory::isprime(&big(len)) {
                return true;
            }
        }
    }
    false
}

/// `_distribute_gens_by_base(base, gens)`.
pub fn distribute_gens(base: &[usize], gens: &[P]) -> Vec<Vec<P>> {
    let degree = match gens.first() {
        Some(g) => g.len(),
        None => index_error(),
    };
    let mut stabs: Vec<Vec<P>> = vec![vec![]; base.len()];
    let mut max = 0;
    for g in gens {
        let mut j = 0;
        while j + 1 < base.len() && image(g, base[j]) == base[j] {
            j += 1;
        }
        max = max.max(j);
        if base.is_empty() {
            index_error();
        }
        for s in &mut stabs[..=j] {
            s.push(g.clone());
        }
    }
    for s in stabs.iter_mut().skip(max + 1) {
        s.push(identity(degree));
    }
    stabs
}

/// `_orbits_transversals_from_bsgs(base, strong_gens_distr)`: the orbits are
/// the points of the transversals.
pub fn transversals_from_bsgs(base: &[usize], distr: &[Vec<P>]) -> Vec<Transversal> {
    let degree = match distr.first().and_then(|g| g.first()) {
        Some(g) => g.len(),
        None => index_error(),
    };
    base.iter()
        .zip(distr)
        .map(|(&b, gens)| Transversal::new(degree, gens, b))
        .collect()
}

/// `_strip(g, base, orbits, transversals)`.
pub fn strip(g: &P, base: &[usize], tr: &[Transversal]) -> (P, usize) {
    let mut h = g.clone();
    for (i, &b) in base.iter().enumerate() {
        let beta = image(&h, b);
        if beta == b {
            continue;
        }
        if !tr[i].has(beta) {
            return (h, i + 1);
        }
        h = rmul(&[&inv(tr[i].get(beta)), &h]);
    }
    (h, base.len() + 1)
}

/// `_strong_gens_from_distr(strong_gens_distr)`.
pub fn strong_gens_from_distr(distr: &[Vec<P>]) -> Vec<P> {
    let mut out = match distr.first() {
        Some(g) => g.clone(),
        None => index_error(),
    };
    if let Some(second) = distr.get(1) {
        for g in second {
            if !out.contains(g) {
                out.push(g.clone());
            }
        }
    }
    out
}

/// `_remove_gens(base, strong_gens)`.
pub fn remove_gens(
    base: &[usize],
    strong_gens: &[P],
    basic_orbits: Option<Vec<Vec<usize>>>,
    distr: Option<Vec<Vec<P>>>,
) -> Vec<P> {
    let degree = match strong_gens.first() {
        Some(g) => g.len(),
        None => index_error(),
    };
    let mut distr = distr.unwrap_or_else(|| distribute_gens(base, strong_gens));
    let sorted = |mut v: Vec<usize>| {
        v.sort_unstable();
        v
    };
    let basic: Vec<Vec<usize>> = match basic_orbits {
        Some(o) => o.into_iter().map(sorted).collect(),
        None => (base.iter().zip(&distr))
            .map(|(&b, g)| sorted(orbit_list(degree, g, b)))
            .collect(),
    };
    distr.push(vec![]);
    let mut res = strong_gens.to_vec();
    let remove = |v: &mut Vec<P>, g: &P| {
        if let Some(i) = v.iter().position(|x| x == g) {
            v.remove(i);
        }
    };
    for i in (0..base.len()).rev() {
        let mut copy = distr[i].clone();
        for g in &distr[i] {
            if !distr[i + 1].contains(g) {
                let mut rest = copy.clone();
                remove(&mut rest, g);
                if !rest.is_empty() && sorted(orbit_list(degree, &rest, base[i])) == basic[i] {
                    remove(&mut copy, g);
                    remove(&mut res, g);
                }
            }
        }
    }
    res
}

// ---------------------------------------------------------------------------
// PermutationGroup

/// A base and strong generating set with what `_schreier_sims` adds.
#[derive(Clone, Default)]
pub struct Bsgs {
    pub base: Vec<usize>,
    pub strong_gens: Vec<P>,
    /// `_strong_gens_slp`: each strong generator as a product of others.
    pub words: HashMap<P, Vec<P>>,
    /// `_basic_orbits`, sorted.
    pub orbits: Vec<Vec<usize>>,
    /// `_transversals` with `_transversal_slp` in their `words`.
    pub transversals: Vec<Transversal>,
}

#[derive(Default)]
pub struct Data {
    pub degree: usize,
    pub gens: Vec<P>,
    pub order: RefCell<Option<Int>>,
    /// Whether `_order` is an `Integer`, not an int.
    pub order_sympy: Cell<bool>,
    /// Whether its degree is an `Integer`: that of a named group whose
    /// number was one.
    pub degree_sympy: Cell<bool>,
    elements: OnceCell<Vec<P>>,
    center: OnceCell<Group>,
    pub is_abelian: Cell<Option<bool>>,
    pub is_transitive: Cell<Option<bool>>,
    pub is_sym: Cell<Option<bool>>,
    pub is_alt: Cell<Option<bool>>,
    pub is_primitive: Cell<Option<bool>>,
    pub is_nilpotent: Cell<Option<bool>>,
    pub is_solvable: Cell<Option<bool>>,
    pub is_perfect: Cell<Option<bool>>,
    pub is_cyclic: Cell<Option<bool>>,
    pub is_dihedral: Cell<Option<bool>>,
    transitivity_degree: Cell<Option<usize>>,
    bsgs: RefCell<Rc<Bsgs>>,
    random_gens: RefCell<Vec<Af>>,
    /// `_fp_presentation`.
    pub presentation: OnceCell<super::homs::Gp>,
}

#[derive(Clone)]
pub struct Group(pub Rc<Data>);

impl std::ops::Deref for Group {
    type Target = Data;
    fn deref(&self) -> &Data {
        &self.0
    }
}

/// `_random_prec` of `random_pr`.
#[derive(Clone, Copy)]
pub struct Prec {
    pub s: usize,
    pub t: usize,
    pub x: i64,
    pub e: i64,
}

type Test<'a> = Box<dyn Fn(&[P]) -> bool + 'a>;

impl Group {
    /// Gives it the base and strong generating set that it has found.
    pub fn set_bsgs(&self, b: Bsgs) {
        *self.bsgs.borrow_mut() = Rc::new(b);
    }

    /// `PermutationGroup(gens, dups=dups)`, `degree` as the keyword.
    pub fn with(gens: Vec<P>, dups: bool, degree: Option<usize>) -> Group {
        let mut gens = gens;
        if gens.is_empty() {
            gens.push(identity(0));
        }
        if gens.iter().any(|g| g.len() != gens[0].len()) {
            let max = gens.iter().map(|g| g.len()).max().expect("not empty");
            let degree = degree.unwrap_or(max);
            for g in &mut gens {
                if g.len() > degree {
                    value_error(format!(
                        "max element should not exceed {}",
                        degree as i64 - 1
                    ));
                }
                if g.len() < degree {
                    let mut a = g.to_vec();
                    a.extend(a.len()..degree);
                    *g = Rc::new(a);
                }
            }
        }
        if dups {
            let mut seen = HashSet::default();
            gens.retain(|g| seen.insert(g.clone()));
        }
        if gens.len() > 1 {
            gens.retain(|g| !pm::is_identity(g));
            if gens.is_empty() {
                index_error();
            }
        }
        Group(Rc::new(Data {
            degree: gens[0].len(),
            gens,
            ..Data::default()
        }))
    }

    pub fn new(gens: Vec<P>) -> Group {
        Group::with(gens, true, None)
    }

    pub fn identity(&self) -> P {
        identity(self.degree)
    }

    pub fn trivial(degree: usize) -> Group {
        Group::new(vec![identity(degree)])
    }

    /// `self == other`: the same generators in the same order.
    pub fn same(&self, other: &Group) -> bool {
        self.gens == other.gens
    }

    /// `[g] + self.generators`.
    fn extended(&self, g: &P) -> Group {
        let mut gens = vec![g.clone()];
        gens.extend(self.gens.iter().cloned());
        Group::new(gens)
    }

    fn even(&self) -> bool {
        self.gens.iter().all(|g| pm::parity(g) == 0)
    }

    pub fn equals(&self, other: &Group) -> bool {
        let a: HashSet<&P> = self.gens.iter().collect();
        let b: HashSet<&P> = other.gens.iter().collect();
        a == b
            || (a.iter().all(|g| other.contains(g, true))
                && b.iter().all(|g| self.contains(g, true)))
    }

    /// `self * other` for groups.
    pub fn product(&self, other: &Group) -> Group {
        let (n1, n2) = (self.degree, other.degree);
        let mut gens = Vec::new();
        for g in &self.gens {
            let mut a = g.to_vec();
            a.extend(n1..n1 + n2);
            gens.push(Rc::new(a));
        }
        for g in &other.gens {
            let mut a = pm::identity(n1);
            a.extend(g.iter().map(|x| x + n1));
            gens.push(Rc::new(a));
        }
        Group::new(gens)
    }

    // -- random elements ----------------------------------------------------

    /// `_random_pr_init(r, n)`; `prec` gives the numbers.
    pub fn random_pr_init(&self, r: usize, n: usize, prec: Option<&[Prec]>) {
        let mut gens: Vec<Af> = self.gens.iter().map(|g| g.to_vec()).collect();
        let k = gens.len();
        for i in k..r {
            gens.push(gens[i - k].clone());
        }
        gens.push(pm::identity(self.degree));
        *self.random_gens.borrow_mut() = gens;
        for i in 0..n {
            let prec = prec.map(|p| *p.get(i).unwrap_or_else(|| index_error()));
            self.random_pr(11, 50, prec);
        }
    }

    pub fn random_gens(&self) -> Vec<Af> {
        self.random_gens.borrow().clone()
    }

    /// `random_pr(gen_count, iterations, _random_prec)`.
    pub fn random_pr(&self, gen_count: usize, iterations: usize, prec: Option<Prec>) -> P {
        if self.random_gens.borrow().is_empty() {
            self.random_pr_init(gen_count, iterations, None);
        }
        let mut gens = self.random_gens.borrow_mut();
        let r = gens.len() - 1;
        let Prec { s, mut t, x, e } = prec.unwrap_or_else(|| {
            let s = below(r);
            let t = below(r - 1);
            // (t == s is settled before the next numbers, which it does
            // not change)
            let x = below(2) as i64 + 1;
            let e = if below(2) == 0 { -1 } else { 1 };
            Prec { s, t, x, e }
        });
        if t == s {
            t = r - 1;
        }
        let gt = pm::pow(&gens[t], &Int::from(e));
        if x == 1 {
            gens[s] = pm::rmul(&gens[s], &gt);
            gens[r] = pm::rmul(&gens[r], &gens[s]);
        } else {
            gens[s] = pm::rmul(&gt, &gens[s]);
            gens[r] = pm::rmul(&gens[s], &gens[r]);
        }
        Rc::new(gens[r].clone())
    }

    /// `random()`.
    pub fn random(&self) -> P {
        let rank = randrange(&self.order());
        self.coset_unrank(&rank).expect("a rank below the order")
    }

    /// `random_stab(alpha, schreier_vector, _random_prec)`.
    pub fn random_stab(&self, alpha: usize, v: Option<&[Option<i64>]>, rand: Option<P>) -> P {
        let own;
        let v = match v {
            Some(v) => v,
            None => {
                own = self.schreier_vector(alpha);
                &own
            }
        };
        let rand = rand.unwrap_or_else(|| self.random_pr(11, 50, None));
        let beta = image(&rand, alpha);
        let Some(h) = self.orbit_rep(alpha, beta, Some(v)) else {
            raise(ErrorKind::TypeError, "bad operand type for unary ~: 'bool'")
        };
        rmul(&[&inv(&h), &rand])
    }

    // -- the base and strong generating set ----------------------------------

    /// `schreier_sims_incremental(base, gens, slp_dict)`: the base, the
    /// strong generators and the words for those.
    pub fn schreier_sims_incremental(
        &self,
        base: &[usize],
        gens: Option<&[P]>,
    ) -> (Vec<usize>, Vec<P>, HashMap<P, Vec<P>>) {
        let gens = gens.unwrap_or(&self.gens);
        let degree = self.degree;
        let mut base = base.to_vec();
        if let [g] = gens
            && pm::is_identity(g)
        {
            let words = HashMap::from_iter([(g.clone(), vec![g.clone()])]);
            return (base, gens.to_vec(), words);
        }
        let gens: Vec<P> = gens
            .iter()
            .filter(|g| !pm::is_identity(g))
            .cloned()
            .collect();
        for g in &gens {
            if base.iter().all(|&x| image(g, x) == x) {
                base.push((0..degree).find(|&x| g[x] != x).expect("no identity"));
            }
        }
        let mut distr = distribute_gens(&base, &gens);
        // (level, generator, inverted)
        type Word = Vec<(usize, usize, bool)>;
        let mut found: Vec<(P, Word)> = Vec::new();
        let mut tr: Vec<Transversal> = (base.iter().zip(&distr))
            .map(|(&b, g)| Transversal::new(degree, g, b))
            .collect();
        let reversed = |level: usize, word: &[usize]| -> Word {
            word.iter().rev().map(|&g| (level, g, true)).collect()
        };
        let mut i = base.len() as i64 - 1;
        'levels: while i >= 0 {
            let l = i as usize;
            let mut db: HashMap<usize, P> = HashMap::default();
            for k in 0..tr[l].points.len() {
                let beta = tr[l].points[k];
                for j in 0..distr[l].len() {
                    let g = distr[l][j].clone();
                    let gb = g[beta];
                    let u1 = tr[l].get(gb).clone();
                    let g1 = rmul(&[&g, tr[l].get(beta)]);
                    if g1 == u1 {
                        continue;
                    }
                    let u1_inv = db.entry(gb).or_insert_with(|| inv(&u1)).clone();
                    let mut h = rmul(&[&u1_inv, &g1]);
                    // _strip_af, whose words matter only if h is new
                    let mut used: Vec<(usize, usize)> = Vec::new();
                    let mut to = base.len() + 1;
                    let mut trivial = false;
                    for m in l + 1..base.len() {
                        let at = image(&h, base[m]);
                        if at == base[m] {
                            continue;
                        }
                        if !tr[m].has(at) {
                            to = m + 1;
                            break;
                        }
                        let u = tr[m].get(at);
                        if h == *u {
                            trivial = true;
                            break;
                        }
                        h = rmul(&[&inv(u), &h]);
                        used.push((m, at));
                    }
                    if trivial {
                        continue;
                    }
                    if to > base.len() {
                        let moved = (0..degree).find(|&x| h[x] != x);
                        base.push(moved.unwrap_or_else(|| index_error()));
                        distr.push(vec![]);
                        tr.push(Transversal::default());
                    }
                    let mut word: Word = Vec::new();
                    for &(m, at) in used.iter().rev() {
                        word.extend(reversed(m, &tr[m].words[at]));
                    }
                    word.extend(reversed(l, &tr[l].words[gb]));
                    word.push((l, j, false));
                    word.extend(tr[l].words[beta].iter().map(|&g| (l, g, false)));
                    found.push((h.clone(), word));
                    for m in l + 1..to {
                        distr[m].push(h.clone());
                        tr[m] = Transversal::new(degree, &distr[m], base[m]);
                    }
                    i = to as i64 - 1;
                    continue 'levels;
                }
            }
            i -= 1;
        }
        let mut strong = gens.clone();
        let mut words = HashMap::default();
        for (h, word) in found {
            strong.push(h.clone());
            let word = (word.iter())
                .map(|&(l, g, inverted)| {
                    let g = &distr[l][g];
                    if inverted { inv(g) } else { g.clone() }
                })
                .collect();
            words.insert(h, word);
        }
        for g in &gens {
            words.insert(g.clone(), vec![g.clone()]);
        }
        (base, strong, words)
    }

    /// `_schreier_sims(base)`.
    pub fn compute_bsgs(&self, base: &[usize]) {
        let (base, strong_gens, words) = self.schreier_sims_incremental(base, None);
        let mut out = Bsgs {
            base,
            strong_gens,
            words,
            ..Bsgs::default()
        };
        if !out.base.is_empty() {
            let distr = distribute_gens(&out.base, &out.strong_gens);
            out.transversals = transversals_from_bsgs(&out.base, &distr);
            for (t, gens) in out.transversals.iter_mut().zip(&distr) {
                let place: Vec<usize> = (gens.iter())
                    .map(|g| {
                        let i = out.strong_gens.iter().position(|s| s == g);
                        // (no index: the identity that filled the list up)
                        i.unwrap_or(usize::MAX)
                    })
                    .collect();
                for word in &mut t.words {
                    for g in word {
                        *g = place[*g];
                    }
                }
            }
            out.orbits = (out.transversals.iter())
                .map(|t| {
                    let mut o = t.points.clone();
                    o.sort_unstable();
                    o
                })
                .collect();
        }
        *self.bsgs.borrow_mut() = Rc::new(out);
    }

    /// What `schreier_sims()` finds, once.
    pub fn bsgs(&self) -> Rc<Bsgs> {
        if self.bsgs.borrow().transversals.is_empty() {
            self.compute_bsgs(&[]);
        }
        self.bsgs.borrow().clone()
    }

    pub fn base(&self) -> Vec<usize> {
        self.bsgs().base.clone()
    }

    pub fn strong_gens(&self) -> Vec<P> {
        self.bsgs().strong_gens.clone()
    }

    pub fn basic_stabilizers(&self) -> Vec<Group> {
        let b = self.bsgs();
        if b.base.is_empty() {
            return vec![];
        }
        distribute_gens(&b.base, &b.strong_gens)
            .into_iter()
            .map(Group::new)
            .collect()
    }

    /// `schreier_sims_random(base, gens, consec_succ, _random_prec)`.
    pub fn schreier_sims_random(
        &self,
        base: &[usize],
        gens: Option<&[P]>,
        consec: i64,
        mut prec: Option<Vec<P>>,
    ) -> (Vec<usize>, Vec<P>) {
        let gens = gens.unwrap_or(&self.gens);
        let n = self.degree;
        let mut base = base.to_vec();
        let moved = |g: &P| (0..n).find(|&x| g[x] != x).unwrap_or_else(|| index_error());
        for g in gens {
            if base.iter().all(|&x| image(g, x) == x) {
                base.push(moved(g));
            }
        }
        let mut distr = distribute_gens(&base, gens);
        let mut tr: Vec<Transversal> = (base.iter().zip(&distr))
            .map(|(&b, g)| Transversal::new(n, g, b))
            .collect();
        let mut c = 0;
        while c < consec {
            let g = match &mut prec {
                None => self.random_pr(11, 50, None),
                Some(v) => v
                    .pop()
                    .unwrap_or_else(|| raise(ErrorKind::IndexError, "pop from empty list")),
            };
            let (h, j) = strip(&g, &base, &tr);
            let mut y = j > base.len();
            if y && !pm::is_identity(&h) {
                y = false;
                base.push(moved(&h));
                distr.push(vec![]);
                tr.push(Transversal::default());
            }
            if y {
                c += 1;
                continue;
            }
            for l in 1..j {
                distr[l].push(h.clone());
                tr[l] = Transversal::new(n, &distr[l], base[l]);
            }
            c = 0;
        }
        if distr.len() < 2 {
            index_error();
        }
        (base, strong_gens_from_distr(&distr))
    }

    /// `baseswap(base, strong_gens, pos, ...)`.
    pub fn baseswap(
        &self,
        base: &[usize],
        strong_gens: &[P],
        pos: usize,
        randomized: bool,
        given: (Option<Vec<Transversal>>, Option<Vec<Vec<P>>>),
    ) -> (Vec<usize>, Vec<P>) {
        let (tr, distr) = given;
        let distr = distr.unwrap_or_else(|| distribute_gens(base, strong_gens));
        let tr = tr.unwrap_or_else(|| transversals_from_bsgs(base, &distr));
        let n = self.degree;
        if pos + 1 >= base.len() {
            index_error();
        }
        let size = tr[pos].points.len() * tr[pos + 1].points.len()
            / orbit_list(n, &distr[pos], base[pos + 1]).len();
        let mut t: Vec<P> = distr.get(pos + 2).cloned().unwrap_or_default();
        if randomized {
            let stab = Group::new(distr[pos].clone());
            let v = stab.schreier_vector(base[pos + 1]);
            while orbit_list(n, &t, base[pos]).len() != size {
                t.push(stab.random_stab(base[pos + 1], Some(&v), None));
            }
        } else {
            let mut gamma: PySet<usize> = tr[pos].points.iter().copied().collect();
            gamma.discard(&base[pos]);
            gamma.discard(&base[pos + 1]);
            while orbit_list(n, &t, base[pos]).len() != size {
                let Some(&g) = gamma.iter().next() else {
                    not_ported("StopIteration")
                };
                let x = tr[pos].get(g);
                let temp = (x.iter().position(|&y| y == base[pos + 1])).expect("a point");
                if !tr[pos + 1].has(temp) {
                    gamma = gamma.difference(&orbit(n, &t, g));
                } else {
                    let el = rmul(&[x, tr[pos + 1].get(temp)]);
                    if !orbit_list(n, &t, base[pos]).contains(&el[base[pos]]) {
                        t.push(el);
                        gamma = gamma.difference(&orbit(n, &t, base[pos]));
                    }
                }
            }
        }
        let mut distr = distr;
        distr[pos + 1] = t.clone();
        let mut base = base.to_vec();
        base.swap(pos, pos + 1);
        let mut strong = strong_gens_from_distr(&distr);
        for g in t {
            if !strong.contains(&g) {
                strong.push(g);
            }
        }
        (base, strong)
    }

    // -- elements -----------------------------------------------------------

    /// `coset_factor(g, True)`; empty if `g` is not in the group.
    pub fn coset_factor(&self, g: &[usize]) -> Vec<usize> {
        if g.len() != self.degree {
            value_error("g should be the same size as permutations of G");
        }
        let b = self.bsgs();
        let mut h = g.to_vec();
        let mut out = Vec::new();
        for (i, &x) in b.base.iter().enumerate() {
            let beta = h[x];
            out.push(beta);
            if beta == x {
                continue;
            }
            if !b.transversals[i].has(beta) {
                return vec![];
            }
            h = pm::rmul(&pm::invert(b.transversals[i].get(beta)), &h);
        }
        if pm::is_identity(&h) { out } else { vec![] }
    }

    /// `contains(g, strict)`.
    pub fn contains(&self, g: &P, strict: bool) -> bool {
        let mut g = g.clone();
        if g.len() != self.degree {
            if strict {
                return false;
            }
            if g.len() > self.degree {
                value_error("max element should not exceed the size");
            }
            let mut a = g.to_vec();
            a.extend(a.len()..self.degree);
            g = Rc::new(a);
        }
        self.gens.contains(&g) || !self.coset_factor(&g).is_empty()
    }

    /// `generator_product(g, original)`.
    pub fn generator_product(&self, g: &P, original: bool) -> Vec<P> {
        if pm::is_identity(g) {
            return vec![];
        }
        let b = self.bsgs();
        let word = |g: &P| -> Vec<P> {
            let Some(w) = b.words.get(g) else {
                raise(ErrorKind::KeyError, "a strong generator without its word")
            };
            w.iter()
                .flat_map(|s| self.generator_product(s, true))
                .collect()
        };
        if b.strong_gens.contains(g) {
            if !original || self.gens.contains(g) {
                return vec![g.clone()];
            }
            return word(g);
        }
        let gi = inv(g);
        if b.strong_gens.contains(&gi) {
            if !original || self.gens.contains(&gi) {
                return vec![g.clone()];
            }
            return word(&gi).iter().rev().map(inv).collect();
        }
        let mut out = Vec::new();
        for (i, j) in self.coset_factor(g).into_iter().enumerate() {
            for &s in &b.transversals[i].words[j] {
                let s = b
                    .strong_gens
                    .get(s)
                    .unwrap_or_else(|| value_error("the identity is not in list"));
                if original {
                    out.extend(self.generator_product(s, true));
                } else {
                    out.push(s.clone());
                }
            }
        }
        out
    }

    pub fn coset_rank(&self, g: &[usize]) -> Option<Int> {
        let factors = self.coset_factor(g);
        if factors.is_empty() {
            return None;
        }
        let bs = self.bsgs();
        let (mut rank, mut b) = (Int::ZERO, Int::ONE);
        for (i, k) in factors.iter().enumerate() {
            let j = bs.orbits[i].binary_search(k).expect("in its orbit");
            rank = &rank + &(&b * &big(j));
            b = &b * &big(bs.orbits[i].len());
        }
        Some(rank)
    }

    pub fn coset_unrank(&self, rank: &Int) -> Option<P> {
        if rank.is_negative() || *rank >= self.order() {
            return None;
        }
        let b = self.bsgs();
        let mut rank = rank.clone();
        let mut a: Vec<&P> = Vec::new();
        for (t, o) in b.transversals.iter().zip(&b.orbits) {
            let (q, c) = rank.div_mod(&big(o.len())).expect("not empty");
            rank = q;
            a.push(t.get(o[c.as_usize().expect("small")]));
        }
        Some(rmul(&a))
    }

    /// `list(generate(method='coset'))`.
    pub fn generate(&self) -> Vec<P> {
        let b = self.bsgs();
        if b.transversals.is_empty() {
            return self.gens.clone();
        }
        // the last level turns fastest, each from the left
        let mut out = vec![self.identity()];
        for (t, o) in b.transversals.iter().zip(&b.orbits).rev() {
            let mut next = Vec::with_capacity(out.len() * o.len());
            for p in &out {
                for &x in o {
                    next.push(rmul(&[t.get(x), p]));
                }
            }
            out = next;
            if out.len() > 5_000_000 {
                not_ported("the elements of a group of this size");
            }
        }
        out
    }

    pub fn elements(&self) -> &Vec<P> {
        self.elements.get_or_init(|| self.generate())
    }

    /// `list(generate_dimino())`.
    pub fn generate_dimino(&self) -> Vec<P> {
        let mut list = vec![self.identity()];
        let mut seen: HashSet<P> = list.iter().cloned().collect();
        for i in 0..self.gens.len() {
            let d = list.clone();
            let mut n = vec![self.identity()];
            while !n.is_empty() {
                for a in std::mem::take(&mut n) {
                    for g in &self.gens[..=i] {
                        let ag = rmul(&[&a, g]);
                        if seen.contains(&ag) {
                            continue;
                        }
                        for x in &d {
                            let ap = rmul(&[x, &ag]);
                            list.push(ap.clone());
                            seen.insert(ap.clone());
                            n.push(ap);
                        }
                    }
                }
            }
        }
        *self.order.borrow_mut() = Some(big(list.len()));
        self.order_sympy.set(false);
        list
    }

    pub fn order(&self) -> Int {
        if let Some(o) = &*self.order.borrow() {
            return o.clone();
        }
        let sym = self.is_sym.get() == Some(true);
        let alt = self.is_alt.get() == Some(true);
        let o = if sym || alt {
            self.order_sympy.set(true);
            let f = pm::factorial(self.degree);
            if sym {
                f
            } else {
                f.floor_div(&Int::from(2)).expect("two")
            }
        } else {
            let b = self.bsgs();
            (b.transversals.iter()).fold(Int::ONE, |m, t| &m * &big(t.points.len()))
        };
        *self.order.borrow_mut() = Some(o.clone());
        o
    }

    pub fn set_order(&self, o: Int) {
        *self.order.borrow_mut() = Some(o);
    }

    /// `self.order() // other.order()`.
    fn over(&self, other: &Group) -> Int {
        self.order().floor_div(&other.order()).expect("an order")
    }

    // -- orbits -------------------------------------------------------------

    pub fn orbit(&self, alpha: usize) -> PySet<usize> {
        orbit(self.degree, &self.gens, alpha)
    }

    pub fn orbits(&self) -> Vec<PySet<usize>> {
        orbits(self.degree, &self.gens)
    }

    /// `schreier_vector(alpha)`.
    pub fn schreier_vector(&self, alpha: usize) -> Vec<Option<i64>> {
        let mut v = vec![None; self.degree];
        if alpha >= self.degree {
            index_error();
        }
        v[alpha] = Some(-1);
        let mut orb = vec![alpha];
        let mut k = 0;
        while k < orb.len() {
            let b = orb[k];
            k += 1;
            for (i, g) in self.gens.iter().enumerate() {
                if v[g[b]].is_none() {
                    orb.push(g[b]);
                    v[g[b]] = Some(i as i64);
                }
            }
        }
        v
    }

    /// `orbit_rep(alpha, beta, schreier_vector)`; `None` for `False`.
    pub fn orbit_rep(&self, alpha: usize, beta: usize, v: Option<&[Option<i64>]>) -> Option<P> {
        let own;
        let v = match v {
            Some(v) => v,
            None => {
                own = self.schreier_vector(alpha);
                &own
            }
        };
        let at = |i: usize| v.get(i).copied().unwrap_or_else(|| index_error());
        let mut k = at(beta)?;
        let mut beta = beta;
        let mut a: Vec<&P> = Vec::new();
        while k != -1 {
            let g = &self.gens[k as usize];
            a.push(g);
            beta = g.iter().position(|&x| x == beta).expect("a point");
            k = at(beta).expect("a point of the orbit");
        }
        Some(if a.is_empty() {
            self.identity()
        } else {
            rmul(&a)
        })
    }

    pub fn stabilizer(&self, alpha: usize) -> Group {
        Group::new(stabilizer(self.degree, &self.gens, alpha))
    }

    /// `pointwise_stabilizer(points, incremental)`.
    pub fn pointwise_stabilizer(&self, points: &[usize], incremental: bool) -> Group {
        if !incremental {
            let mut gens = self.gens.clone();
            for &x in points {
                gens = stabilizer(self.degree, &gens, x);
            }
            return Group::new(gens);
        }
        let (_, strong, _) = self.schreier_sims_incremental(points, None);
        let gens: Vec<P> = (strong.into_iter())
            .filter(|g| points.iter().all(|&x| g[x] == x))
            .collect();
        if gens.is_empty() {
            return Group::trivial(self.degree);
        }
        Group::new(gens)
    }

    pub fn is_transitive(&self) -> bool {
        if let Some(t) = self.is_transitive.get() {
            return t;
        }
        let t = orbit_list(self.degree, &self.gens, 0).len() == self.degree;
        self.is_transitive.set(Some(t));
        t
    }

    /// `is_transitive(strict=False)`.
    pub fn is_transitive_up_to_fixed(&self) -> bool {
        self.is_transitive.get() == Some(true)
            || self.orbits().iter().filter(|o| o.len() > 1).count() == 1
    }

    pub fn transitivity_degree(&self) -> usize {
        if let Some(d) = self.transitivity_degree.get() {
            return d;
        }
        let n = self.degree;
        let mut g = self.clone();
        let mut d = n;
        for i in 0..n {
            if orbit_list(g.degree, &g.gens, i).len() != n - i {
                d = i;
                break;
            }
            g = g.stabilizer(i);
        }
        self.transitivity_degree.set(Some(d));
        d
    }

    // -- blocks -------------------------------------------------------------

    pub fn max_div(&self) -> usize {
        let n = self.degree;
        if n == 1 {
            return 1;
        }
        // n // (its least prime factor)
        (2..=n.max(2))
            .find(|x| n.is_multiple_of(*x))
            .map_or(1, |x| n / x)
    }

    /// `minimal_block(points)`; `None` for `False`.
    pub fn minimal_block(&self, points: &[usize]) -> Option<Vec<usize>> {
        if !self.is_transitive() {
            return None;
        }
        let n = self.degree;
        fn rep(num: usize, parents: &mut [usize]) -> usize {
            let mut r = num;
            while parents[r] != r {
                r = parents[r];
            }
            let mut t = num;
            while parents[t] != r {
                let up = parents[t];
                parents[t] = r;
                t = up;
            }
            r
        }
        let mut parents: Vec<usize> = (0..n).collect();
        let mut ranks = vec![1; n];
        let mut not_rep = Vec::new();
        let max_div = self.max_div();
        if points.len() > max_div {
            return Some(vec![0; n]);
        }
        for &p in &points[1..] {
            parents[p] = points[0];
            not_rep.push(p);
        }
        ranks[points[0]] = points.len();
        let mut i = 0;
        while i < not_rep.len() {
            let gamma = not_rep[i];
            i += 1;
            for g in &self.gens {
                let delta = rep(gamma, &mut parents);
                let a = rep(g[gamma], &mut parents);
                let b = rep(g[delta], &mut parents);
                if a == b {
                    continue;
                }
                let (a, b) = if ranks[a] >= ranks[b] { (a, b) } else { (b, a) };
                let total = ranks[a] + ranks[b];
                if total > max_div {
                    return Some(vec![0; n]);
                }
                parents[b] = a;
                ranks[a] = total;
                not_rep.push(b);
            }
        }
        let mut first: HashMap<usize, usize> = HashMap::default();
        Some(
            (0..n)
                .map(|i| *first.entry(rep(i, &mut parents)).or_insert(i))
                .collect(),
        )
    }

    /// The stabilizer of 0 that the block methods use.
    fn stabilizer_of_zero(&self, randomized: bool) -> Group {
        if !randomized {
            return self.stabilizer(0);
        }
        let v = self.schreier_vector(0);
        Group::new(
            (0..self.gens.len())
                .map(|_| self.random_stab(0, Some(&v), None))
                .collect(),
        )
    }

    pub fn is_primitive(&self, randomized: bool) -> bool {
        if let Some(p) = self.is_primitive.get() {
            return p;
        }
        if !self.is_transitive() {
            return false;
        }
        for mut orb in self.stabilizer_of_zero(randomized).orbits() {
            let x = orb.pop().expect("an orbit");
            if x != 0 {
                let block = self.minimal_block(&[0, x]).expect("transitive");
                if block.iter().any(|&e| e != 0) {
                    self.is_primitive.set(Some(false));
                    return false;
                }
            }
        }
        self.is_primitive.set(Some(true));
        true
    }

    /// `minimal_blocks(randomized)`; `None` for `False`.
    pub fn minimal_blocks(&self, randomized: bool) -> Option<Vec<Vec<usize>>> {
        if !self.is_transitive() {
            return None;
        }
        // (block, its numbers, the points of the first one)
        let mut blocks: Vec<(Vec<usize>, Vec<usize>, Vec<usize>)> = Vec::new();
        for mut orb in self.stabilizer_of_zero(randomized).orbits() {
            let x = orb.pop().expect("an orbit");
            if x == 0 {
                continue;
            }
            let block = self.minimal_block(&[0, x]).expect("transitive");
            let mut numbers: HashMap<usize, usize> = HashMap::default();
            let number: Vec<usize> = (block.iter())
                .map(|&b| {
                    let n = numbers.len();
                    *numbers.entry(b).or_insert(n)
                })
                .collect();
            let rep: Vec<usize> = (0..self.degree).filter(|&j| number[j] == 0).collect();
            let within = |a: &[usize], b: &[usize]| a.iter().all(|x| b.contains(x));
            let mut minimal = true;
            let mut keep = vec![true; blocks.len()];
            for (i, (_, _, r)) in blocks.iter().enumerate() {
                if r.len() > rep.len() && within(&rep, r) {
                    keep[i] = false;
                } else if r.len() < rep.len() && within(r, &rep) {
                    minimal = false;
                    break;
                }
            }
            let mut k = keep.iter();
            blocks.retain(|_| *k.next().expect("one each"));
            if minimal && blocks.iter().all(|b| b.1 != number) {
                blocks.push((block, number, rep));
            }
        }
        Some(blocks.into_iter().map(|b| b.0).collect())
    }

    // -- series and subgroups -----------------------------------------------

    /// The derived subgroup: the closure of the generators' commutators, in
    /// the order a Python set has them.
    pub fn derived_subgroup(&self) -> Group {
        let mut set: PySet<Af> = PySet::new();
        for p1 in &self.gens {
            for p2 in &self.gens {
                let mut c = vec![0; self.degree];
                for k in 0..self.degree {
                    c[p2[p1[k]]] = p1[p2[k]];
                }
                set.add(c);
            }
        }
        self.normal_closure(
            &Group::new(set.to_vec().into_iter().map(Rc::new).collect()),
            10,
        )
    }

    pub fn derived_series(&self) -> Vec<Group> {
        let mut out = vec![self.clone()];
        let mut current = self.clone();
        let mut next = self.derived_subgroup();
        while !current.is_subgroup(&next, true) {
            out.push(next.clone());
            current = next.clone();
            next = next.derived_subgroup();
        }
        out
    }

    pub fn lower_central_series(&self) -> Vec<Group> {
        let mut out = vec![self.clone()];
        let mut current = self.clone();
        let mut next = self.commutator(self, &current);
        while !current.is_subgroup(&next, true) {
            out.push(next.clone());
            current = next;
            next = self.commutator(self, &current);
        }
        out
    }

    /// `commutator(G, H)`.
    pub fn commutator(&self, g: &Group, h: &Group) -> Group {
        let mut out: Vec<P> = Vec::new();
        for a in &g.gens {
            for b in &h.gens {
                let c = rmul(&[b, a, &inv(b), &inv(a)]);
                if !out.contains(&c) {
                    out.push(c);
                }
            }
        }
        self.normal_closure(&Group::new(out), 10)
    }

    /// `normal_closure(other, k)`.
    pub fn normal_closure(&self, other: &Group, k: usize) -> Group {
        let id = self.identity();
        if other.gens.iter().all(|g| *g == id) {
            return other.clone();
        }
        let mut z = Group::new(other.gens.clone());
        let (mut base, mut strong, _) = z.schreier_sims_incremental(&[], None);
        let mut tr = transversals_from_bsgs(&base, &distribute_gens(&base, &strong));
        self.random_pr_init(10, 20, None);
        let outside = |c: &P, base: &[usize], tr: &[Transversal]| {
            let (h, j) = strip(c, base, tr);
            h != id || j != base.len() + 1
        };
        loop {
            z.random_pr_init(10, 10, None);
            for _ in 0..k {
                let g = self.random_pr(11, 50, None);
                let h = z.random_pr(11, 50, None);
                let conj = Rc::new(pm::conjugate(&h, &g));
                if outside(&conj, &base, &tr) {
                    let mut gens = z.gens.clone();
                    gens.push(conj.clone());
                    z = Group::new(gens);
                    strong.push(conj);
                    (base, strong, _) = z.schreier_sims_incremental(&base, Some(&strong));
                    tr = transversals_from_bsgs(&base, &distribute_gens(&base, &strong));
                }
            }
            let done = self.gens.iter().all(|g| {
                z.gens
                    .iter()
                    .all(|h| !outside(&Rc::new(pm::conjugate(h, g)), &base, &tr))
            });
            if done {
                return z;
            }
        }
    }

    /// `is_subgroup(G, strict)` for two of these.
    pub fn is_subgroup(&self, g: &Group, strict: bool) -> bool {
        if self.same(g) || self.gens[0].is_empty() {
            return true;
        }
        let rest = g.order().py_mod(&self.order()).expect("an order");
        if !rest.is_zero() {
            return false;
        }
        if self.degree != g.degree && (self.degree > g.degree || strict) {
            return false;
        }
        self.gens.iter().all(|x| g.contains(x, strict))
    }

    /// `is_normal(gr, strict)`.
    pub fn is_normal(&self, gr: &Group, strict: bool) -> bool {
        if !self.is_subgroup(gr, strict) {
            return false;
        }
        let (ds, dg) = (self.degree, gr.degree);
        if self.is_trivial() && (ds == dg || !strict) {
            return true;
        }
        if self.is_abelian.get() == Some(true) {
            return true;
        }
        let with = |g: &Group, n: usize| {
            let mut gens = g.gens.clone();
            gens.push(identity(n));
            Group::new(gens)
        };
        let mut own = Group::new(self.gens.clone());
        let mut gr = gr.clone();
        if !strict && ds < dg {
            own = with(&own, dg);
        } else if !strict && ds > dg {
            gr = with(&gr, ds);
        }
        gr.gens.iter().all(|g1| {
            (own.gens.iter()).all(|g2| !own.coset_factor(&rmul(&[g1, g2, &inv(g1)])).is_empty())
        })
    }

    pub fn is_trivial(&self) -> bool {
        self.gens.len() == 1 && pm::is_identity(&self.gens[0])
    }

    pub fn is_abelian(&self) -> bool {
        if let Some(a) = self.is_abelian.get() {
            return a;
        }
        let a = (self.gens.iter()).all(|x| self.gens.iter().all(|y| y <= x || pm::commutes(x, y)));
        self.is_abelian.set(Some(a));
        a
    }

    pub fn is_perfect(&self) -> bool {
        if self.is_perfect.get().is_none() {
            let p = self.equals(&self.derived_subgroup());
            self.is_perfect.set(Some(p));
        }
        self.is_perfect.get() == Some(true)
    }

    pub fn is_nilpotent(&self) -> bool {
        if let Some(n) = self.is_nilpotent.get() {
            return n;
        }
        let lcs = self.lower_central_series();
        let last = lcs.last().expect("not empty");
        let n = last.gens.iter().all(|g| **g == pm::identity(self.degree));
        if n {
            self.is_solvable.set(Some(true));
        }
        self.is_nilpotent.set(Some(n));
        n
    }

    pub fn is_solvable(&self) -> bool {
        if let Some(n) = self.is_solvable.get() {
            return n;
        }
        if !self.order().is_even() {
            return true;
        }
        let ds = self.derived_series();
        let last = ds.last().expect("not empty");
        let n = last.gens.iter().all(|g| **g == pm::identity(self.degree));
        self.is_solvable.set(Some(n));
        n
    }

    /// `is_elementary(p)`.
    pub fn is_elementary(&self, p: &Int) -> bool {
        self.is_abelian() && self.gens.iter().all(|g| pm::order(g) == *p)
    }

    pub fn composition_series(&self) -> Vec<Group> {
        let der = self.derived_series();
        if !(der.last().expect("not empty").gens.iter()).all(|g| pm::is_identity(g)) {
            raise(ErrorKind::NotImplementedError, "Group should be solvable");
        }
        let mut series: Vec<Group> = Vec::new();
        for i in 0..der.len() - 1 {
            let mut h = der[i + 1].clone();
            let mut up: Vec<Group> = Vec::new();
            for g in &der[i].gens {
                let mut g = g.clone();
                let k = h.extended(&g);
                let mut down = Vec::new();
                for (p, e) in factors(&k.over(&h)) {
                    for _ in 0..e {
                        down.push(h.extended(&g));
                        g = power(&g, &p);
                    }
                }
                down.extend(up);
                up = down;
                h = k;
            }
            match up.first_mut() {
                Some(first) => *first = der[i].clone(),
                None => raise(ErrorKind::IndexError, "list assignment index out of range"),
            }
            series.extend(up);
        }
        series.push(der[der.len() - 1].clone());
        series
    }

    pub fn abelian_invariants(&self) -> Vec<Int> {
        if self.is_trivial() {
            return vec![];
        }
        let mut gens = self.gens.clone();
        let mut out: Vec<Int> = Vec::new();
        let mut g = self.clone();
        let h = g.derived_subgroup();
        for (p, _) in sorted_factors(&g.order()) {
            let mut ranks: Vec<u64> = Vec::new();
            loop {
                let pows: Vec<P> = (gens.iter())
                    .map(|x| power(x, &p))
                    .filter(|x| !h.contains(x, true))
                    .collect();
                let k = if pows.is_empty() {
                    h.clone()
                } else {
                    let mut all = h.gens.clone();
                    all.extend(pows.iter().cloned());
                    Group::new(all)
                };
                let r = g.over(&k);
                g = k;
                gens = pows;
                if r == 1 {
                    break;
                }
                let m = rsympy_ntheory::multiplicity(&p, &r);
                ranks.push(m.unwrap_or_else(|e| value_error(e.to_string())));
            }
            if let Some(&first) = ranks.first() {
                let mut pows = vec![Int::ONE; first as usize];
                for &i in &ranks {
                    for x in &mut pows[..i as usize] {
                        *x = &*x * &p;
                    }
                }
                out.extend(pows);
            }
        }
        out.in_order();
        out
    }

    // -- centralizers -------------------------------------------------------

    pub fn center(&self) -> Group {
        self.center.get_or_init(|| self.centralizer(self)).clone()
    }

    /// `centralizer(other)` for a group.
    pub fn centralizer(&self, other: &Group) -> Group {
        if other.is_trivial() || self.is_trivial() {
            return self.clone();
        }
        let degree = self.degree;
        let id = self.identity();
        let mut orbits = other.orbits();
        orbits.in_order_by_key(|o| std::cmp::Reverse(o.len()));
        let mut long_base: Vec<usize> = Vec::new();
        let mut reps = Vec::new();
        let mut descr = vec![0; degree];
        for (i, o) in orbits.iter().enumerate() {
            let o = o.to_vec();
            reps.push(o[0]);
            for &x in &o {
                match descr.get_mut(x) {
                    Some(d) => *d = i,
                    None => index_error(),
                }
            }
            long_base.extend(o);
        }
        let (mut base, strong, _) = self.schreier_sims_incremental(&long_base, None);
        let distr = distribute_gens(&base, &strong);
        let trivial = |g: &Vec<P>| g.len() == 1 && g[0] == id;
        let len = distr
            .iter()
            .position(trivial)
            .unwrap_or(base.len().saturating_sub(1));
        base.truncate(len);
        let Some(&last) = base.last() else {
            index_error();
        };
        let j = (orbits.iter())
            .position(|o| o.contains(&last))
            .unwrap_or(orbits.len() - 1);
        let tr: Vec<Transversal> = (0..=j)
            .map(|j| Transversal::new(other.degree, &other.gens, reps[j]))
            .collect();
        let tests: Vec<Test> = (0..len)
            .map(|l| -> Test {
                let b = base[l];
                if reps.contains(&b) {
                    return Box::new(|_| true);
                }
                let (tr, reps, descr) = (&tr, &reps, &descr);
                Box::new(move |words: &[P]| {
                    let g = &words[l];
                    let i = descr[b];
                    g[b] == tr[i].get(b)[g[reps[i]]]
                })
            })
            .collect();
        let prop = |g: &P| (other.gens.iter()).all(|x| pm::rmul(g, x) == pm::rmul(x, g));
        self.subgroup_search(&prop, Some((base.clone(), strong)), Some(tests), None)
    }

    /// `subgroup_search(prop, base, strong_gens, tests, init_subgroup)`.
    pub fn subgroup_search(
        &self,
        prop: &dyn Fn(&P) -> bool,
        given: Option<(Vec<usize>, Vec<P>)>,
        tests: Option<Vec<Test>>,
        init: Option<Group>,
    ) -> Group {
        let (base, strong_gens) = given.unwrap_or_else(|| {
            let (b, s, _) = self.schreier_sims_incremental(&[], None);
            (b, s)
        });
        let n = base.len();
        let degree = self.degree;
        let id = self.identity();
        let mut ordering = base_ordering(&base, degree);
        ordering.push(degree as i64);
        ordering.push(-1);
        let ord = |x: usize| ordering[x];
        let distr = distribute_gens(&base, &strong_gens);
        let tr = transversals_from_bsgs(&base, &distr);
        let basic: Vec<&Vec<usize>> = tr.iter().map(|t| &t.points).collect();
        let init = init.unwrap_or_else(|| Group::trivial(degree));
        let get_reps = |orbits: &[PySet<usize>]| -> Vec<usize> {
            (orbits.iter())
                .map(|o| *o.iter().min_by_key(|x| ord(**x)).expect("an orbit"))
                .collect()
        };
        let mut f = n as i64 - 1;
        let mut l = f;
        if n == 0 {
            index_error();
        }
        let (res_base, mut res_strong, _) = init.schreier_sims_incremental(&base, None);
        let mut res_distr = distribute_gens(&res_base, &res_strong);
        let mut res_gens = init.gens.clone();
        let sizes = |distr: &[Vec<P>], at: &[usize]| -> Vec<Vec<bool>> {
            (0..n)
                .map(|i| {
                    let mut has = vec![false; degree];
                    for x in orbit_list(degree, &distr[i], at[i]) {
                        has[x] = true;
                    }
                    has
                })
                .collect()
        };
        let count = |has: &Vec<bool>| has.iter().filter(|x| **x).count();
        let mut init_orbits = sizes(&res_distr, &res_base);
        let mut reps: Vec<Vec<usize>> = vec![vec![]; n];
        let mut orbs = orbits(degree, &res_distr[f as usize]);
        reps[f as usize] = get_reps(&orbs);
        match reps[f as usize].iter().position(|&x| x == base[f as usize]) {
            Some(i) => {
                reps[f as usize].remove(i);
            }
            None => value_error("list.remove(x): x not in list"),
        }
        let mut c = vec![0usize; n];
        let mut sorted: Vec<Vec<usize>> = (basic.iter())
            .map(|o| {
                let mut o = o.to_vec();
                o.in_order_by_key(|&x| ord(x));
                o
            })
            .collect();
        let mut mu = vec![0usize; n];
        let mut nu = vec![0usize; n];
        let new_nu = |l: usize, sorted: &[Vec<usize>], init_orbits: &[Vec<bool>]| {
            let i = basic[l].len() as i64 + 1 - count(&init_orbits[l]) as i64;
            let len = sorted[l].len() as i64;
            if i >= len {
                degree
            } else if i < 0 {
                sorted[l][(i + len) as usize]
            } else {
                sorted[l][i as usize]
            }
        };
        mu[l as usize] = degree + 1;
        nu[l as usize] = new_nu(l as usize, &sorted, &init_orbits);
        let mut words: Vec<P> = vec![id.clone(); n];
        let test = |l: usize, words: &[P]| tests.as_ref().is_none_or(|t| t[l](words));
        let position = |p: &P, x: usize| p.iter().position(|&y| y == x).expect("a point");
        loop {
            while l < n as i64 - 1 {
                let k = l as usize;
                let point = words[k][base[k]];
                if !(reps[k].contains(&point)
                    && ord(mu[k]) < ord(point)
                    && ord(point) < ord(nu[k])
                    && test(k, &words))
                {
                    break;
                }
                let gens = stabilizer(degree, &res_distr[k], point);
                orbs = self::orbits(degree, &gens);
                res_distr[k + 1] = gens;
                reps[k + 1] = get_reps(&orbs);
                l += 1;
                let k = l as usize;
                let mut temp: Vec<usize> = basic[k].iter().map(|&x| words[k - 1][x]).collect();
                temp.in_order_by_key(|&x| ord(x));
                sorted[k] = temp;
                let mut new_mu = degree + 1;
                for i in 0..k {
                    if init_orbits[i][base[k]] {
                        let candidate = words[i][base[i]];
                        if ord(candidate) > ord(new_mu) {
                            new_mu = candidate;
                        }
                    }
                }
                mu[k] = new_mu;
                nu[k] = new_nu(k, &sorted, &init_orbits);
                c[k] = 0;
                let gamma = position(&words[k - 1], sorted[k][0]);
                words[k] = rmul(&[&words[k - 1], tr[k].get(gamma)]);
            }
            let k = l as usize;
            let g = words[k].clone();
            let point = g[base[k]];
            if l == n as i64 - 1
                && ord(mu[k]) < ord(point)
                && ord(point) < ord(nu[k])
                && reps[k].contains(&point)
                && test(k, &words)
                && prop(&g)
            {
                res_gens.push(g.clone());
                res_strong.push(g);
                res_distr = distribute_gens(&base, &res_strong);
                init_orbits = sizes(&res_distr, &base);
                reps[f as usize] = get_reps(&orbs);
                l = f;
            }
            while l >= 0 && c[l as usize] + 1 == basic[l as usize].len() {
                l -= 1;
            }
            if l == -1 {
                return Group::new(res_gens);
            }
            let k = l as usize;
            if l < f {
                f = l;
                c[k] = 0;
                reps[k] = get_reps(&self::orbits(degree, &res_distr[k]));
                mu[k] = degree + 1;
                nu[k] = new_nu(k, &sorted, &init_orbits);
            }
            c[k] += 1;
            let at = sorted[k][c[k]];
            words[k] = if l == 0 {
                tr[k].get(at).clone()
            } else {
                let gamma = position(&words[k - 1], at);
                rmul(&[&words[k - 1], tr[k].get(gamma)])
            };
        }
    }

    // -- cosets -------------------------------------------------------------

    /// `coset_transversal(H)`.
    pub fn coset_transversal(&self, h: &Group) -> Vec<P> {
        if !h.is_subgroup(self, true) {
            value_error("The argument must be a subgroup");
        }
        if h.order() == 1 {
            return self.elements().clone();
        }
        let hb = h.bsgs();
        self.compute_bsgs(&hb.base);
        let b = self.bsgs();
        let ordering = base_ordering(&b.base, self.degree);
        let id = self.identity();
        let tr: Vec<Vec<P>> = (b.transversals.iter().zip(&b.base))
            .map(|(t, &x)| {
                let mut v: Vec<P> = t.items().map(|(_, p)| p.clone()).collect();
                v.in_order_by_key(|p| ordering[p[x]]);
                v
            })
            .collect();
        let h_stabs = h.basic_stabilizers();
        let g_stabs = self.basic_stabilizers();
        let indices: Vec<Int> = (g_stabs.iter().zip(&h_stabs))
            .map(|(x, y)| x.over(y))
            .collect();
        let mut t: Vec<P> = if g_stabs.len() > h_stabs.len() {
            g_stabs[h_stabs.len()].elements().clone()
        } else {
            vec![id.clone()]
        };
        for l in (0..h_stabs.len()).rev() {
            let full = |n: usize| big(n) == indices[l];
            let mut next: Vec<P> = Vec::new();
            for u in &tr[l] {
                if *u == id {
                    continue;
                }
                let lowest = ordering[u[b.base[l]]];
                for x in &t {
                    let p = mul(x, u);
                    if hb.orbits[l].iter().all(|&y| ordering[p[y]] >= lowest) {
                        next.push(p);
                    }
                    if full(t.len() + next.len()) {
                        break;
                    }
                }
                if full(t.len() + next.len()) {
                    break;
                }
            }
            t.extend(next);
        }
        match t.iter().position(|p| *p == id) {
            Some(i) => {
                t.remove(i);
            }
            None => value_error("list.remove(x): x not in list"),
        }
        t.insert(0, id);
        t
    }

    /// `_coset_representative(g, H)`.
    pub fn coset_representative(&self, g: &P, h: &Group) -> P {
        if h.order() == 1 {
            return g.clone();
        }
        let hb = h.bsgs();
        if !self.base().starts_with(&hb.base) {
            self.compute_bsgs(&hb.base);
        }
        let b = self.bsgs();
        let ordering = base_ordering(&b.base, self.degree);
        // on the way down: x := h * x * u**-1; on the way up: x * u
        let mut x = g.clone();
        let mut ups: Vec<P> = Vec::new();
        for l in 0..hb.orbits.len() {
            let gamma = *(hb.orbits[l].iter())
                .min_by_key(|&&y| ordering[x[y]])
                .expect("an orbit");
            let hx = (hb.transversals[l].items())
                .map(|(_, p)| p)
                .find(|p| p[b.base[l]] == gamma)
                .unwrap_or_else(|| value_error(format!("{gamma} is not in list")));
            x = mul(hx, &x);
            if l + 1 < hb.orbits.len() {
                let at = x[b.base[l]];
                let u = (b.transversals[l].items())
                    .map(|(_, p)| p)
                    .find(|p| p[b.base[l]] == at)
                    .or_else(|| b.transversals[l].items().last().map(|(_, p)| p))
                    .expect("a transversal")
                    .clone();
                x = mul(&x, &inv(&u));
                ups.push(u);
            }
        }
        for u in ups.iter().rev() {
            x = mul(&x, u);
        }
        x
    }

    /// `coset_table(H)`; `None` if the loop ends without a table.
    pub fn coset_table(&self, h: &Group) -> Option<Vec<Vec<usize>>> {
        if !h.is_subgroup(self, true) {
            value_error("The argument must be a subgroup");
        }
        let t = self.coset_transversal(h);
        let n = t.len();
        let place: HashMap<&P, usize> = t.iter().enumerate().rev().map(|(i, p)| (p, i)).collect();
        let a: Vec<P> = self.gens.iter().flat_map(|g| [g.clone(), inv(g)]).collect();
        let mut table: Vec<Vec<usize>> = (t.iter())
            .map(|p| {
                a.iter()
                    .map(|x| {
                        let r = self.coset_representative(&mul(p, x), h);
                        (place.get(&r).copied())
                            .unwrap_or_else(|| value_error("the element is not in list"))
                    })
                    .collect()
            })
            .collect();
        let mut gamma = 1;
        for alpha in 0..n {
            for k in 0..a.len() {
                let beta = table[alpha][k];
                if beta >= gamma {
                    if beta > gamma {
                        for x in 0..a.len() {
                            let z = table[gamma][x];
                            table[gamma][x] = table[beta][x];
                            table[beta][x] = z;
                            for row in &mut table {
                                if row[x] == beta {
                                    row[x] = gamma;
                                } else if row[x] == gamma {
                                    row[x] = beta;
                                }
                            }
                        }
                    }
                    gamma += 1;
                }
                if gamma as i64 >= n as i64 - 1 {
                    return Some(table);
                }
            }
        }
        None
    }

    /// `conjugacy_class(x)`.
    pub fn conjugacy_class(&self, x: &P) -> Vec<P> {
        let mut out = vec![x.clone()];
        let mut seen: HashSet<P> = out.iter().cloned().collect();
        let mut k = 0;
        while k < out.len() {
            for s in &self.gens {
                let c = mul(&mul(s, &out[k]), &inv(s));
                if seen.insert(c.clone()) {
                    out.push(c);
                }
            }
            k += 1;
        }
        out
    }

    pub fn conjugacy_classes(&self) -> Vec<Vec<P>> {
        let mut known: HashSet<P> = HashSet::from_iter([self.identity()]);
        let mut out = vec![vec![self.identity()]];
        for x in self.generate() {
            if !known.contains(&x) {
                let class = self.conjugacy_class(&x);
                known.extend(class.iter().cloned());
                out.push(class);
            }
        }
        out
    }

    // -- which group it is --------------------------------------------------

    /// `_eval_is_alt_sym_naive(only_sym, only_alt)`.
    pub fn alt_sym_naive(&self, only_sym: bool, only_alt: bool) -> bool {
        if only_sym && only_alt {
            value_error(format!(
                "Both {} and {} cannot be set to True",
                "True", "True"
            ));
        }
        let full = pm::factorial(self.degree);
        let order = self.order();
        if order == full {
            self.is_sym.set(Some(true));
            self.is_alt.set(Some(false));
            return !only_alt;
        }
        if &order * &Int::from(2) == full {
            self.is_sym.set(Some(false));
            self.is_alt.set(Some(true));
            return !only_sym;
        }
        false
    }

    /// `_eval_is_alt_sym_monte_carlo(eps)`.
    pub fn alt_sym_monte_carlo(&self, eps: f64) -> bool {
        let n = self.degree;
        let c_n = if n < 17 { 0.34 } else { 0.57 };
        let d_n = c_n * 2f64.ln() / (n as f64).ln();
        let times = (-eps.ln() / d_n) as i64;
        (0..times).any(|_| check_cycles_alt_sym(&self.random_pr(11, 50, None)))
    }

    /// `is_alt_sym(eps)`.
    pub fn is_alt_sym(&self, eps: f64) -> bool {
        let (sym, alt) = (self.is_sym.get(), self.is_alt.get());
        if sym == Some(true) || alt == Some(true) {
            return true;
        }
        if sym == Some(false) && alt == Some(false) {
            return false;
        }
        if self.degree < 8 {
            return self.alt_sym_naive(false, false);
        }
        if self.is_transitive() {
            return self.alt_sym_monte_carlo(eps);
        }
        self.is_sym.set(Some(false));
        self.is_alt.set(Some(false));
        false
    }

    fn sym_or_alt(&self, want_sym: bool) -> bool {
        let known = if want_sym { &self.is_sym } else { &self.is_alt };
        if let Some(b) = known.get() {
            return b;
        }
        if self.degree < 8 {
            return self.alt_sym_naive(want_sym, !want_sym);
        }
        if !self.is_transitive() {
            self.is_sym.set(Some(false));
            self.is_alt.set(Some(false));
            return false;
        }
        if self.alt_sym_monte_carlo(0.05) {
            let even = self.even();
            self.is_sym.set(Some(!even));
            self.is_alt.set(Some(even));
            return even != want_sym;
        }
        self.alt_sym_naive(want_sym, !want_sym)
    }

    pub fn is_symmetric(&self) -> bool {
        self.sym_or_alt(true)
    }

    pub fn is_alternating(&self) -> bool {
        self.sym_or_alt(false)
    }

    pub fn is_cyclic(&self) -> bool {
        if let Some(c) = self.is_cyclic.get() {
            return c;
        }
        let answer = |c: bool| {
            self.is_cyclic.set(Some(c));
            c
        };
        if self.gens.len() == 1 {
            self.is_abelian.set(Some(true));
            return answer(true);
        }
        if self.is_abelian.get() == Some(false) {
            return answer(false);
        }
        let order = self.order();
        if order < Int::from(6) {
            self.is_abelian.set(Some(true));
            if order != 4 {
                return answer(true);
            }
        }
        let factors = factors(&order);
        if factors.iter().all(|f| f.1 == 1) {
            if self.is_abelian.get() == Some(true) {
                return answer(true);
            }
            let primes: Vec<Int> = factors.iter().map(|f| f.0.clone()).collect();
            if distinct_primes_lemma(primes) {
                self.is_abelian.set(Some(true));
                return answer(true);
            }
        }
        if !self.is_abelian() {
            return answer(false);
        }
        answer(factors.iter().filter(|f| f.1 > 1).all(|(p, _)| {
            let n = order.floor_div(p).expect("a prime");
            self.gens.iter().any(|g| !pm::is_identity(&power(g, &n)))
        }))
    }

    pub fn is_dihedral(&self) -> bool {
        if let Some(d) = self.is_dihedral.get() {
            return d;
        }
        let d = self.find_dihedral();
        self.is_dihedral.set(Some(d));
        d
    }

    fn find_dihedral(&self) -> bool {
        let order = self.order();
        let two = Int::from(2);
        if !order.is_even() {
            return false;
        }
        if order == 2 {
            return true;
        }
        if order == 4 {
            return !self.is_cyclic();
        }
        if self.is_abelian() {
            return false;
        }
        let n = order.floor_div(&two).expect("two");
        let turns = |x: &P, y: &P| mul(&mul(y, x), y) == inv(x);
        if let [x, y] = &self.gens[..] {
            let (mut x, mut y) = (x, y);
            let (mut a, mut b) = (pm::order(x), pm::order(y));
            if a < b {
                (x, y, a, b) = (y, x, b, a);
            }
            if a == 2 && b == 2 {
                return true;
            }
            if a == n && b == 2 && turns(x, y) {
                return true;
            }
        }
        let (mut order_2, mut order_n) = (vec![], vec![]);
        for p in self.elements() {
            let k = pm::order(p);
            if k == 2 {
                order_2.push(p);
            } else if k == n {
                order_n.push(p);
            }
        }
        let odd = n.py_mod(&two).expect("two");
        if big(order_2.len()) != &(&n + &Int::ONE) - &odd || order_n.is_empty() {
            return false;
        }
        let x = order_n[0];
        let mut y = order_2[0];
        if n.is_even() && *y == power(x, &n.floor_div(&two).expect("two")) {
            y = order_2[1];
        }
        turns(x, y)
    }
}

/// `factorint` with the primes in order, as `primefactors` has them.
pub fn sorted_factors(n: &Int) -> Vec<(Int, u64)> {
    let mut f = factors(n);
    f.in_order();
    f
}

/// `PermutationGroup._distinct_primes_lemma(primes)`.
pub fn distinct_primes_lemma(mut primes: Vec<Int>) -> bool {
    primes.in_order();
    (0..primes.len()).all(|i| {
        primes[i + 1..]
            .iter()
            .all(|q| q.py_mod(&primes[i]).expect("a prime") != 1)
    })
}
