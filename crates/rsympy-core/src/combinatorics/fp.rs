//! `combinatorics.fp_groups`: finitely presented groups, their subgroups
//! and presentations.

use std::cell::{Cell, RefCell};
use std::rc::Rc;

use rsympy_num::Int;

use crate::ctx::with_py_random;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::symbol::symbol;

use super::coset::{self, CosetTable, Options};
use super::free::{self, Free, FreeGroup, W};
use super::group::Group;
use super::homs::{Gp, Hom, HomData};
use super::rewriting::Rewriting;

/// What `order()` answers: an int, an `Integer`, the float of a quotient of
/// ints, or `oo`.
#[derive(Clone, Debug)]
pub enum Order {
    Int(Int),
    Integer(Int),
    Float(f64),
    Rational(Int, Int),
    Infinity,
}

impl Order {
    /// Whether it is the number `n`.
    pub fn is(&self, n: &Int) -> bool {
        match self {
            Order::Int(i) | Order::Integer(i) => i == n,
            Order::Float(x) => Some(*x) == n.as_i64().map(|n| n as f64),
            _ => false,
        }
    }

    pub fn is_infinite(&self) -> bool {
        matches!(self, Order::Infinity)
    }

    /// The order of a group that has one.
    pub fn int(&self) -> Int {
        match self {
            Order::Int(i) | Order::Integer(i) => i.clone(),
            Order::Float(x) if x.fract() == 0.0 && x.abs() < 9e15 => Int::from(*x as i64),
            _ => not_ported("an order that is no integer"),
        }
    }

    pub fn same(&self, other: &Order) -> bool {
        match (self, other) {
            (Order::Infinity, Order::Infinity) => true,
            (Order::Infinity, _) | (_, Order::Infinity) => false,
            (Order::Rational(a, b), Order::Rational(c, d)) => a == c && b == d,
            (Order::Rational(..), _) | (_, Order::Rational(..)) => false,
            (a, b) => a.is(&b.int()),
        }
    }
}

/// An `FpGroup`.
#[derive(Clone)]
pub struct FpGroup(pub Rc<FpData>);

pub struct FpData {
    pub free: Free,
    pub generators: Vec<W>,
    pub relators: Rc<Vec<W>>,
    /// Whether `relators` is a tuple, as `subgroup` gives it, and no list.
    pub relators_tuple: Cell<bool>,
    pub table: RefCell<Option<CosetTable>>,
    pub standardized: Cell<bool>,
    pub order: RefCell<Option<Order>>,
    /// `_rewriting_system`; made when it is first used.
    pub rewriting: RefCell<Option<Rewriting>>,
    /// `_perm_isomorphism`.
    pub perm: RefCell<Option<(Group, Rc<HomData>)>>,
}

impl std::ops::Deref for FpGroup {
    type Target = FpData;
    fn deref(&self) -> &FpData {
        &self.0
    }
}

pub fn generators(free: &FreeGroup) -> Vec<W> {
    (0..free.rank()).map(|k| free::letter(2 * k)).collect()
}

fn not_implemented(m: &str) -> ! {
    raise(ErrorKind::NotImplementedError, m)
}

impl FpGroup {
    /// `FpGroup(free, relators)`.
    pub fn new(free: &Free, relators: Vec<W>) -> FpGroup {
        FpGroup::with(free, generators(free), relators)
    }

    /// The same with the generators that `free` has.
    pub fn with(free: &Free, generators: Vec<W>, relators: Vec<W>) -> FpGroup {
        FpGroup(Rc::new(FpData {
            free: free.clone(),
            generators,
            relators: Rc::new(relators),
            relators_tuple: Cell::new(false),
            table: RefCell::new(None),
            standardized: Cell::new(false),
            order: RefCell::new(None),
            rewriting: RefCell::new(None),
            perm: RefCell::new(None),
        }))
    }

    /// `str(group)`.
    pub fn text(&self) -> String {
        if self.free.rank() > 30 {
            return format!("<fp group with {} generators>", self.free.rank());
        }
        let gens = free::tuple_text(&self.free, &self.generators);
        format!("<fp group on the generators {gens}>")
    }

    /// `f(group._rewriting_system)`.
    pub fn with_rewriting<T>(&self, f: impl FnOnce(&mut Rewriting) -> T) -> T {
        let mut r = self.rewriting.borrow_mut();
        let r =
            r.get_or_insert_with(|| Rewriting::new(&self.generators, &self.relators, &self.text()));
        f(r)
    }

    pub fn reduce(&self, w: &W) -> W {
        self.with_rewriting(|r| r.reduce(w, None))
    }

    /// `equals(word1, word2)`.
    pub fn equals(&self, a: &W, b: &W) -> Option<bool> {
        let w = free::mul(a, &free::inv(b));
        self.with_rewriting(|r| {
            if r.reduce(&w, None).is_identity() {
                return Some(true);
            }
            (r.confluent() == Some(true)).then_some(false)
        })
    }

    /// `subgroup(gens, C, homomorphism)`: the group, and for each of its
    /// generators the element it stands for.
    pub fn subgroup(
        &self,
        gens: &[W],
        c: Option<CosetTable>,
        homomorphism: bool,
    ) -> (FpGroup, Vec<W>) {
        let mut c = c.unwrap_or_else(|| {
            coset::enumerate_r(&self.free, &self.relators, gens, &Options::default())
        });
        let p = reidemeister_presentation(&mut c, homomorphism);
        let group = if p.gens.is_empty() {
            FpGroup::new(&FreeGroup::named(&[]), vec![])
        } else {
            let g = FpGroup::with(&p.free, p.gens, p.rels);
            g.relators_tuple.set(true);
            g
        };
        (group, p.elements)
    }

    /// `coset_enumeration(H, strategy, ...)`.
    pub fn coset_enumeration(&self, h: &[W], by_relators: bool, o: &Options) -> CosetTable {
        let mut c = if by_relators {
            coset::enumerate_r(&self.free, &self.relators, h, o)
        } else {
            coset::enumerate_c(&self.free, &self.relators, h, o)
        };
        if c.is_complete() {
            c.compress();
        }
        c
    }

    /// `coset_table(H, strategy, ...)`.
    pub fn coset_table(&self, h: &[W], by_relators: bool, o: &Options) -> coset::Rows {
        if !h.is_empty() {
            let mut c = self.coset_enumeration(h, by_relators, o);
            c.standardize();
            return c.table;
        }
        let mut table = self.table.borrow_mut();
        let made = table.is_some();
        let c = table.get_or_insert_with(|| self.coset_enumeration(&[], by_relators, o));
        if !made || !self.standardized.get() {
            c.standardize();
            self.standardized.set(true);
        }
        c.table.clone()
    }

    /// `order()`.
    pub fn order(&self) -> Order {
        if let Some(o) = &*self.order.borrow() {
            return o.clone();
        }
        let o = self.find_order();
        *self.order.borrow_mut() = Some(o.clone());
        o
    }

    fn find_order(&self) -> Order {
        if let Some(c) = &*self.table.borrow() {
            return Order::Int(Int::from(c.table.len() as i64));
        }
        if self.relators.is_empty() {
            return free_order(&self.free);
        }
        if self.generators.len() == 1 {
            let mut g = Int::ZERO;
            for r in self.relators.iter() {
                let Some(s) = r.0.first() else {
                    raise(ErrorKind::IndexError, "tuple index out of range");
                };
                g = g.gcd(&Int::from(s.1));
            }
            return Order::Integer(g);
        }
        if self.is_infinite() {
            return Order::Infinity;
        }
        let Some((gens, c)) = self.finite_index_subgroup() else {
            raise(
                ErrorKind::RecursionError,
                "maximum recursion depth exceeded",
            );
        };
        let index = Int::from(c.table.len() as i64);
        match self.subgroup(&gens, Some(c), false).0.order() {
            Order::Int(o) => Order::Int(&index * &o),
            Order::Integer(o) => Order::Integer(&index * &o),
            o => o,
        }
    }

    /// `_is_infinite()`.
    pub fn is_infinite(&self) -> bool {
        let used: Vec<W> = (self.relators.iter())
            .flat_map(|r| r.contains_generators())
            .collect();
        if !self.generators.iter().all(|g| used.contains(g)) {
            return true;
        }
        // whether 0 is an invariant factor of the matrix
        let rows: Vec<Vec<Int>> = (self.relators.iter())
            .map(|r| {
                (self.generators.iter())
                    .map(|g| Int::from(r.exponent_sum(g)))
                    .collect()
            })
            .collect();
        rank(&rows) < rows.len().min(self.generators.len())
    }

    /// `_finite_index_subgroup()`.
    pub fn finite_index_subgroup(&self) -> Option<(Vec<W>, CosetTable)> {
        let generator = self.most_frequent_generator();
        let mut rels = self.generators.clone();
        rels.extend(self.relators.iter().cloned());
        let mut s = vec![generator.clone()];
        if self.generators.len() != 2 {
            let mut rand = free::identity();
            let mut i = 0;
            while (rels.contains(&rand) || rels.contains(&free::inv(&rand)) || rand.is_identity())
                && i < 10
            {
                rand = self.random();
                i += 1;
            }
            s.push(rand);
        }
        s.extend(self.generators.iter().filter(|g| **g != generator).cloned());
        let (half1, half2) = s.split_at(s.len().div_ceil(2));
        let mut drafts: [Option<CosetTable>; 2] = [None, None];
        let mut m = 200;
        while m / 2 < coset::MAX_LIMIT {
            m = m.min(coset::MAX_LIMIT);
            for (half, draft) in [half1, half2].into_iter().zip(&mut drafts) {
                let mut c = self.coset_enumeration(
                    half,
                    true,
                    &Options {
                        max_cosets: Some(m),
                        draft: draft.as_ref(),
                        incomplete: true,
                        modified: false,
                    },
                );
                if c.is_complete() {
                    c.compress();
                    return Some((half.to_vec(), c));
                }
                *draft = Some(c);
            }
            m *= 2;
        }
        None
    }

    pub fn most_frequent_generator(&self) -> W {
        let count = |g: &W| {
            self.relators
                .iter()
                .map(|r| r.generator_count(g))
                .sum::<i64>()
        };
        let counts: Vec<i64> = self.generators.iter().map(count).collect();
        let Some(max) = counts.iter().max() else {
            raise(ErrorKind::ValueError, "max() iterable argument is empty");
        };
        let k = counts.iter().position(|c| c == max).expect("the largest");
        self.generators[k].clone()
    }

    /// `random()`, with the numbers of Python's own generator.
    pub fn random(&self) -> W {
        let below = |n: usize| {
            with_py_random(|r| r.randbelow(&Int::from(n as i64)))
                .as_usize()
                .expect("an index")
        };
        let mut r = free::identity();
        for _ in 0..2 + below(2) {
            if self.generators.is_empty() {
                raise(
                    ErrorKind::IndexError,
                    "Cannot choose from an empty sequence",
                );
            }
            let g = &self.generators[below(self.generators.len())];
            r = free::mul(&r, &free::pow(g, [1, -1][below(2)]));
        }
        r
    }

    /// `index(H, strategy)`.
    pub fn index(&self, h: &[W], by_relators: bool) -> Order {
        let c = self.coset_enumeration(h, by_relators, &Options::default());
        Order::Int(Int::from(c.table.len() as i64))
    }

    /// `_to_perm_group()`.
    pub fn to_perm_group(&self) -> (Group, Hom) {
        if self.order().is_infinite() {
            not_implemented("Permutation presentation of infinite groups is not implemented");
        }
        let hom = |g: &Group, data: &Rc<HomData>| Hom {
            domain: Gp::Fp(self.clone()),
            codomain: Gp::Perm(g.clone()),
            data: data.clone(),
        };
        if let Some((g, data)) = &*self.perm.borrow() {
            let t = hom(g, data);
            return (t.image().perm(), t);
        }
        let c = self.coset_table(&[], true, &Options::default());
        let images: Vec<_> = (0..self.generators.len())
            .map(|k| {
                let a: Option<Vec<usize>> = c.iter().map(|row| row[2 * k]).collect();
                Rc::new(a.unwrap_or_else(|| not_ported("a table with gaps")))
            })
            .collect();
        let g = Group::new(images.clone());
        let images = images.into_iter().map(super::homs::El::P).collect();
        let gens = (self.generators.iter().cloned())
            .map(super::homs::El::W)
            .collect();
        let t = super::homs::homomorphism(
            &Gp::Fp(self.clone()),
            &Gp::Perm(g.clone()),
            gens,
            images,
            false,
        );
        *self.perm.borrow_mut() = Some((g.clone(), t.data.clone()));
        let t = hom(&g, &t.data);
        (g, t)
    }
}

/// `free.order()`.
pub fn free_order(free: &FreeGroup) -> Order {
    if free.rank() == 0 {
        Order::Integer(Int::ONE)
    } else {
        Order::Infinity
    }
}

/// The rank of a matrix of integers.
fn rank(rows: &[Vec<Int>]) -> usize {
    let mut m = rows.to_vec();
    let mut rank = 0;
    for col in 0..m.first().map_or(0, Vec::len) {
        let Some(k) = (rank..m.len()).find(|&i| !m[i][col].is_zero()) else {
            continue;
        };
        m.swap(rank, k);
        let pivot = m[rank].clone();
        for row in &mut m[rank + 1..] {
            let f = row[col].clone();
            if f.is_zero() {
                continue;
            }
            let mut g = Int::ZERO;
            for (x, p) in row.iter_mut().zip(&pivot) {
                *x = &(&*x * &pivot[col]) - &(p * &f);
                g = g.gcd(x);
            }
            if g > Int::ONE {
                for x in row.iter_mut() {
                    *x = x.floor_div(&g).expect("not zero");
                }
            }
        }
        rank += 1;
    }
    rank
}

// ---------------------------------------------------------------------------
// FpSubgroup

/// An item of `_min_words`: a word, or `(r, p)` for `r*p*r**-1`.
#[derive(Clone, PartialEq)]
pub enum MinWord {
    Word(W),
    Pair(W, W),
}

/// An `FpSubgroup`.
pub struct FpSubgroup {
    pub parent: Gp,
    pub generators: Vec<W>,
    pub normal: bool,
    pub c: RefCell<Option<CosetTable>>,
    pub min_words: RefCell<Option<Vec<MinWord>>>,
}

fn process(w: &W) -> Vec<MinWord> {
    let (p, r) = free::cyclic_reduction(w);
    if !r.is_identity() {
        return vec![MinWord::Pair(r, p)];
    }
    vec![MinWord::Word(w.clone()), MinWord::Word(free::inv(w))]
}

impl FpSubgroup {
    pub fn new(parent: &Gp, gens: &[W], normal: bool) -> FpSubgroup {
        FpSubgroup {
            parent: parent.clone(),
            generators: free::distinct(gens.iter().filter(|g| !g.is_identity()).cloned()),
            normal,
            c: RefCell::new(None),
            min_words: RefCell::new(None),
        }
    }

    fn find_min_words(&self) -> Vec<MinWord> {
        let mut gens = Vec::new();
        for w in &self.generators {
            let w = if self.normal {
                free::cyclic_reduction(w).0
            } else {
                w.clone()
            };
            gens.extend(process(&w));
        }
        // the ends of a word, its last letter by the length of the first
        let ends = |m: &MinWord, len: usize| match m {
            MinWord::Pair(r, _) => (r.item(0), free::inv(&r.item(0))),
            MinWord::Word(w) => (w.item(0), w.item(len as i64 - 1)),
        };
        let whole = |m: &MinWord| match m {
            MinWord::Pair(r, p) => free::product(&[r, p, &free::inv(r)]),
            MinWord::Word(w) => w.clone(),
        };
        let mut i = 0;
        while i < gens.len() {
            let w1 = gens[i].clone();
            i += 1;
            let mut j = 0;
            while j < gens.len() {
                if gens.len() > 20_000 {
                    not_ported("the words of this subgroup (SymPy does not end either)");
                }
                let w2 = gens[j].clone();
                j += 1;
                let len = match &w1 {
                    MinWord::Word(w) => w.len(),
                    MinWord::Pair(..) => 2,
                };
                let opposite = matches!((&w1, &w2), (MinWord::Word(a), MinWord::Word(b))
                    if free::inv(a) == *b);
                if w1 == w2 || opposite {
                    continue;
                }
                let (s1, s2) = ends(&w1, len);
                let (r1, r2) = ends(&w2, len);
                let (p1, p2) = (whole(&w1), whole(&w2));
                for (r, s, a, b) in [(&r1, &s2, &p1, &p2), (&r2, &s1, &p2, &p1)] {
                    if free::inv(r) == *s {
                        let w = free::mul(a, b);
                        if !w.is_identity() {
                            // (a list is never one of the words)
                            gens.extend(process(&w));
                        }
                    }
                }
            }
        }
        gens
    }

    /// `g in subgroup`.
    pub fn contains(&self, g: &W) -> bool {
        if !matches!(self.parent, Gp::Free(..)) {
            let c = self.table();
            let mut i = 0;
            for x in g.letters() {
                i = c.table[i][x].unwrap_or_else(|| {
                    raise(ErrorKind::TypeError, "list indices must be integers")
                });
            }
            return i == 0;
        }
        if self.min_words.borrow().is_none() {
            let words = self.find_min_words();
            *self.min_words.borrow_mut() = Some(words);
        }
        let words = self.min_words.borrow().clone().expect("found");
        let g = if self.normal {
            free::cyclic_reduction(g).0
        } else {
            g.clone()
        };
        let mut known = std::collections::HashMap::new();
        self.breaks(&g, &words, &mut known)
    }

    fn is_subword(&self, w: &W, words: &[MinWord]) -> bool {
        let (p, r) = free::cyclic_reduction(w);
        if r.is_identity() || self.normal {
            return words.contains(&MinWord::Word(p));
        }
        words
            .iter()
            .any(|m| matches!(m, MinWord::Pair(a, s) if *a == r && free::power_of(&p, s)))
    }

    fn breaks(
        &self,
        w: &W,
        words: &[MinWord],
        known: &mut std::collections::HashMap<W, bool>,
    ) -> bool {
        let n = w.len() as i64;
        if n == 0 {
            return true;
        }
        for i in 1..=n {
            if !self.is_subword(&w.subword(0, i, true), words) {
                continue;
            }
            let rest = w.subword(i, n, true);
            let ok = match known.get(&rest) {
                Some(ok) => *ok,
                None => {
                    let ok = self.breaks(&rest, words, known);
                    known.insert(rest, ok);
                    ok
                }
            };
            if ok {
                return true;
            }
        }
        false
    }

    /// `self.C`, made if it is not there.
    pub fn table(&self) -> CosetTable {
        let Gp::Fp(g) = &self.parent else {
            not_ported("cosets in this group");
        };
        let mut c = self.c.borrow_mut();
        c.get_or_insert_with(|| g.coset_enumeration(&self.generators, true, &Options::default()))
            .clone()
    }

    pub fn order(&self) -> Order {
        if self.generators.is_empty() {
            return Order::Integer(Int::ONE);
        }
        let Gp::Fp(g) = &self.parent else {
            return Order::Infinity;
        };
        let n = Int::from(self.table().table.len() as i64);
        match g.order() {
            Order::Int(o) => match (o.as_i64(), n.as_i64()) {
                (Some(a), Some(b)) if a.abs() < 1 << 53 => Order::Float(a as f64 / b as f64),
                _ => not_ported("a quotient of large ints as a float"),
            },
            Order::Integer(o) => {
                let d = o.gcd(&n);
                let div = |a: &Int| a.floor_div(&d).expect("not zero");
                match div(&n) {
                    one if one == 1 => Order::Integer(div(&o)),
                    den => Order::Rational(div(&o), den),
                }
            }
            Order::Float(x) => Order::Float(x / n.as_i64().expect("small") as f64),
            o => o,
        }
    }

    /// `to_FpGroup()` for a subgroup of a free group.
    pub fn free_names(&self) -> Free {
        let names: Vec<String> = (0..self.generators.len())
            .map(|i| format!("x_{i}"))
            .collect();
        FreeGroup::named(&names)
    }

    pub fn text(&self) -> String {
        let n = self.generators.len();
        if n > 30 {
            return format!("<fp subgroup with {n} generators>");
        }
        let free = self.parent.free();
        let v: Vec<String> = self
            .generators
            .iter()
            .map(|g| free::text(&free, g))
            .collect();
        format!("<fp subgroup on the generators [{}]>", v.join(", "))
    }
}

// ---------------------------------------------------------------------------
// presentations

/// Generators and relators, in a free group that may be a new one.
pub struct Presentation {
    pub free: Free,
    pub gens: Vec<W>,
    pub rels: Vec<W>,
    /// The elements that the generators stand for.
    pub elements: Vec<W>,
}

fn same_set(a: &[W], b: &[W]) -> bool {
    use std::collections::HashSet;
    a.iter().collect::<HashSet<_>>() == b.iter().collect::<HashSet<_>>()
}

/// `simplify_presentation(gens, rels, change_gens)`.
pub fn simplify_presentation(
    free: &Free,
    gens: &[W],
    rels: &[W],
    change_gens: bool,
) -> (Free, Vec<W>, Vec<W>) {
    let (mut gens, mut rels) = (gens.to_vec(), rels.to_vec());
    if gens.is_empty() {
        return (free.clone(), gens, rels);
    }
    let mut prev_gens: Vec<W> = vec![];
    let mut prev_rels: Vec<W> = vec![];
    while !same_set(&prev_rels, &rels) {
        prev_rels = rels.clone();
        while change_gens && !same_set(&prev_gens, &gens) {
            prev_gens = gens.clone();
            (gens, rels) = elimination_technique_1(&gens, &rels);
        }
        rels = simplify_relators(&rels);
    }
    if !change_gens {
        return (free.clone(), gens, rels);
    }
    let places: Vec<usize> = gens.iter().map(|g| g.0[0].0).collect();
    let symbols: Vec<Expr> = places.iter().map(|&k| free.symbols[k].clone()).collect();
    let new = Rc::new(FreeGroup { symbols });
    let gens = generators(&new);
    let rels = (rels.iter())
        .map(|r| {
            let mut w = free::identity();
            for &(g, e) in &r.0 {
                let Some(k) = places.iter().position(|&p| p == g) else {
                    raise(ErrorKind::KeyError, "a generator that is gone");
                };
                w = free::mul(&w, &free::pow(&gens[k], e));
            }
            w
        })
        .collect();
    (new, gens, rels)
}

fn sort(v: &mut [W]) {
    v.sort_by(free::cmp);
}

/// `_simplify_relators(rels)`.
pub fn simplify_relators(rels: &[W]) -> Vec<W> {
    let mut rels = rels.to_vec();
    if rels.is_empty() {
        return rels;
    }
    let mut exps: free::Dict<W, W> = free::Dict::default();
    for rel in &mut rels {
        if rel.0.len() != 1 {
            continue;
        }
        let mut g = rel.item(0);
        let mut e = Int::from(rel.0[0].1.abs());
        if rel.0[0].1 < 0 {
            *rel = free::inv(rel);
            g = free::inv(&g);
        }
        if let Some(w) = exps.get(&g) {
            e = e.gcd(&Int::from(w.0[0].1));
        }
        let e = e.as_i64().expect("small");
        exps.set(g.clone(), free::pow(&g, e));
    }
    let one: Vec<W> = exps.values().cloned().collect();
    let none: Vec<(W, W)> = one.iter().map(|w| (w.clone(), free::identity())).collect();
    for slot in &mut rels {
        if one.contains(slot) {
            continue;
        }
        let mut rel = free::eliminate_words(slot, &none, true, true);
        for g in rel.contains_generators() {
            if let Some(w) = exps.get(&g) {
                let e = w.0[0].1;
                let max = (e + 1).div_euclid(2);
                let p = |k: i64| free::pow(&g, k);
                rel = free::eliminate_word(&rel, &p(max), &p(max - e), true, true);
                rel = free::eliminate_word(&rel, &p(-max), &p(e - max), true, true);
            }
        }
        *slot = rel;
    }
    let mut rels: Vec<W> = rels.iter().map(free::identity_cyclic_reduction).collect();
    rels.extend(one);
    let mut rels = free::distinct(rels);
    sort(&mut rels);
    if let Some(k) = rels.iter().position(|r| r.is_identity()) {
        rels.remove(k);
    }
    rels
}

/// `elimination_technique_1(gens, rels, identity)`.
pub fn elimination_technique_1(gens: &[W], rels: &[W]) -> (Vec<W>, Vec<W>) {
    let mut rels = rels.to_vec();
    sort(&mut rels);
    let mut redundant: Vec<(W, W)> = vec![];
    let mut redundant_rels: Vec<W> = vec![];
    let mut used: Vec<W> = vec![];
    for rel in &rels {
        let mut contained = rel.contains_generators();
        if redundant.iter().any(|(g, _)| contained.contains(g)) {
            continue;
        }
        sort(&mut contained);
        contained.reverse();
        for g in contained {
            if rel.generator_count(&g) == 1 && !used.contains(&g) {
                let k = rel.exponent_sum(&g);
                let at = rel.index(&free::pow(&g, k)) as i64;
                let bk = rel.subword(at + 1, rel.len() as i64, true);
                let fw = rel.subword(0, at, true);
                let chi = free::mul(&bk, &fw);
                redundant.push((g, free::pow(&chi, -k)));
                used.extend(chi.contains_generators());
                redundant_rels.push(rel.clone());
                break;
            }
        }
    }
    let rels = rels
        .iter()
        .filter(|r| !redundant_rels.contains(r))
        .map(|r| {
            let r = free::eliminate_words(r, &redundant, true, true);
            free::identity_cyclic_reduction(&r)
        });
    let mut rels = free::distinct(rels);
    if let Some(k) = rels.iter().position(|r| r.is_identity()) {
        rels.remove(k);
    }
    let gens = (gens.iter())
        .filter(|g| redundant.iter().all(|p| p.0 != **g))
        .cloned()
        .collect();
    (gens, rels)
}

/// `reidemeister_presentation(fp_grp, H, C, homomorphism)`, for the table.
pub fn reidemeister_presentation(c: &mut CosetTable, homomorphism: bool) -> Presentation {
    c.compress();
    c.standardize();
    let s = define_schreier_generators(c, homomorphism);
    let (gens, rels) = reidemeister_relators(c, &s);
    let (free, gens, rels) = simplify_presentation(&s.free, &gens, &rels, true);
    let elements = if homomorphism {
        (gens.iter())
            .map(|g| {
                let sym = &free.symbols[g.0[0].0];
                let k = s.free.symbols.iter().position(|x| x == sym);
                s.elements[k.expect("a Schreier generator")].clone()
            })
            .collect()
    } else {
        vec![]
    };
    Presentation {
        free,
        gens,
        rels,
        elements,
    }
}

/// What `define_schreier_generators` writes to a table.
pub struct Schreier {
    pub free: Free,
    /// `C.P`: the generator of each entry of the table.
    pub p: Vec<Vec<Option<W>>>,
    /// The names of the generators, and what they stand for.
    pub names: Vec<String>,
    pub elements: Vec<W>,
}

/// `define_schreier_generators(C, homomorphism)`.
pub fn define_schreier_generators(c: &CosetTable, homomorphism: bool) -> Schreier {
    let (n, width) = (c.n(), c.width());
    let entry = |a: usize, x: usize| {
        c.table[a][x].unwrap_or_else(|| raise(ErrorKind::TypeError, "a coset is None"))
    };
    let mut gamma = 1;
    let mut p: Vec<Vec<Option<W>>> = vec![vec![None; width]; n];
    let mut names = Vec::new();
    let mut elements = Vec::new();
    let mut tau: Vec<Option<W>> = vec![None; n];
    tau[0] = Some(free::identity());
    let at = |tau: &[Option<W>], k: usize| -> W {
        match &tau[k] {
            Some(w) => w.clone(),
            None => raise(ErrorKind::KeyError, k.to_string()),
        }
    };
    for alpha in c.omega() {
        for x in 0..width {
            let beta = entry(alpha, x);
            if beta == gamma {
                p[alpha][x] = Some(free::identity());
                p[beta][x ^ 1] = Some(free::identity());
                gamma += 1;
                if homomorphism {
                    tau[beta] = Some(free::mul(&at(&tau, alpha), &free::letter(x)));
                }
            } else if x % 2 == 0 && p[alpha][x].is_none() {
                let r = free::letter(2 * names.len());
                names.push(format!("{}_{alpha}", c.free.symbols[x / 2]));
                p[alpha][x] = Some(r);
                if homomorphism {
                    let (a, b) = (at(&tau, alpha), at(&tau, beta));
                    elements.push(free::product(&[&a, &free::letter(x), &free::inv(&b)]));
                }
            }
        }
    }
    for i in 0..n {
        for x in (0..width).step_by(2) {
            if let Some(r) = p[i][x].clone()
                && !r.is_identity()
            {
                p[entry(i, x)][x + 1] = Some(free::inv(&r));
            }
        }
    }
    Schreier {
        free: FreeGroup::named(&names),
        p,
        names,
        elements,
    }
}

/// `rewrite(C, alpha, w)`.
pub fn rewrite(c: &CosetTable, p: &[Vec<Option<W>>], alpha: usize, w: &W) -> W {
    let (mut alpha, mut v) = (alpha, free::identity());
    for x in w.letters() {
        let Some(w) = &p[alpha][x] else {
            raise(
                ErrorKind::TypeError,
                "only FreeGroup elements of same FreeGroup can be multiplied",
            );
        };
        v = free::mul(&v, w);
        alpha = c.table[alpha][x].unwrap_or_else(|| {
            raise(
                ErrorKind::TypeError,
                "list indices must be integers or slices, not NoneType",
            )
        });
    }
    v
}

/// `elimination_technique_2(C)`, for the generators and relators in it.
pub fn elimination_technique_2(gens: &[W], rels: &[W]) -> (Vec<W>, Vec<W>) {
    let (mut gens, mut rels) = (gens.to_vec(), rels.to_vec());
    rels.sort_by(|a, b| free::cmp(b, a));
    for i in (0..gens.len()).rev() {
        let Some(rel) = rels.get(i).cloned() else {
            raise(ErrorKind::IndexError, "list index out of range");
        };
        for j in (0..gens.len()).rev() {
            let r#gen = gens[j].clone();
            if rel.generator_count(&r#gen) != 1 {
                continue;
            }
            let k = rel.exponent_sum(&r#gen);
            let at = rel.index(&free::pow(&r#gen, k)) as i64;
            let bk = rel.subword(at + 1, rel.len() as i64, true);
            let fw = rel.subword(0, at, true);
            let by = free::pow(&free::mul(&bk, &fw), -k);
            rels.remove(i);
            gens.remove(j);
            for r in &mut rels {
                *r = free::eliminate_word(r, &r#gen, &by, false, true);
            }
            break;
        }
    }
    (gens, rels)
}

/// `reidemeister_relators(C)`: the generators that are left, and the
/// relators.
pub fn reidemeister_relators(c: &CosetTable, s: &Schreier) -> (Vec<W>, Vec<W>) {
    let n = c.n();
    let mut rels: Vec<W> = Vec::new();
    for word in c.relators.iter() {
        for coset in 0..n {
            rels.push(rewrite(c, &s.p, coset, word));
        }
    }
    let one = free::distinct(rels.iter().filter(|r| r.len() == 1).cloned());
    let none: Vec<(W, W)> = one.iter().map(|w| (w.clone(), free::identity())).collect();
    let mut rels: Vec<W> = (rels.iter())
        .filter(|r| r.len() != 1)
        .map(|r| free::eliminate_words(r, &none, true, true))
        .collect();
    let gens = generators(&s.free)
        .into_iter()
        .filter(|g| !one.contains(g) && !one.contains(&free::inv(g)))
        .collect();
    let mut i = 0;
    while i < rels.len() {
        let w = rels[i].clone();
        let mut k = 0;
        rels.retain(|r| {
            k += 1;
            k <= i + 1 || !free::is_cyclic_conjugate(&s.free, &w, r)
        });
        i += 1;
    }
    (gens, rels)
}

/// `free_group(', '.join(['x_%d' % i for i in range(n)]))[0]`.
pub fn x_group(n: usize) -> Free {
    let symbols = (0..n).map(|i| symbol(&format!("x_{i}"))).collect();
    Rc::new(FreeGroup { symbols })
}
