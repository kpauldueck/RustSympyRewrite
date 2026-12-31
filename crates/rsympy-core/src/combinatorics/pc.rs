//! `combinatorics.pc_groups`: polycyclic groups and their collectors.

use std::rc::Rc;

use rsympy_num::Int;

use crate::error::{ErrorKind, not_ported, raise};
use crate::symbol::symbol;

use super::free::{self, Dict, Free, FreeGroup, W};
use super::group::{self as gr, Group, P};
use super::perm as pm;

/// A `Collector`.
#[derive(Clone)]
pub struct Collector {
    pub pcgs: Vec<P>,
    pub series: Vec<Group>,
    pub relative_order: Vec<i64>,
    pub free: Free,
    /// `free_group.generators`.
    pub gens: Vec<W>,
    /// `None` for the `()` that stands for the identity.
    pub presentation: Dict<W, Option<W>>,
}

/// `polycyclic_group()`: the sequence, the series and the relative orders.
pub fn polycyclic(g: &Group) -> (Vec<P>, Vec<Group>, Vec<i64>) {
    if !g.is_solvable() {
        raise(ErrorKind::ValueError, "The group must be solvable");
    }
    let mut der = g.derived_series();
    let mut series = vec![der.last().expect("the group").clone()];
    let mut sequence: Vec<P> = Vec::new();
    let mut relative: Vec<i64> = Vec::new();
    der.reverse();
    for w in der.windows(2) {
        let mut h = w[0].clone();
        for g in &w[1].gens {
            if !h.contains(g, true) {
                let mut gens = vec![g.clone()];
                gens.extend(h.gens.iter().cloned());
                h = Group::new(gens);
                series.insert(0, h.clone());
                sequence.insert(0, g.clone());
                let q = (series[0].order().floor_div(&series[1].order())).expect("an order");
                relative.insert(
                    0,
                    q.as_i64()
                        .unwrap_or_else(|| not_ported("so large an order")),
                );
            }
        }
    }
    (sequence, series, relative)
}

fn key_error() -> ! {
    raise(ErrorKind::KeyError, "an element without a word")
}

fn exponent(i: i64) -> Int {
    Int::from(i)
}

impl Collector {
    /// `Collector(pcgs, pc_series, relative_order, free_group_)`.
    pub fn new(
        pcgs: &[P],
        series: &[Group],
        relative: &[i64],
        free: Option<(Free, Vec<W>)>,
    ) -> Collector {
        let (free, gens) = free.unwrap_or_else(|| {
            let symbols = (0..pcgs.len()).map(|i| symbol(&format!("x{i}"))).collect();
            let free = Free::new(FreeGroup { symbols });
            let gens = super::fp::generators(&free);
            (free, gens)
        });
        let mut c = Collector {
            pcgs: pcgs.to_vec(),
            series: series.to_vec(),
            relative_order: relative.to_vec(),
            free,
            gens,
            presentation: Dict::default(),
        };
        c.find_relators();
        c
    }

    fn words(&self) -> Dict<P, W> {
        let mut d = Dict::default();
        for (g, s) in self.pcgs.iter().zip(&self.gens) {
            d.set(gr::inv(g), free::inv(s));
            d.set(g.clone(), s.clone());
        }
        d
    }

    /// `minimal_uncollected_subword(word)`.
    pub fn uncollected(&self, w: &W) -> Option<Vec<(usize, i64)>> {
        if w.is_empty() {
            return None;
        }
        for &(s, e) in &w.0 {
            let re = self.relative_order[s];
            if re != 0 && (e < 0 || e > re - 1) {
                return Some(vec![(s, e)]);
            }
        }
        (w.0.windows(2))
            .find(|p| p[0].0 > p[1].0)
            .map(|p| vec![p[0], (p[1].0, if p[1].1 > 0 { 1 } else { -1 })])
    }

    /// `subword_index(word, w)`.
    pub fn subword_index(&self, word: &W, w: &W) -> Option<(usize, usize)> {
        let n = w.len();
        (0..(word.len() + 1).saturating_sub(n))
            .find(|&i| word.subword(i as i64, (i + n) as i64, true) == *w)
            .map(|i| (i, i + n))
    }

    /// `map_relation(w)`.
    pub fn map_relation(&self, w: &W) -> Option<W> {
        let [(s1, _), (s2, _), ..] = w.0[..] else {
            raise(ErrorKind::IndexError, "tuple index out of range");
        };
        let key = free::word(vec![(s2, -1), (s1, 1), (s2, 1)]);
        (self.presentation.get(&key).unwrap_or_else(|| key_error())).clone()
    }

    pub fn collected_word(&self, w: &W) -> W {
        let mut word = w.clone();
        while let Some(u) = self.uncollected(&word) {
            let sub = free::word(u.clone());
            let Some((low, high)) = self.subword_index(&word, &sub) else {
                not_ported("a word that SymPy collects for ever");
            };
            let (s1, e1) = u[0];
            if let [_, (s2, e2)] = u[..] {
                let Some(r) = self.map_relation(&sub) else {
                    raise(
                        ErrorKind::TypeError,
                        "unsupported operand type(s) for **: 'tuple' and 'int'",
                    );
                };
                let end = free::letter(2 * s2 + usize::from(e2 < 0));
                let by = free::mul(&end, &free::pow(&r, e1));
                word = free::substituted_word(&word, low as i64, high as i64, &by);
                continue;
            }
            let re = self.relative_order[s1];
            let (q, r) = (exponent(e1).div_mod(&exponent(re))).expect("not zero");
            let (q, r) = (q.as_i64().expect("small"), r.as_i64().expect("small"));
            let key = free::word(vec![(s1, re)]);
            let by = match self.presentation.get(&key) {
                None => key_error(),
                Some(Some(p)) => {
                    let (s, e) = p.0[0];
                    free::word(vec![(s1, r), (s, q * e)])
                }
                Some(None) if r != 0 => free::word(vec![(s1, r)]),
                Some(None) => free::identity(),
            };
            word = free::eliminate_word(&word, &sub, &by, false, true);
        }
        word
    }

    /// The word of `x`, a product of the generators of `g`, collected.
    fn word_of(&self, g: &Group, x: &P, words: &Dict<P, W>) -> W {
        let mut w = free::identity();
        for g in g.generator_product(x, true).iter().rev() {
            w = free::mul(&w, words.get(g).unwrap_or_else(|| key_error()));
        }
        self.collected_word(&w)
    }

    /// `pc_relators()`.
    pub fn find_relators(&mut self) {
        let words = self.words();
        self.presentation = Dict::default();
        let gens: Vec<P> = self.pcgs.iter().rev().cloned().collect();
        let series: Vec<Group> = self.series.iter().rev().cloned().collect();
        let orders: Vec<i64> = self.relative_order.iter().rev().copied().collect();
        let word = |g: &P| words.get(g).cloned().unwrap_or_else(|| key_error());
        let some = |w: W| (!w.is_empty()).then_some(w);
        for (i, x) in gens.iter().enumerate() {
            let (Some(&re), Some(g)) = (orders.get(i), series.get(i)) else {
                raise(ErrorKind::IndexError, "list index out of range");
            };
            let relation = free::pow(&word(x), re);
            let w = self.word_of(g, &gr::power(x, &exponent(re)), &words);
            self.presentation.set(relation, some(w));
            for y in &gens[..i] {
                let c = word(x);
                let relation = free::product(&[&free::inv(&c), &word(y), &c]);
                let xi = gr::inv(x);
                let w = self.word_of(g, &gr::mul(&gr::mul(&xi, y), x), &words);
                self.presentation.set(relation, some(w));
            }
        }
    }

    pub fn exponent_vector(&self, x: &P) -> Vec<i64> {
        let mut gens = vec![Rc::new(pm::identity(0))];
        for g in &self.pcgs {
            gens.insert(0, g.clone());
            gens = Group::new(gens).gens.clone();
        }
        let w = self.word_of(&Group::new(gens), x, &self.words());
        let mut out = vec![0; self.free.rank()];
        for &(s, e) in &w.0 {
            out[s] = e;
        }
        out
    }

    pub fn depth(&self, x: &P) -> usize {
        let v = self.exponent_vector(x);
        (v.iter().position(|&e| e != 0)).unwrap_or(self.pcgs.len()) + 1
    }

    pub fn leading_exponent(&self, x: &P) -> Option<i64> {
        self.exponent_vector(x).into_iter().find(|&e| e != 0)
    }

    fn leading(&self, x: &P) -> i64 {
        self.leading_exponent(x).unwrap_or_else(|| {
            raise(
                ErrorKind::TypeError,
                "unsupported operand type(s) for *: 'NoneType'",
            )
        })
    }

    /// `_sift(z, g)`; `None` for the 1 of a place without generator.
    pub fn sift(&self, z: &[Option<P>], g: &P) -> P {
        let mut h = g.clone();
        let mut d = self.depth(&h);
        while d < self.pcgs.len()
            && let Some(k) = &z[d - 1]
        {
            // e = a * b**-1 is a float there, and an exponent is cut off
            let e = self.leading(&h) as f64 * (1.0 / self.leading(k) as f64);
            let n = self.relative_order[d - 1] as f64;
            let e = e.rem_euclid(n);
            h = gr::mul(&gr::power(k, &exponent(-e as i64)), &h);
            d = self.depth(&h);
        }
        h
    }

    pub fn induced_pcgs(&self, gens: &[P]) -> Vec<P> {
        let mut z: Vec<Option<P>> = vec![None; self.pcgs.len()];
        let mut todo: std::collections::VecDeque<P> = gens.iter().cloned().collect();
        while let Some(g) = todo.pop_front() {
            let h = self.sift(&z, &g);
            let d = self.depth(&h);
            if d < self.pcgs.len() {
                for x in z.iter().flatten() {
                    let v = gr::mul(&gr::mul(&gr::inv(&h), &gr::inv(x)), &h);
                    todo.push_back(gr::mul(&v, x));
                }
                z[d - 1] = Some(h);
            }
        }
        z.into_iter().flatten().collect()
    }

    /// `constructive_membership_test(ipcgs, g)`: SymPy compares a
    /// `Permutation` with 1, so that the answer is always `False`.
    pub fn membership(&self, ipcgs: &[P], g: &P) {
        let mut h = g.clone();
        let mut d = self.depth(&h);
        for x in ipcgs {
            let mut rounds = 0;
            while self.depth(x) == d {
                let f = self.leading(&h) * self.leading(x);
                let n = *(self.relative_order.get(d - 1))
                    .unwrap_or_else(|| raise(ErrorKind::IndexError, "list index out of range"));
                h = gr::mul(&gr::power(x, &exponent(-f.rem_euclid(n))), &h);
                d = self.depth(&h);
                rounds += 1;
                if rounds > 10_000 {
                    not_ported("a membership test that does not end");
                }
            }
        }
    }
}
