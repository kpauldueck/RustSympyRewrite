//! `combinatorics.free_groups`: words in the generators of a free group.
//!
//! A [`Word`] is `FreeGroupElement.array_form` with the generators by their
//! place in the group. Words are shared (`W`) where Python hands on the same
//! object, for the recordings of SymPy's tests tell one object from another
//! that is equal to it.

use rsympy_num::HashMap;
use std::cmp::Ordering;
use std::rc::Rc;

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::symbol::symbol;

/// A `FreeGroup`: SymPy has one object for each tuple of symbols.
#[derive(Debug, PartialEq, Eq)]
pub struct FreeGroup {
    pub symbols: Vec<Expr>,
}

pub type Free = Rc<FreeGroup>;

/// Generators and their exponents. The operations keep it reduced, but
/// `Collector` makes ones that are not.
#[derive(Debug, PartialEq, Eq, Hash, Clone)]
pub struct Word(pub Vec<(usize, i64)>);

pub type W = Rc<Word>;

impl FreeGroup {
    /// The group on symbols with these names.
    pub fn named(names: &[String]) -> Free {
        let plain = |c: char| c.is_ascii_alphanumeric() || c == '_';
        if !names.iter().all(|n| !n.is_empty() && n.chars().all(plain)) {
            // (symbols() reads these its own way)
            not_ported("a free group on such names");
        }
        let symbols = names.iter().map(|n| symbol(n)).collect();
        Rc::new(FreeGroup { symbols })
    }

    pub fn rank(&self) -> usize {
        self.symbols.len()
    }
}

fn value_error(m: &str) -> ! {
    raise(ErrorKind::ValueError, m)
}

pub fn word(v: Vec<(usize, i64)>) -> W {
    Rc::new(Word(v))
}

/// `group.identity`, a new object each time.
pub fn identity() -> W {
    word(vec![])
}

/// The generator `k`, or its inverse for an odd `c = 2*k + 1`: column `c`
/// of a coset table.
pub fn letter(c: usize) -> W {
    word(vec![(c / 2, if c.is_multiple_of(2) { 1 } else { -1 })])
}

/// The column of a letter, as [`letter`] has it.
fn column(g: usize, e: i64) -> usize {
    2 * g + usize::from(e < 0)
}

/// `zero_mul_simp(l, index)`.
pub fn zero_mul_simp(l: &mut Vec<(usize, i64)>, index: i64) {
    let mut index = index;
    while index >= 0 && (index as usize) + 1 < l.len() && {
        let i = index as usize;
        l[i].0 == l[i + 1].0
    } {
        let i = index as usize;
        let Some(e) = l[i].1.checked_add(l[i + 1].1) else {
            not_ported("a word with such exponents");
        };
        l[i].1 = e;
        l.remove(i + 1);
        if e == 0 {
            l.remove(i);
            index -= 1;
        }
    }
}

/// `letter_form_to_array_form` for the columns of the letters.
fn from_letters(a: &[usize]) -> W {
    let mut out: Vec<(usize, i64)> = Vec::new();
    let mut last = None;
    for &c in a {
        let e = if c % 2 == 0 { 1 } else { -1 };
        match out.last_mut() {
            Some(l) if last == Some(c) => l.1 += e,
            _ => out.push((c / 2, e)),
        }
        last = Some(c);
    }
    word(out)
}

/// `a * b`.
pub fn mul(a: &W, b: &W) -> W {
    if a.is_identity() {
        return b.clone();
    }
    if b.is_identity() {
        return a.clone();
    }
    let mut r = a.0.clone();
    r.extend(&b.0);
    zero_mul_simp(&mut r, a.0.len() as i64 - 1);
    word(r)
}

/// The product of the words from the left.
pub fn product(v: &[&W]) -> W {
    let mut out = v[0].clone();
    for w in &v[1..] {
        out = mul(&out, w);
    }
    out
}

/// `a.inverse()`.
pub fn inverse(a: &W) -> W {
    word(a.0.iter().rev().map(|&(g, e)| (g, -e)).collect())
}

/// `a**n`.
pub fn pow(a: &W, n: i64) -> W {
    let mut result = identity();
    if n == 0 {
        return result;
    }
    let mut x = if n < 0 { inverse(a) } else { a.clone() };
    let mut n = n.unsigned_abs();
    loop {
        if !n.is_multiple_of(2) {
            result = mul(&result, &x);
        }
        n >>= 1;
        if n == 0 {
            break;
        }
        x = mul(&x, &x);
    }
    result
}

/// `a**-1`.
pub fn inv(a: &W) -> W {
    pow(a, -1)
}

/// `a < b`: by length, then letter by letter.
pub fn less(a: &W, b: &W) -> bool {
    cmp(a, b) == Ordering::Less
}

pub fn cmp(a: &W, b: &W) -> Ordering {
    let (x, y) = (a.letters(), b.letters());
    // (an inverse is before its generator)
    let key = |c: &usize| (*c / 2, c.is_multiple_of(2));
    (x.len().cmp(&y.len())).then_with(|| x.iter().map(key).cmp(y.iter().map(key)))
}

impl Word {
    pub fn is_identity(&self) -> bool {
        self.0.is_empty()
    }

    /// `len(word)`.
    pub fn len(&self) -> usize {
        self.0.iter().map(|s| s.1.unsigned_abs() as usize).sum()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// `letter_form`, as the columns of the letters.
    pub fn letters(&self) -> Vec<usize> {
        if self.len() > 50_000_000 {
            not_ported("the letters of a word of this length");
        }
        (self.0.iter())
            .flat_map(|&(g, e)| {
                rsympy_num::limit::repeated(column(g, e), e.unsigned_abs() as usize)
            })
            .collect()
    }

    /// `word[i]`.
    pub fn item(&self, i: i64) -> W {
        let l = self.letters();
        let k = if i < 0 { i + l.len() as i64 } else { i };
        match usize::try_from(k).ok().and_then(|k| l.get(k)) {
            Some(&c) => letter(c),
            None => raise(ErrorKind::IndexError, "tuple index out of range"),
        }
    }

    /// The column of a word that is one letter.
    pub fn as_letter(&self) -> Option<usize> {
        match self.0[..] {
            [(g, e @ (1 | -1))] => Some(column(g, e)),
            _ => None,
        }
    }

    /// `index(gen)`.
    pub fn index(&self, generator: &Word) -> usize {
        if generator.len() != 1 {
            value_error("");
        }
        let c = generator.letters()[0];
        (self.letters().iter().position(|&x| x == c))
            .unwrap_or_else(|| value_error("tuple.index(x): x not in tuple"))
    }

    /// `subword(from_i, to_j, strict)`.
    pub fn subword(&self, from: i64, to: i64, strict: bool) -> W {
        let n = self.len() as i64;
        let (from, to) = if strict {
            (from, to)
        } else {
            (from.max(0), to.min(n))
        };
        if from < 0 || to > n {
            value_error(
                "`from_i`, `to_j` must be positive and no greater than the length of associative word",
            );
        }
        if to <= from {
            return identity();
        }
        from_letters(&self.letters()[from as usize..to as usize])
    }

    /// `subword_index(word, start)`; `None` for the ValueError.
    pub fn find(&self, w: &Word, start: usize) -> Option<usize> {
        let (a, b) = (self.letters(), w.letters());
        let last = a.len() as i64 - b.len() as i64;
        (start as i64..=last)
            .map(|i| i as usize)
            .find(|&i| a[i..i + b.len()] == b[..])
    }

    /// `exponent_sum(gen)`.
    pub fn exponent_sum(&self, generator: &Word) -> i64 {
        if generator.len() != 1 {
            value_error("gen must be a generator or inverse of a generator");
        }
        let (g, e) = generator.0[0];
        e * (self.0.iter().filter(|s| s.0 == g).map(|s| s.1)).sum::<i64>()
    }

    /// `generator_count(gen)`.
    pub fn generator_count(&self, generator: &Word) -> i64 {
        if generator.len() != 1 || generator.0[0].1 < 0 {
            value_error("gen must be a generator");
        }
        let (g, e) = generator.0[0];
        e * (self.0.iter().filter(|s| s.0 == g).map(|s| s.1.abs())).sum::<i64>()
    }

    /// `contains_generators()`.
    pub fn contains_generators(&self) -> Vec<W> {
        distinct(self.0.iter().map(|s| letter(2 * s.0)))
    }

    /// `cyclic_subword(from_i, to_j)`.
    pub fn cyclic_subword(&self, from: i64, to: i64) -> W {
        let l = self.len() as i64;
        let all = self.letters();
        if l == 0 {
            raise(ErrorKind::ZeroDivisionError, "division by zero");
        }
        // letter_form[a:b], as Python slices it
        let slice = |a: i64, b: i64| -> &[usize] {
            let at = |i: i64| (if i < 0 { i + l } else { i }).clamp(0, l) as usize;
            let (a, b) = (at(a), at(b));
            if a < b { &all[a..b] } else { &[] }
        };
        // (int() of a quotient: toward zero)
        let period = from / l;
        let (mut from, mut to) = (from, to);
        if from >= l {
            from -= l * period;
            to -= l * period;
        }
        let diff = to - from;
        let mut out = slice(from, to).to_vec();
        let period = to / l - 1;
        for _ in 0..period {
            out.extend(&all);
        }
        out.extend(slice(0, diff - l + from - l * period));
        if out.is_empty() {
            raise(ErrorKind::TypeError, "'NoneType' object is not iterable");
        }
        from_letters(&out)
    }

    /// `cyclic_conjugates()`.
    pub fn cyclic_conjugates(&self) -> Vec<W> {
        let n = self.len() as i64;
        distinct((0..n).map(|i| self.cyclic_subword(i, i + n)))
    }

    /// `is_cyclically_reduced()`.
    pub fn is_cyclically_reduced(&self) -> bool {
        let l = self.letters();
        match (l.first(), l.last()) {
            (Some(a), Some(b)) => *a != b ^ 1,
            _ => true,
        }
    }
}

/// The items of a set, in the order they came. (Python's depends on the
/// hash seed.)
pub fn distinct(v: impl IntoIterator<Item = W>) -> Vec<W> {
    let mut seen = rsympy_num::HashSet::default();
    v.into_iter().filter(|w| seen.insert(w.clone())).collect()
}

/// `w.identity_cyclic_reduction()`.
pub fn identity_cyclic_reduction(w: &W) -> W {
    let mut word = Rc::new(Word::clone(w));
    while !word.is_cyclically_reduced() {
        let a = &word.0;
        let n = a.len();
        let r = a[0].1 + a[n - 1].1;
        let mut out = Vec::new();
        if r != 0 {
            out.push((a[0].0, r));
        }
        if n > 1 {
            out.extend(&a[1..n - 1]);
        }
        word = self::word(out);
    }
    word
}

/// `w.cyclic_reduction(removed=True)`.
pub fn cyclic_reduction(w: &W) -> (W, W) {
    let mut word = Rc::new(Word::clone(w));
    let mut g = identity();
    while !word.is_cyclically_reduced() {
        let a = &word.0;
        let e = a[0].1.abs().min(a[a.len() - 1].1.abs());
        let start = pow(&word.item(0), e);
        let end = pow(&word.item(-1), e);
        word = product(&[&inv(&start), &word, &inv(&end)]);
        g = mul(&g, &start);
    }
    (word, g)
}

/// `w.is_dependent(other)`.
pub fn is_dependent(w: &W, other: &W) -> bool {
    w.find(other, 0).is_some() || w.find(&inv(other), 0).is_some()
}

/// `w.eliminate_word(gen, by, _all, inverse)`.
pub fn eliminate_word(w: &W, generator: &W, by: &W, all: bool, inverse: bool) -> W {
    let mut all = all;
    let mut w = w.clone();
    let mut rounds = 0;
    loop {
        rounds += 1;
        if rounds > 100_000 || w.len() > 1_000_000 {
            raise(
                ErrorKind::RecursionError,
                "maximum recursion depth exceeded",
            );
        }
        if !is_dependent(&w, generator) || generator == by {
            return w;
        }
        if *generator == w {
            return by.clone();
        }
        if inv(generator) == *by {
            all = false;
        }
        let next = eliminate_once(&w, generator, by, inverse);
        let Some(next) = next else {
            return w;
        };
        if !all {
            return next;
        }
        w = next;
    }
}

/// One pass over the word, from the left; `None` if there is nothing to
/// replace.
fn eliminate_once(w: &W, generator: &W, by: &W, inverse: bool) -> Option<W> {
    let l = generator.len();
    if l == 0 {
        raise(
            ErrorKind::RecursionError,
            "maximum recursion depth exceeded",
        );
    }
    // what is left of the word, after the pieces that are done
    let mut done: Vec<W> = Vec::new();
    let mut rest = w.clone();
    let mut inverse = inverse;
    let back = inv(generator);
    let tail = loop {
        // (the checks at the start of a call for the rest)
        if !done.is_empty() {
            if !is_dependent(&rest, generator) {
                break rest;
            }
            if *generator == rest {
                break by.clone();
            }
        }
        let (i, k) = match rest.find(generator, 0) {
            Some(i) => (i, 1),
            None if !inverse => {
                if done.is_empty() {
                    return None;
                }
                break rest;
            }
            None => match rest.find(&back, 0) {
                Some(i) => (i, -1),
                None => {
                    if done.is_empty() {
                        return None;
                    }
                    break rest;
                }
            },
        };
        done.push(mul(&rest.subword(0, i as i64, true), &pow(by, k)));
        rest = rest.subword((i + l) as i64, rest.len() as i64, true);
        // the call for the rest has the default inverse=True
        inverse = true;
    };
    // word * (piece * (piece * ...))
    let mut out = tail;
    for piece in done.iter().rev() {
        out = mul(piece, &out);
    }
    Some(out)
}

/// `w.eliminate_words(words, _all, inverse)` for a dict, or for a list with
/// the identity in place of each word.
pub fn eliminate_words(w: &W, words: &[(W, W)], all: bool, inverse: bool) -> W {
    let mut new = w.clone();
    loop {
        let mut again = false;
        for (sub, by) in words {
            let prev = new.clone();
            new = eliminate_word(&new, sub, by, all, inverse);
            again |= new != prev;
        }
        if !again {
            return new;
        }
    }
}

/// `w.substituted_word(from_i, to_j, by)`.
pub fn substituted_word(w: &W, from: i64, to: i64, by: &W) -> W {
    let n = w.len() as i64;
    if from >= to || from > n || to > n {
        value_error("values should be within bounds");
    }
    match (from == 0, to == n) {
        (true, true) => by.clone(),
        (true, false) => mul(by, &w.subword(to, n, true)),
        (false, true) => mul(&w.subword(0, from, true), by),
        _ => product(&[&w.subword(0, from, true), by, &w.subword(to, n, true)]),
    }
}

/// `w.is_cyclic_conjugate(other)`.
pub fn is_cyclic_conjugate(group: &FreeGroup, w: &W, other: &W) -> bool {
    if w.len() != other.len() {
        return false;
    }
    let text = |w: &W| {
        let letters: Vec<String> = (identity_cyclic_reduction(w).letters().iter())
            .map(|c| {
                let sign = if c % 2 == 0 { "" } else { "-" };
                format!("{sign}{}", group.symbols[c / 2])
            })
            .collect();
        letters.join(" ")
    };
    let (a, b) = (text(w), text(other));
    // (the lengths of the texts, not of the words)
    a.chars().count() == b.chars().count() && format!("{b} {b}").contains(&a)
}

/// `w.power_of(other)`.
pub fn power_of(w: &W, other: &W) -> bool {
    let (mut w, mut other) = (w.clone(), other.clone());
    loop {
        if w.is_identity() {
            return true;
        }
        let l = other.len();
        if l == 1 {
            let gens = w.contains_generators();
            return gens.len() == 1 && (gens.contains(&other) || gens.contains(&inv(&other)));
        }
        let (reduced, r1) = cyclic_reduction(&w);
        if !r1.is_identity() {
            let (o, r2) = cyclic_reduction(&other);
            if r1 != r2 {
                return false;
            }
            (w, other) = (reduced, o);
            continue;
        }
        if l == 0 {
            raise(ErrorKind::ZeroDivisionError, "integer modulo by zero");
        }
        let n = w.len();
        if n < l || n % l != 0 {
            return false;
        }
        let prefix = w.subword(0, l as i64, true);
        if prefix != other && inv(&prefix) != other {
            return false;
        }
        w = w.subword(l as i64, n as i64, true);
    }
}

/// `str(word)`.
pub fn text(group: &FreeGroup, w: &Word) -> String {
    if w.is_identity() {
        return "<identity>".to_string();
    }
    let parts: Vec<String> = (w.0.iter())
        .map(|&(g, e)| match e {
            1 => group.symbols[g].to_string(),
            e => format!("{}**{e}", group.symbols[g]),
        })
        .collect();
    parts.join("*")
}

/// The words of a Python tuple or list as it prints.
pub fn tuple_text(group: &FreeGroup, v: &[W]) -> String {
    let v: Vec<String> = v.iter().map(|w| text(group, w)).collect();
    match &v[..] {
        [one] => format!("({one},)"),
        v => format!("({})", v.join(", ")),
    }
}

/// A Python dict whose keys are words, or other things with a hash.
#[derive(Clone)]
pub struct Dict<K, V> {
    items: Vec<Option<(K, V)>>,
    place: HashMap<K, usize>,
}

impl<K: std::hash::Hash + Eq + Clone, V> Default for Dict<K, V> {
    fn default() -> Self {
        Dict {
            items: vec![],
            place: HashMap::default(),
        }
    }
}

impl<K: std::hash::Hash + Eq + Clone, V> FromIterator<(K, V)> for Dict<K, V> {
    fn from_iter<I: IntoIterator<Item = (K, V)>>(items: I) -> Self {
        let mut d = Dict::default();
        for (k, v) in items {
            d.set(k, v);
        }
        d
    }
}

impl<K: std::hash::Hash + Eq + Clone, V> Dict<K, V> {
    pub fn get(&self, k: &K) -> Option<&V> {
        let i = *self.place.get(k)?;
        self.items[i].as_ref().map(|p| &p.1)
    }

    pub fn get_mut(&mut self, k: &K) -> Option<&mut V> {
        let i = *self.place.get(k)?;
        self.items[i].as_mut().map(|p| &mut p.1)
    }

    pub fn has(&self, k: &K) -> bool {
        self.place.contains_key(k)
    }

    pub fn len(&self) -> usize {
        self.place.len()
    }

    pub fn is_empty(&self) -> bool {
        self.place.is_empty()
    }

    /// `d[k] = v`: a key that is there stays the object it is.
    pub fn set(&mut self, k: K, v: V) {
        if let Some(&i) = self.place.get(&k)
            && let Some(p) = &mut self.items[i]
        {
            p.1 = v;
            return;
        }
        self.place.insert(k.clone(), self.items.len());
        self.items.push(Some((k, v)));
    }

    pub fn remove(&mut self, k: &K) -> Option<(K, V)> {
        let i = self.place.remove(k)?;
        self.items[i].take()
    }

    pub fn iter(&self) -> impl Iterator<Item = &(K, V)> {
        self.items.iter().flatten()
    }

    pub fn keys(&self) -> impl Iterator<Item = &K> {
        self.iter().map(|p| &p.0)
    }

    pub fn values(&self) -> impl Iterator<Item = &V> {
        self.iter().map(|p| &p.1)
    }
}
