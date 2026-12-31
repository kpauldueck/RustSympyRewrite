//! Products and exact quotients of polynomials in dozens of variables.
//!
//! Nested lists hold a polynomial of few terms in many variables badly: a
//! term costs one list per variable, and SymPy's recursive steps make all
//! of them anew. Here a monomial is an array of words in which each
//! exponent has a field of its own, with one bit to spare that shows a
//! borrow. Monomials are compared, multiplied and divided as numbers.

use std::collections::{BTreeMap, HashMap};
use std::hash::{BuildHasherDefault, Hasher};

use rsympy_num::{Int, Rational};

use crate::densebasic::dmp_zero;
use crate::domain::Dom;
use crate::el::{Dmp, El};
use crate::kernels::{Coeffs, Field, extent};

type Key<const W: usize> = [u64; W];

/// Where the exponent of each variable is.
struct Layout {
    /// The word, the lowest bit and the mask of the exponent.
    fields: Vec<(usize, u32, u64)>,
    words: usize,
}

impl Layout {
    /// For exponents below `len`.
    fn new(len: &[usize]) -> Layout {
        let (mut word, mut free) = (0, u64::BITS);
        let fields = len
            .iter()
            .map(|&n| {
                let bits = usize::BITS - n.saturating_sub(1).leading_zeros();
                if bits == 0 {
                    return (0, 0, 0);
                }
                // (a length fits 63 bits)
                if bits + 1 > free {
                    (word, free) = (word + 1, u64::BITS);
                }
                free -= bits + 1;
                (word, free, (1 << bits) - 1)
            })
            .collect();
        Layout {
            fields,
            words: word + 1,
        }
    }

    fn exponent<const W: usize>(&self, key: &Key<W>, x: usize) -> usize {
        let (word, shift, mask) = self.fields[x];
        (key[word] >> shift & mask) as usize
    }

    /// The spare bit of each field.
    fn spare<const W: usize>(&self) -> Key<W> {
        let mut out = [0; W];
        for &(word, shift, mask) in self.fields.iter().filter(|f| f.2 != 0) {
            out[word] |= (mask + 1) << shift;
        }
        out
    }

    /// The terms from the leading one down.
    fn terms<'a, const W: usize>(&self, f: &'a [El], u: usize) -> Vec<(Key<W>, &'a El)> {
        fn walk<'a, const W: usize>(
            f: &'a [El],
            fields: &[(usize, u32, u64)],
            key: Key<W>,
            out: &mut Vec<(Key<W>, &'a El)>,
        ) {
            let (word, shift, _) = fields[0];
            for (i, c) in f.iter().enumerate() {
                let mut key = key;
                key[word] |= ((f.len() - 1 - i) as u64) << shift;
                if fields.len() > 1 {
                    walk(c.list(), &fields[1..], key, out);
                } else if c.truthy() {
                    out.push((key, c));
                }
            }
        }
        debug_assert_eq!(self.fields.len(), u + 1);
        let mut out = vec![];
        walk(f, &self.fields, [0; W], &mut out);
        out
    }

    /// The nested lists of terms from the leading one down.
    fn lists<const W: usize>(&self, f: &mut [(Key<W>, El)], x: usize, zero: &El) -> Dmp {
        let Some(top) = f.first().map(|t| self.exponent(&t.0, x)) else {
            return dmp_zero(self.fields.len() - 1 - x);
        };
        let mut out = Vec::with_capacity(top + 1);
        let last = x + 1 == self.fields.len();
        let mut rest = f;
        for e in (0..=top).rev() {
            let n = rest.partition_point(|t| self.exponent(&t.0, x) >= e);
            let (now, later) = rest.split_at_mut(n);
            rest = later;
            out.push(match now {
                [] if last => zero.clone(),
                [t, ..] if last => std::mem::replace(&mut t.1, zero.clone()),
                now => El::List(self.lists(now, x + 1, zero)),
            });
        }
        out
    }
}

/// Mixes the words of a key.
#[derive(Default)]
struct Mix(u64);

impl Hasher for Mix {
    fn finish(&self) -> u64 {
        self.0 ^ self.0 >> 32
    }
    fn write(&mut self, bytes: &[u8]) {
        for b in bytes.chunks(8) {
            let mut word = [0; 8];
            word[..b.len()].copy_from_slice(b);
            self.write_u64(u64::from_le_bytes(word));
        }
    }
    fn write_u64(&mut self, n: u64) {
        self.0 = (self.0.rotate_left(23) ^ n).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    }
    fn write_usize(&mut self, n: usize) {
        self.write_u64(n as u64);
    }
}

type Sums<const W: usize, C> = HashMap<Key<W>, C, BuildHasherDefault<Mix>>;

fn plus<const W: usize>(a: &Key<W>, b: &Key<W>) -> Key<W> {
    std::array::from_fn(|i| a[i] + b[i])
}

/// `a - b`, if no exponent is negative.
fn minus<const W: usize>(a: &Key<W>, b: &Key<W>, spare: &Key<W>) -> Option<Key<W>> {
    let mut out = [0; W];
    for i in 0..W {
        let d = (a[i] | spare[i]).wrapping_sub(b[i]);
        if d & spare[i] != spare[i] {
            return None;
        }
        out[i] = d ^ spare[i];
    }
    Some(out)
}

/// Runs `$f` with the number of words that a key needs.
macro_rules! by_words {
    ($layout:expr, $f:ident($($arg:expr),*)) => {
        match $layout.words {
            1 => $f::<1>($($arg),*),
            2 => $f::<2>($($arg),*),
            3 | 4 => $f::<4>($($arg),*),
            5..=8 => $f::<8>($($arg),*),
            9..=16 => $f::<16>($($arg),*),
            _ => None,
        }
    };
}

fn element(n: Int, den: &Int, field: &Field) -> El {
    match field {
        Field::QQ if den.is_one() => El::Rat(Rational::from_int(n)),
        Field::QQ => El::Rat(Rational::new(n, den.clone()).expect("not 0")),
        _ => El::Int(n),
    }
}

/// From this level on the recursion costs more than the keys.
pub(crate) const MANY: usize = 3;

/// The product of polynomials over ZZ or QQ that are not 0.
pub(crate) fn mul(f: &[El], g: &[El], u: usize, k: &Dom) -> Option<Dmp> {
    let field = Field::of(k).filter(|f| !matches!(f, Field::FF(_)))?;
    let (mut a, mut b) = (vec![0; u + 1], vec![0; u + 1]);
    extent(f, u, &mut a);
    extent(g, u, &mut b);
    let len: Vec<usize> = a.iter().zip(&b).map(|(a, b)| a + b - 1).collect();
    let layout = Layout::new(&len);
    by_words!(layout, product(&layout, f, g, u, k, &field))
}

fn product<const W: usize>(
    layout: &Layout,
    f: &[El],
    g: &[El],
    u: usize,
    k: &Dom,
    field: &Field,
) -> Option<Dmp> {
    let (f, g) = (layout.terms::<W>(f, u), layout.terms::<W>(g, u));
    let a = Coeffs::new(f.iter().map(|t| t.1))?;
    let b = Coeffs::new(g.iter().map(|t| t.1))?;
    let terms = f.len().min(g.len());
    let bits = a.bits + b.bits + u64::from(usize::BITS - terms.leading_zeros());
    let den = &a.den * &b.den;
    let mut out: Vec<(Key<W>, El)> = if a.is_small() && b.is_small() && bits < 128 {
        let mut sums: Sums<W, i128> = Sums::default();
        for ((m, _), &c) in f.iter().zip(&a.small) {
            rsympy_num::limit::tick();
            for ((n, _), &d) in g.iter().zip(&b.small) {
                *sums.entry(plus(m, n)).or_default() += i128::from(c) * i128::from(d);
            }
        }
        let sums = sums.into_iter().filter(|(_, c)| *c != 0);
        sums.map(|(m, c)| (m, element(Int::from(c), &den, field)))
            .collect()
    } else {
        let mut sums: Sums<W, Int> = Sums::default();
        let (a, b) = (a.ints(), b.ints());
        for ((m, _), c) in f.iter().zip(&a) {
            rsympy_num::limit::tick();
            for ((n, _), d) in g.iter().zip(&b) {
                let sum = sums.entry(plus(m, n)).or_insert(Int::ZERO);
                sum.add_in_place(&(c * d));
            }
        }
        let sums = sums.into_iter().filter(|(_, c)| !c.is_zero());
        sums.map(|(m, c)| (m, element(c, &den, field))).collect()
    };
    out.sort_unstable_by_key(|t| std::cmp::Reverse(t.0));
    Some(layout.lists(&mut out, 0, &k.zero()))
}

/// `f / g` over ZZ or QQ, both not 0: `None` within the option if `g` does
/// not divide `f`, and no option if this file cannot tell.
pub(crate) fn exact(f: &[El], g: &[El], u: usize, k: &Dom) -> Option<Option<Dmp>> {
    let field = Field::of(k).filter(|f| !matches!(f, Field::FF(_)))?;
    let (mut a, mut b) = (vec![0; u + 1], vec![0; u + 1]);
    extent(f, u, &mut a);
    extent(g, u, &mut b);
    if a.iter().zip(&b).any(|(a, b)| a < b) {
        return Some(None);
    }
    let layout = Layout::new(&a);
    let room: Vec<usize> = a.iter().zip(&b).map(|(a, b)| a - b).collect();
    by_words!(layout, quotient(&layout, f, g, &room, k, &field))
}

fn quotient<const W: usize>(
    layout: &Layout,
    f: &[El],
    g: &[El],
    room: &[usize],
    k: &Dom,
    field: &Field,
) -> Option<Option<Dmp>> {
    let u = room.len() - 1;
    let (f, g) = (layout.terms::<W>(f, u), layout.terms::<W>(g, u));
    let a = Coeffs::new(f.iter().map(|t| t.1))?;
    let b = Coeffs::new(g.iter().map(|t| t.1))?;
    let (b, unit) = match field {
        Field::QQ => b.primitive(),
        _ => (b, Int::ONE),
    };
    let spare = layout.spare::<W>();
    let mut most = [0; W];
    for (&n, &(word, shift, _)) in room.iter().zip(&layout.fields) {
        most[word] |= (n as u64) << shift;
    }
    // (a quotient has the factor den(g)/(den(f)*unit))
    let (up, den) = (&b.den, &a.den * &unit);
    let b = b.ints();
    let (first, lead) = (g[0].0, &b[0]);
    let mut left: BTreeMap<Key<W>, Int> = f.iter().map(|t| t.0).zip(a.ints()).collect();
    let mut out: Vec<(Key<W>, El)> = vec![];
    while let Some((m, c)) = left.pop_last() {
        rsympy_num::limit::tick();
        let Some(m) = minus(&m, &first, &spare) else {
            return Some(None);
        };
        if minus(&most, &m, &spare).is_none() {
            return Some(None);
        }
        let (q, r) = c.div_rem_trunc(lead).expect("not 0");
        if !r.is_zero() {
            return Some(None);
        }
        for ((n, _), d) in g.iter().zip(&b).skip(1) {
            use std::collections::btree_map::Entry;
            match left.entry(plus(&m, n)) {
                Entry::Vacant(e) => {
                    e.insert(-&(&q * d));
                }
                Entry::Occupied(mut e) => {
                    e.get_mut().add_in_place(&-&(&q * d));
                    if e.get().is_zero() {
                        e.remove();
                    }
                }
            }
        }
        out.push((m, element(&q * up, &den, field)));
    }
    Some(Some(layout.lists(&mut out, 0, &k.zero())))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::densearith::{dmp_add, dmp_div, dmp_mul_ground, dmp_sub};
    use crate::densebasic::{Terms, dmp_from_dict, dmp_strip, dmp_to_dict, dmp_zero_p};
    use crate::kernels::tests::Dice;
    use crate::monomials::Monom;

    /// The sum of a few terms.
    fn poly(dice: &mut Dice, u: usize, k: &Dom, terms: usize, bits: u64) -> Dmp {
        let mut out = dmp_zero(u);
        for _ in 0..terms {
            let mut t = vec![];
            for v in 0..=u {
                let mut list = vec![if v == 0 {
                    dice.el(k, bits)
                } else {
                    El::List(t)
                }];
                if dice.below(3) == 0 {
                    let zero = if v == 0 {
                        k.zero()
                    } else {
                        El::List(dmp_zero(v - 1))
                    };
                    list.extend(vec![zero; 1 + dice.below(3)]);
                }
                t = dmp_strip(list, v);
            }
            out = dmp_add(&out, &t, u, k);
        }
        out
    }

    #[test]
    fn like_the_nested_lists() {
        let mut dice = Dice(0x1357_9bdf_0246_8ace);
        let (mut divided, mut not) = (0, 0);
        for round in 0..1500 {
            let k = &[Dom::ZZ, Dom::QQ][round % 2];
            let u = [1, 3, 9, 40][dice.below(4)];
            let bits = [3, 30, 62, 150][dice.below(4)];
            let f = poly(&mut dice, u, k, 4, bits);
            let g = poly(&mut dice, u, k, 3, bits);
            if dmp_zero_p(&f, u) || dmp_zero_p(&g, u) {
                continue;
            }
            let h = mul(&f, &g, u, k).expect("few variables");
            // the product term by term, in the plain way
            let (a, b) = (dmp_to_dict(&f, u), dmp_to_dict(&g, u));
            let mut plain = Terms::new();
            for (m, c) in a.iter() {
                for (n, d) in b.iter() {
                    let m: Monom = m.iter().zip(n).map(|(a, b)| a + b).collect();
                    let c = k.mul(c, d);
                    let c = plain.get(&m).map_or(c.clone(), |s| k.add(s, &c));
                    plain.insert(m, c);
                }
            }
            assert_eq!(h, dmp_from_dict(&plain, u, k));
            assert_eq!(exact(&h, &g, u, k), Some(Some(f.clone())), "{f:?} {g:?}");
            assert_eq!(exact(&h, &f, u, k), Some(Some(g.clone())));
            let twice = dmp_mul_ground(&g, &k.from_i64(2), u, k);
            let other = dmp_sub(&h, &poly(&mut dice, u, k, 1, 3), u, k);
            for (h, g) in [(&h, &twice), (&other, &g)] {
                if dmp_zero_p(h, u) {
                    continue;
                }
                let (q, r) = dmp_div(h, g, u, k);
                let q = dmp_zero_p(&r, u).then_some(q);
                *(if q.is_some() { &mut divided } else { &mut not }) += 1;
                assert_eq!(exact(h, g, u, k), Some(q), "{h:?} {g:?}");
            }
        }
        assert!(divided > 100 && not > 100, "{divided} {not}");
    }
}
