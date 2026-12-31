//! Division, powers and Groebner bases of sparse polynomials over ZZ, QQ
//! and GF(p) whose monomials are packed into one number each.
//!
//! A [`Layout`] gives every generator a weight, such that the numbers of
//! two monomials compare as the monomials do in the ring's order and add up
//! when the monomials are multiplied. One bit of each field stays free: it
//! shows an exponent that no longer fits (everything here then returns
//! `None`, and the plain version does the work), and it makes divisibility
//! one subtraction. Fractions are avoided: over QQ all polynomials are
//! integers with a common factor aside.

use std::collections::BinaryHeap;

use rsympy_num::{Int, Rational};

use crate::domain::Dom;
use crate::el::El;
use crate::kernels::{Coeffs, Field};
use crate::monomials::Monom;
use crate::orderings::Order;

/// How monomials become numbers.
struct Layout {
    /// What one more of each generator adds.
    weight: Vec<u128>,
    /// Where the exponent of each generator can be read.
    shift: Vec<u32>,
    /// The bits of one field.
    mask: u128,
    /// The highest bit of every field.
    guard: u128,
}

/// The sums of exponents by which `order` compares, most important first.
fn forms(order: &Order, gens: &[usize], out: &mut Vec<Vec<usize>>) -> Option<()> {
    match order {
        Order::Lex => out.extend(gens.iter().map(|&i| vec![i])),
        Order::Grlex => {
            out.push(gens.to_vec());
            out.extend(gens.iter().map(|&i| vec![i]));
        }
        // (of equal degree, the one with less of the last generator is
        // greater, so it has more of all the others)
        Order::Grevlex => out.extend((1..=gens.len()).rev().map(|n| gens[..n].to_vec())),
        Order::Inverse(_) => return None,
        Order::Product(parts) => {
            for (order, items) in parts {
                let gens: Option<Vec<usize>> =
                    items.iter().map(|&i| gens.get(i).copied()).collect();
                forms(order, &gens?, out)?;
            }
        }
    }
    Some(())
}

impl Layout {
    fn new(order: &Order, ngens: usize) -> Option<Layout> {
        if ngens == 0 || ngens > 32 {
            return None;
        }
        #[cfg(test)]
        if tests::PLAIN.get() {
            return None;
        }
        let gens: Vec<usize> = (0..ngens).collect();
        let mut all = Vec::new();
        forms(order, &gens, &mut all)?;
        if gens.iter().any(|i| !all.iter().any(|f| f.contains(i))) {
            return None;
        }
        all.extend(gens.iter().map(|&i| vec![i]));
        let mut forms: Vec<Vec<usize>> = Vec::new();
        for f in all {
            if !f.is_empty() && !forms.contains(&f) {
                forms.push(f);
            }
        }
        let width = (128 / forms.len() as u32).min(32);
        if width < 4 {
            return None;
        }
        let mut layout = Layout {
            weight: vec![0; ngens],
            shift: vec![0; ngens],
            mask: (1 << width) - 1,
            guard: 0,
        };
        for (at, f) in forms.iter().rev().enumerate() {
            let shift = at as u32 * width;
            layout.guard |= 1 << (shift + width - 1);
            for &i in f {
                layout.weight[i] += 1 << shift;
            }
            if let [i] = f[..] {
                layout.shift[i] = shift;
            }
        }
        Some(layout)
    }

    fn pack(&self, m: &Monom) -> Option<u128> {
        let (mut key, mut degree) = (0, 0u128);
        for (&e, w) in m.iter().zip(&self.weight) {
            let e = u128::try_from(e).ok()?;
            degree += e;
            if degree > self.mask >> 1 {
                return None;
            }
            key += e * w;
        }
        Some(key)
    }

    fn unpack(&self, key: u128) -> Monom {
        let e = |s: &u32| (key >> s & self.mask) as i64;
        self.shift.iter().map(e).collect()
    }

    /// Whether the monomial `a` divides `b`.
    fn divides(&self, a: u128, b: u128) -> bool {
        ((b | self.guard) - a) & self.guard == self.guard
    }

    fn fits(&self, key: u128) -> bool {
        key & self.guard == 0
    }

    fn lcm(&self, a: u128, b: u128) -> Option<u128> {
        let (a, b) = (self.unpack(a), self.unpack(b));
        self.pack(&a.iter().zip(&b).map(|(a, b)| *a.max(b)).collect())
    }
}

/// Where the coefficients are taken from.
trait Ring {
    type C: Clone + PartialEq;
    fn is_zero(c: &Self::C) -> bool;
    fn mul(&self, a: &Self::C, b: &Self::C) -> Self::C;
    fn neg(&self, a: &Self::C) -> Self::C;
    fn add_to(&self, a: &mut Self::C, b: &Self::C);
    /// `(a, b)` without common factors and with `a*c == b*lead`, by which
    /// `a*f - b*g` loses the term `c` of f if g starts with `lead`. `a` is
    /// `None` if it is 1.
    fn cancel(&self, c: &Self::C, lead: &Self::C) -> (Option<Self::C>, Self::C);
    /// How much larger `a` makes numbers.
    fn bits(a: &Self::C) -> u64;
    /// Divides by the content and makes the first one positive or 1, if
    /// the ring has a use for it.
    fn primitive(&self, c: &mut [&mut Self::C]);
}

struct Integers;

impl Ring for Integers {
    type C = Int;
    fn is_zero(c: &Int) -> bool {
        c.is_zero()
    }
    fn mul(&self, a: &Int, b: &Int) -> Int {
        a * b
    }
    fn neg(&self, a: &Int) -> Int {
        -a
    }
    fn add_to(&self, a: &mut Int, b: &Int) {
        a.add_in_place(b);
    }
    fn cancel(&self, c: &Int, lead: &Int) -> (Option<Int>, Int) {
        if lead.is_one() {
            return (None, c.clone());
        }
        let g = c.gcd(lead);
        let a = lead.div_exact(&g);
        ((!a.is_one()).then_some(a), c.div_exact(&g))
    }
    fn bits(a: &Int) -> u64 {
        a.bit_length()
    }
    fn primitive(&self, c: &mut [&mut Int]) {
        let Some(first) = c.first() else { return };
        let mut g = if first.is_negative() {
            Int::from(-1)
        } else {
            Int::ONE
        };
        // (the smallest number first, which soon shows that there is nothing
        // in common)
        let least = c.iter().min_by_key(|c| c.bit_length()).expect("not empty");
        let mut d = least.abs();
        for c in c.iter() {
            if d.is_one() {
                break;
            }
            d = d.gcd(c);
        }
        g = &g * &d;
        if !g.is_one() {
            c.iter_mut().for_each(|c| **c = c.div_exact(&g));
        }
    }
}

/// GF(p), `p < 2**63`.
struct Modulo(u64);

impl Modulo {
    fn inverse(&self, a: u64) -> Option<u64> {
        crate::divide::invert(a, self.0)
    }
}

impl Ring for Modulo {
    type C = u64;
    fn is_zero(c: &u64) -> bool {
        *c == 0
    }
    fn mul(&self, a: &u64, b: &u64) -> u64 {
        if self.0 >> 32 == 0 {
            a * b % self.0
        } else {
            (u128::from(*a) * u128::from(*b) % u128::from(self.0)) as u64
        }
    }
    fn neg(&self, a: &u64) -> u64 {
        if *a == 0 { 0 } else { self.0 - a }
    }
    fn add_to(&self, a: &mut u64, b: &u64) {
        *a += b;
        if *a >= self.0 {
            *a -= self.0;
        }
    }
    /// (`lead` is 1 here.)
    fn cancel(&self, c: &u64, _: &u64) -> (Option<u64>, u64) {
        (None, *c)
    }
    fn bits(_: &u64) -> u64 {
        0
    }
    fn primitive(&self, c: &mut [&mut u64]) {
        let Some(first) = c.first() else { return };
        // (inputs have an inverse, and p is a prime for all others)
        if let Some(i) = self.inverse(**first) {
            c.iter_mut().for_each(|c| **c = self.mul(c, &i));
        }
    }
}

/// A polynomial, its greatest monomial first.
#[derive(Clone, PartialEq)]
struct Poly<C> {
    keys: Vec<u128>,
    c: Vec<C>,
}

impl<C: Clone> Poly<C> {
    fn new(keys: Vec<u128>, c: Vec<C>) -> Poly<C> {
        let mut at: Vec<usize> = (0..keys.len()).collect();
        at.sort_unstable_by_key(|&i| std::cmp::Reverse(keys[i]));
        Poly {
            keys: at.iter().map(|&i| keys[i]).collect(),
            c: at.iter().map(|&i| c[i].clone()).collect(),
        }
    }

    fn primitive<R: Ring<C = C>>(&mut self, r: &R) {
        r.primitive(&mut self.c.iter_mut().collect::<Vec<_>>());
    }
}

/// Finds the place of a monomial, by open addressing.
struct Places {
    keys: Vec<u128>,
    /// 1 + positions in `keys`, or 0.
    table: Vec<u32>,
}

impl Places {
    fn new(keys: Vec<u128>) -> Places {
        let mut places = Places {
            keys,
            table: vec![],
        };
        places.grow();
        places
    }

    #[inline]
    fn slot(&self, key: u128) -> usize {
        let h =
            (key as u64 ^ ((key >> 64) as u64).rotate_left(23)).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        let mask = self.table.len() - 1;
        let mut s = (h >> 32) as usize & mask;
        while self.table[s] != 0 && self.keys[self.table[s] as usize - 1] != key {
            s = (s + 1) & mask;
        }
        s
    }

    fn grow(&mut self) {
        self.table = vec![0; (self.keys.len() * 4).next_power_of_two().max(64)];
        for i in 0..self.keys.len() {
            let s = self.slot(self.keys[i]);
            self.table[s] = i as u32 + 1;
        }
    }

    /// The next place, for the key that belongs into `slot`.
    fn push(&mut self, slot: usize, key: u128) -> u32 {
        let i = self.keys.len() as u32;
        self.keys.push(key);
        self.table[slot] = i + 1;
        if self.keys.len() * 2 > self.table.len() {
            self.grow();
        }
        i
    }
}

/// A polynomial that is taken apart from its greatest term on, while
/// others are added below it.
struct Rest<C> {
    heap: BinaryHeap<(u128, u32)>,
    places: Places,
    c: Vec<C>,
}

impl<C: Clone> Rest<C> {
    fn new(f: &Poly<C>) -> Rest<C> {
        // (from the greatest on, so this is a heap)
        let heap: Vec<(u128, u32)> = f.keys.iter().copied().zip(0..).collect();
        Rest {
            heap: heap.into(),
            places: Places::new(f.keys.clone()),
            c: f.c.clone(),
        }
    }

    #[inline]
    fn add<R: Ring<C = C>>(&mut self, r: &R, key: u128, c: C) {
        let s = self.places.slot(key);
        match self.places.table[s] {
            0 => {
                let i = self.places.push(s, key);
                self.heap.push((key, i));
                self.c.push(c);
            }
            i => r.add_to(&mut self.c[i as usize - 1], &c),
        }
    }

    /// Adds `c * x**m` times the terms of `g` from the `from`-th on.
    fn add_product<R: Ring<C = C>>(
        &mut self,
        r: &R,
        layout: &Layout,
        (g, from): (&Poly<C>, usize),
        m: u128,
        c: &C,
    ) -> Option<()> {
        for (k, b) in g.keys[from..].iter().zip(&g.c[from..]) {
            if !layout.fits(k + m) {
                return None;
            }
            self.add(r, k + m, r.mul(b, c));
        }
        Some(())
    }

    /// Takes out the greatest term that is not 0.
    fn pop<R: Ring<C = C>>(&mut self) -> Option<(u128, C)> {
        loop {
            let (key, i) = self.heap.pop()?;
            let c = &self.c[i as usize];
            // (what is left there does no harm: nothing adds to it again)
            if !R::is_zero(c) {
                return Some((key, c.clone()));
            }
        }
    }

    /// The coefficients that are still in use.
    fn live(&mut self) -> Vec<&mut C> {
        let mut live = vec![false; self.c.len()];
        self.heap.iter().for_each(|t| live[t.1 as usize] = true);
        let all = self.c.iter_mut().zip(live);
        all.filter_map(|(c, live)| live.then_some(c)).collect()
    }
}

/// How the coefficients of a polynomial are stored: `c[i] * num / den`.
struct Scaled<C> {
    f: Poly<C>,
    num: Int,
    den: Int,
}

type Pairs<'a> = [(&'a Monom, &'a El)];

fn coeffs(f: &Pairs) -> Option<Coeffs> {
    Coeffs::new(f.iter().map(|t| t.1))
}

fn keys(f: &Pairs, layout: &Layout) -> Option<Vec<u128>> {
    f.iter().map(|t| layout.pack(t.0)).collect()
}

/// The integers of `f`, over QQ without their content.
fn integers(f: &Pairs, layout: &Layout, qq: bool) -> Option<Scaled<Int>> {
    let c = coeffs(f)?;
    let mut f = Poly::new(keys(f, layout)?, c.ints());
    let (first, mut num) = (f.c.first().cloned(), Int::ONE);
    if qq && let Some(first) = first {
        f.primitive(&Integers);
        num = first.div_exact(&f.c[0]);
    }
    Some(Scaled { f, num, den: c.den })
}

fn residues(f: &Pairs, layout: &Layout) -> Option<Poly<u64>> {
    let word = |c: &El| match c {
        El::Ff(n) => n.as_u64(),
        _ => None,
    };
    let c: Option<Vec<u64>> = f.iter().map(|t| word(t.1)).collect();
    Some(Poly::new(keys(f, layout)?, c?))
}

/// GF(p) for a modulus that fits.
fn modulo(p: &Int) -> Option<Modulo> {
    p.as_i64().map(|p| Modulo(p as u64))
}

type Terms = Vec<(Monom, El)>;

fn ratio(n: Int, d: &Int) -> El {
    El::Rat(Rational::new(n, d.clone()).expect("not 0"))
}

/// The quotients by `gs` (the first that divides a term gets it) and the
/// remainder, as `PolyElement.div`: every polynomial from its greatest term
/// down, which is the order in which SymPy finds the terms.
pub(crate) fn div(
    f: &Pairs,
    gs: &[Vec<(&Monom, &El)>],
    order: &Order,
    k: &Dom,
) -> Option<(Vec<Terms>, Terms)> {
    let layout = &Layout::new(order, f.first()?.0.len())?;
    let mut quotients: Vec<Terms> = vec![vec![]; gs.len()];
    let mut remainder = Terms::new();
    match Field::of(k)? {
        Field::FF(p) => {
            let r = &modulo(p)?;
            let mut inverse = Vec::new();
            let mut monic = Vec::new();
            for g in gs {
                let mut g = residues(g, layout)?;
                inverse.push(r.inverse(g.c[0])?);
                g.primitive(r);
                monic.push(g);
            }
            let mut rest = Rest::new(&residues(f, layout)?);
            let el = |c: u64| El::Ff(Int::from(c));
            while let Some((key, c)) = rest.pop::<Modulo>() {
                match monic.iter().position(|g| layout.divides(g.keys[0], key)) {
                    Some(i) => {
                        let (g, m) = (&monic[i], key - monic[i].keys[0]);
                        rest.add_product(r, layout, (g, 1), m, &r.neg(&c))?;
                        quotients[i].push((layout.unpack(m), el(r.mul(&c, &inverse[i]))));
                    }
                    None => remainder.push((layout.unpack(key), el(c))),
                }
            }
        }
        Field::ZZ => {
            let r = &Integers;
            let all: Option<Vec<_>> = gs.iter().map(|g| integers(g, layout, false)).collect();
            let gs: Vec<Poly<Int>> = all?.into_iter().map(|g| g.f).collect();
            let mut rest = Rest::new(&integers(f, layout, false)?.f);
            while let Some((key, c)) = rest.pop::<Integers>() {
                let hit = gs.iter().enumerate().find_map(|(i, g)| {
                    if !layout.divides(g.keys[0], key) {
                        return None;
                    }
                    let (q, left) = c.div_rem_trunc(&g.c[0]).expect("not 0");
                    left.is_zero().then_some((i, q))
                });
                match hit {
                    Some((i, q)) => {
                        let (g, m) = (&gs[i], key - gs[i].keys[0]);
                        rest.add_product(r, layout, (g, 1), m, &-&q)?;
                        quotients[i].push((layout.unpack(m), El::Int(q)));
                    }
                    None => remainder.push((layout.unpack(key), El::Int(c))),
                }
            }
        }
        Field::QQ => {
            let r = &Integers;
            let all: Option<Vec<_>> = gs.iter().map(|g| integers(g, layout, true)).collect();
            let gs = all?;
            let f = integers(f, layout, true)?;
            let mut rest = Rest::new(&f.f);
            // what is left is `rest * num/den`
            let (num, mut den) = (f.num, f.den);
            let mut grown = 0;
            while let Some((key, c)) = rest.pop::<Integers>() {
                let Some(i) = gs.iter().position(|g| layout.divides(g.f.keys[0], key)) else {
                    remainder.push((layout.unpack(key), ratio(&c * &num, &den)));
                    continue;
                };
                let (g, m) = (&gs[i].f, key - gs[i].f.keys[0]);
                let (a, b) = r.cancel(&c, &g.c[0]);
                if let Some(a) = a {
                    grown += Integers::bits(&a);
                    let mut live = rest.live();
                    live.iter_mut().for_each(|c| **c = &**c * &a);
                    den = &den * &a;
                    if grown > 256 {
                        // the factor that all of them share with `den`
                        grown = 0;
                        let mut d = den.gcd(&b);
                        for c in &live {
                            if d.is_one() {
                                break;
                            }
                            d = d.gcd(c);
                        }
                        if !d.is_one() {
                            live.iter_mut().for_each(|c| **c = c.div_exact(&d));
                            den = den.div_exact(&d);
                            let b = b.div_exact(&d);
                            rest.add_product(r, layout, (g, 1), m, &-&b)?;
                            let q = ratio(&(&b * &num) * &gs[i].den, &(&den * &gs[i].num));
                            quotients[i].push((layout.unpack(m), q));
                            continue;
                        }
                    }
                }
                rest.add_product(r, layout, (g, 1), m, &-&b)?;
                let q = ratio(&(&b * &num) * &gs[i].den, &(&den * &gs[i].num));
                quotients[i].push((layout.unpack(m), q));
            }
        }
    }
    Some((quotients, remainder))
}

/// `_pow_multinomial(n)` for the terms of `f` in their order: the terms in
/// the order in which SymPy's dict has them.
pub(crate) fn pow(f: &Pairs, n: i64, k: &Dom) -> Option<Terms> {
    let layout = &Layout::new(&Order::Lex, f.first()?.0.len())?;
    let keys = keys(f, layout)?;
    // (no term of the result has an exponent above n times the greatest)
    let degree = f.iter().map(|t| t.0.iter().sum::<i64>()).max()?;
    if u128::try_from(degree.checked_mul(n)?).ok()? > layout.mask >> 1 {
        return None;
    }
    match Field::of(k)? {
        Field::FF(p) => {
            let r = &modulo(p)?;
            let c: Option<Vec<u64>> = (f.iter())
                .map(|t| match t.1 {
                    El::Ff(n) => n.as_u64(),
                    _ => None,
                })
                .collect();
            let one = 1 % r.0;
            let sums = powers(r, one, &keys, &c?, n)?;
            let el = |(m, c): (u128, u64)| (layout.unpack(m), El::Ff(Int::from(c)));
            Some(sums.into_iter().map(el).collect())
        }
        field => {
            let c = coeffs(f)?;
            let sums = powers(&Integers, Int::ONE, &keys, &c.ints(), n)?;
            let den = c.den.pow(n as u64);
            let qq = matches!(field, Field::QQ);
            let el = |(m, c): (u128, Int)| {
                let c = if qq { ratio(c, &den) } else { El::Int(c) };
                (layout.unpack(m), c)
            };
            Some(sums.into_iter().map(el).collect())
        }
    }
}

fn powers<R: Ring>(
    r: &R,
    one: R::C,
    keys: &[u128],
    c: &[R::C],
    n: i64,
) -> Option<Vec<(u128, R::C)>> {
    let size = usize::try_from(n).ok()? + 1;
    let powers = |c: &R::C| {
        let next = |last: &Option<R::C>| Some(last.as_ref().map_or(one.clone(), |l| r.mul(l, c)));
        std::iter::successors(next(&None), |l| next(&Some(l.clone())))
            .take(size)
            .collect::<Vec<_>>()
    };
    let table: Vec<Vec<R::C>> = c.iter().map(powers).collect();
    // Pascal's triangle
    let mut choose: Vec<Vec<R::C>> = vec![vec![one.clone()]];
    for i in 1..size {
        let last = &choose[i - 1];
        let mut row = vec![one.clone()];
        for j in 1..i {
            let mut c = last[j - 1].clone();
            r.add_to(&mut c, &last[j]);
            row.push(c);
        }
        row.push(one.clone());
        choose.push(row);
    }
    let mut places = Places::new(vec![]);
    let mut sums: Vec<R::C> = Vec::new();
    rsympy_ntheory::multinomial_exponents(keys.len(), n, |e| {
        let (mut key, mut left) = (0, size - 1);
        let mut sum: Option<R::C> = None;
        for (i, &e) in e.iter().enumerate() {
            if e == 0 {
                continue;
            }
            key += e as u128 * keys[i];
            let e = e as usize;
            for c in [&choose[left][e], &table[i][e]] {
                sum = Some(sum.map_or_else(|| c.clone(), |s| r.mul(&s, c)));
            }
            left -= e;
        }
        let c = sum.unwrap_or(one.clone());
        // `p[m] = p.get(m, 0) + c`, without the entry if that is 0 (what
        // comes later goes to the end)
        let slot = places.slot(key);
        match places.table[slot] {
            i if i != 0 && !R::is_zero(&sums[i as usize - 1]) => {
                r.add_to(&mut sums[i as usize - 1], &c);
            }
            _ => {
                places.push(slot, key);
                sums.push(c);
            }
        }
    });
    let terms = places.keys.into_iter().zip(sums);
    Some(terms.filter(|t| !R::is_zero(&t.1)).collect())
}

// ----- Groebner bases -----

/// The basis so far. All polynomials are primitive or monic.
struct Basis<'a, R: Ring> {
    r: &'a R,
    layout: &'a Layout,
    f: Vec<Poly<R::C>>,
    /// What is in the basis, by leading monomial.
    active: Vec<usize>,
    pairs: Vec<Pair>,
}

struct Pair {
    lcm: u128,
    of: (usize, usize),
}

impl<R: Ring> Basis<'_, R> {
    fn lm(&self, i: usize) -> u128 {
        self.f[i].keys[0]
    }

    /// The normal form of `rest` with respect to `by`.
    fn normal(&self, mut rest: Rest<R::C>, by: &[usize]) -> Option<Poly<R::C>> {
        let r = self.r;
        let mut out = Poly {
            keys: vec![],
            c: vec![],
        };
        let mut grown = 0;
        while let Some((key, c)) = rest.pop::<R>() {
            let hit = by.iter().find(|&&i| self.layout.divides(self.lm(i), key));
            let Some(&i) = hit else {
                out.keys.push(key);
                out.c.push(c);
                continue;
            };
            let g = &self.f[i];
            let (a, b) = r.cancel(&c, &g.c[0]);
            if let Some(a) = a {
                grown += R::bits(&a);
                let mut all = rest.live();
                all.extend(out.c.iter_mut());
                all.iter_mut().for_each(|c| **c = r.mul(c, &a));
            }
            rest.add_product(r, self.layout, (g, 1), key - g.keys[0], &r.neg(&b))?;
            if grown > 256 {
                grown = 0;
                let mut all = rest.live();
                all.extend(out.c.iter_mut());
                r.primitive(&mut all);
            }
        }
        out.primitive(r);
        Some(out)
    }

    /// The S-polynomial of two of them, without its leading terms.
    fn spoly(&self, pair: &Pair) -> Option<Rest<R::C>> {
        let (f, g) = (&self.f[pair.of.0], &self.f[pair.of.1]);
        let (a, b) = self.r.cancel(&f.c[0], &g.c[0]);
        let mut rest = Rest::new(&Poly {
            keys: vec![],
            c: vec![],
        });
        let a = a.unwrap_or_else(|| self.r.cancel(&g.c[0], &g.c[0]).1);
        rest.add_product(self.r, self.layout, (f, 1), pair.lcm - f.keys[0], &a)?;
        rest.add_product(
            self.r,
            self.layout,
            (g, 1),
            pair.lcm - g.keys[0],
            &self.r.neg(&b),
        )?;
        Some(rest)
    }

    /// Takes in `h` as in `update(G, B, ih)`; [BW] page 230.
    fn take(&mut self, h: Poly<R::C>) -> Option<()> {
        let layout = self.layout;
        let (ih, mh) = (self.f.len(), h.keys[0]);
        self.f.push(h);
        let lcms: Option<Vec<(usize, u128)>> = (self.active.iter())
            .map(|&i| Some((i, layout.lcm(mh, self.lm(i))?)))
            .collect();
        let mut left = lcms?;
        let mut new: Vec<(usize, u128)> = Vec::new();
        while let Some((i, lcm)) = left.pop() {
            let divides = |p: &(usize, u128)| layout.divides(p.1, lcm);
            if mh + self.lm(i) == lcm || !left.iter().any(divides) && !new.iter().any(divides) {
                new.push((i, lcm));
            }
        }
        let mut pairs = std::mem::take(&mut self.pairs);
        let mut old = Vec::with_capacity(pairs.len());
        for p in pairs.drain(..) {
            let same = |i: usize| Some(layout.lcm(self.lm(i), mh)? == p.lcm);
            if !layout.divides(mh, p.lcm) || same(p.of.0)? || same(p.of.1)? {
                old.push(p);
            }
        }
        for (i, lcm) in new {
            if mh + self.lm(i) == lcm {
                continue;
            }
            old.push(Pair { lcm, of: (i, ih) });
        }
        self.pairs = old;
        let mut active = std::mem::take(&mut self.active);
        active.retain(|&i| !layout.divides(mh, self.lm(i)));
        let at = active.partition_point(|&i| self.lm(i) < mh);
        active.insert(at, ih);
        self.active = active;
        Some(())
    }

    /// The reduced basis of `f`, the greatest leading monomial first.
    fn run(&mut self, f: Vec<Poly<R::C>>) -> Option<Vec<Poly<R::C>>> {
        // each reduced by those before it, until nothing changes: without it
        // the coefficients of a system with many polynomials explode
        self.f = f;
        let mut f = loop {
            let reduced: Option<Vec<_>> = (0..self.f.len())
                .map(|i| self.normal(Rest::new(&self.f[i]), &(0..i).collect::<Vec<_>>()))
                .collect();
            let mut reduced = reduced?;
            reduced.retain(|f| !f.keys.is_empty());
            if reduced == self.f {
                break std::mem::take(&mut self.f);
            }
            self.f = reduced;
        };
        f.sort_by_key(|f| f.keys[0]);
        for f in f {
            let h = self.normal(Rest::new(&f), &self.active)?;
            if !h.keys.is_empty() {
                self.take(h)?;
            }
        }
        loop {
            let least = self.pairs.iter().enumerate();
            // (SymPy's choice; counting degrees as if everything were
            // homogeneous, "sugar", is much worse on some systems)
            let Some((at, _)) = least.min_by_key(|(_, p)| p.lcm) else {
                break;
            };
            let pair = self.pairs.swap_remove(at);
            let h = self.normal(self.spoly(&pair)?, &self.active)?;
            if h.keys.first() == Some(&0) {
                return Some(vec![h]);
            }
            if !h.keys.is_empty() {
                self.take(h)?;
            }
        }
        let reduce = |&i: &usize| {
            let others: Vec<usize> = self.active.iter().copied().filter(|&j| j != i).collect();
            self.normal(Rest::new(&self.f[i]), &others)
        };
        self.active.iter().rev().map(reduce).collect()
    }
}

fn basis<R: Ring>(r: &R, layout: &Layout, f: Vec<Poly<R::C>>) -> Option<Vec<Poly<R::C>>> {
    let mut basis = Basis {
        r,
        layout,
        f: vec![],
        active: vec![],
        pairs: vec![],
    };
    basis.run(f)
}

/// The reduced Groebner basis over a field. There is only one, so the way
/// there does not show; SymPy has its polynomials and their terms from the
/// greatest on.
pub(crate) fn groebner(f: &[Vec<(&Monom, &El)>], order: &Order, k: &Dom) -> Option<Vec<Terms>> {
    let f: Vec<&Vec<_>> = f.iter().filter(|f| !f.is_empty()).collect();
    let layout = &Layout::new(order, f.first()?.first()?.0.len())?;
    match Field::of(k)? {
        Field::ZZ => None,
        Field::FF(p) => {
            let r = &modulo(p)?;
            if !rsympy_ntheory::isprime(p) {
                return None;
            }
            let mut polys = Vec::new();
            for f in f {
                let mut f = residues(f, layout)?;
                r.inverse(f.c[0])?;
                f.primitive(r);
                polys.push(f);
            }
            let made = basis(r, layout, polys)?;
            let term = |(&m, &c): (&u128, &u64)| (layout.unpack(m), El::Ff(Int::from(c)));
            Some(
                (made
                    .iter()
                    .map(|g| g.keys.iter().zip(&g.c).map(term).collect()))
                .collect(),
            )
        }
        Field::QQ => {
            let polys: Option<Vec<_>> = f.iter().map(|f| integers(f, layout, true)).collect();
            let polys = polys?.into_iter().map(|f| f.f).collect();
            let made = basis(&Integers, layout, polys)?;
            let monic = |g: &Poly<Int>| {
                let term = |(&m, c): (&u128, &Int)| (layout.unpack(m), ratio(c.clone(), &g.c[0]));
                g.keys.iter().zip(&g.c).map(term).collect()
            };
            Some(made.iter().map(monic).collect())
        }
    }
}

#[cfg(test)]
mod tests {
    use std::cell::Cell;
    use std::sync::Arc;

    use super::*;
    use crate::el::{Name, Obj};
    use crate::error::{Kind, catch};
    use crate::groebnertools::groebner;
    use crate::rings::{PolyElem, PolyRing};

    thread_local! {
        /// Whether the plain versions do all the work.
        pub(super) static PLAIN: Cell<bool> = const { Cell::new(false) };
    }

    fn both<T: PartialEq + std::fmt::Debug>(what: &str, f: impl Fn() -> T) {
        let fast = f();
        PLAIN.set(true);
        let plain = f();
        PLAIN.set(false);
        assert_eq!(fast, plain, "{what}");
    }

    struct Dice(u64);

    impl Dice {
        fn roll(&mut self, n: u64) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0 % n
        }

        fn poly(&mut self, ring: &Arc<PolyRing>, terms: u64, top: u64, size: u64) -> PolyElem {
            let k = &ring.domain;
            let mut p = ring.zero();
            for _ in 0..=self.roll(terms) {
                let m = (0..ring.ngens()).map(|_| self.roll(top) as i64).collect();
                let c = k.from_i64(self.roll(size) as i64 - size as i64 / 2);
                let d = k.from_i64(1 + self.roll(4) as i64);
                let c = if k.is_field() && d.truthy() {
                    k.quo(&c, &d)
                } else {
                    c
                };
                p = p.add(&ring.term_new(m, c));
            }
            p
        }
    }

    fn ring(n: usize, k: Dom, order: Order) -> Arc<PolyRing> {
        let symbols = ["x", "y", "z", "t"][..n].iter();
        let symbols = symbols.map(|s| Obj::new(Name((*s).to_string())));
        PolyRing::new(symbols.collect(), k, order)
    }

    fn orders() -> [Order; 5] {
        [
            Order::Lex,
            Order::Grlex,
            Order::Grevlex,
            Order::Product(vec![(Order::Grevlex, vec![0]), (Order::Grlex, vec![1, 2])]),
            Order::Inverse(Box::new(Order::Lex)),
        ]
    }

    /// The terms with their order.
    fn list(p: &PolyElem) -> Vec<(Monom, El)> {
        p.d.iter().map(|(m, c)| (m.clone(), c.clone())).collect()
    }

    #[test]
    fn as_without_packing() {
        let mut dice = Dice(0x51ab_c0de_1234_5677);
        let fields = || {
            [
                Dom::ZZ,
                Dom::QQ,
                Dom::gf(Int::from(7), true),
                Dom::gf(Int::from(1_000_003), true),
            ]
        };
        for round in 0..150 {
            for k in fields() {
                for order in &orders()[..4] {
                    let r = ring(3, k.clone(), order.clone());
                    let size = [5, 1 << 40][round % 2];
                    let mut one = |terms, top| dice.poly(&r, terms, top, size);
                    let f = one(12, 5);
                    let gs: Vec<_> = [one(3, 3), one(5, 3), one(4, 2)].into();
                    let gs: Vec<_> = gs.into_iter().filter(|g| !g.is_zero()).collect();
                    let what = format!("{f:?} {gs:?} {order:?}");
                    both(&what, || {
                        let (q, r) = f.div_list(&gs);
                        (q.iter().map(list).collect::<Vec<_>>(), list(&r))
                    });
                    both(&what, || list(&f.rem(&gs)));
                    let p = one(5, 4);
                    if !p.is_zero() {
                        let n = 1 + dice.roll(8) as i64;
                        both(&format!("({p:?})**{n}"), || list(&p.pow(n)));
                    }
                }
            }
        }
    }

    #[test]
    fn groebner_bases() {
        let mut dice = Dice(0x51ab_c0de_1234_5677);
        for round in 0..60 {
            for k in [
                Dom::ZZ,
                Dom::QQ,
                Dom::gf(Int::from(7), true),
                Dom::gf(Int::from(1_000_003), true),
            ] {
                for order in &orders()[..4] {
                    let r = ring(3, k.clone(), order.clone());
                    let n = 2 + round % 2;
                    let mut f: Vec<_> = (0..n).map(|_| dice.poly(&r, 3, 3, 9)).collect();
                    if round % 3 == 0 {
                        // many, some of them more than once
                        f.extend((0..6).map(|_| dice.poly(&r, 3, 3, 9)));
                        f.push(f[0].clone());
                    }
                    both(&format!("{f:?} {order:?}"), || {
                        let g = catch(&[Kind::ZeroDivisionError], || {
                            groebner(&f, &r, Some("buchberger"))
                        });
                        let g = g.unwrap_or_default();
                        g.iter().map(list).collect::<Vec<_>>()
                    });
                }
            }
        }
    }
}
