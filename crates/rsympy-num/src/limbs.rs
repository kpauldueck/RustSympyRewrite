//! Arithmetic on the mantissas of floating-point numbers of up to a thousand
//! bits, without memory from the heap but for the result.
//!
//! What a binary float does with its mantissas is always the same: one
//! product, sum or quotient, rounded to some bits, without the zeros at its
//! end. As [`Int`] operations that is four or five numbers, each with memory
//! of its own. Here all of them but the last stay on the stack. The
//! functions give `None` for numbers that are too long.

use std::borrow::Cow;
use std::cmp::Ordering;

use dashu_int::{IBig, UBig, Word};

use crate::int::Int;

/// The most words of an operand.
const MOST: usize = 16;
/// Room for a product, and for a sum of numbers of different size.
const ROOM: usize = 2 * MOST + 4;
/// The same for the usual precisions. Room costs time: all of it is cleared
/// and copied.
const LITTLE: usize = 8;
/// For products of two numbers of 256 bits, as in `nroots` at degree 20 or
/// with complex numbers of 60 digits.
const FEW: usize = 12;
/// For a few hundred bits.
const MIDDLE: usize = 18;

/// How a magnitude loses its last bits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cut {
    /// Towards zero.
    Down,
    /// Away from zero.
    Up,
    /// To the nearest, a tie to the even one.
    Nearest,
}

/// An odd number times a power of two.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Odd {
    pub man: Int,
    pub exp: i64,
    /// The bits of `man`.
    pub bits: i64,
}

/// A magnitude on the stack: `words[..len]`, the last of them not zero.
struct Words<const R: usize> {
    words: [u64; R],
    len: usize,
}

impl<const R: usize> Words<R> {
    const ZERO: Words<R> = Words {
        words: [0; R],
        len: 0,
    };

    #[inline(always)]
    fn of(n: &Int, most: usize) -> Option<Words<R>> {
        let mut own = Words::ZERO;
        if let Some(v) = n.as_i64() {
            own.words[0] = v.unsigned_abs();
            own.len = usize::from(v != 0);
            return Some(own);
        }
        let words = n.words();
        let per = (64 / Word::BITS) as usize;
        if words.len() > most * per {
            return None;
        }
        for (i, w) in words.iter().enumerate() {
            own.words[i / per] |= (u128::from(*w) as u64) << (i % per * Word::BITS as usize);
        }
        own.len = words.len().div_ceil(per);
        Some(own)
    }

    fn own(&self) -> &[u64] {
        &self.words[..self.len]
    }

    /// Sets the length, from the words up to `most`.
    #[inline(always)]
    fn trim(mut self, most: usize) -> Words<R> {
        self.len = self.words[..most]
            .iter()
            .rposition(|w| *w != 0)
            .map_or(0, |i| i + 1);
        self
    }

    fn bits(&self) -> u64 {
        match self.own().last() {
            None => 0,
            Some(w) => self.len as u64 * 64 - u64::from(w.leading_zeros()),
        }
    }

    /// The number times `2**n`, if there is room for it.
    #[inline(always)]
    fn shl(&self, n: u64) -> Option<Words<R>> {
        let (by, bit) = (usize::try_from(n / 64).ok()?, n % 64);
        if self.len + by + 1 > R {
            return None;
        }
        let mut out = Words::<R>::ZERO;
        let mut carry = 0;
        for (i, w) in self.own().iter().enumerate() {
            let wide = u128::from(*w) << bit;
            out.words[i + by] = wide as u64 | carry;
            carry = (wide >> 64) as u64;
        }
        out.words[self.len + by] = carry;
        Some(out.trim(self.len + by + 1))
    }

    fn bit(&self, n: u64) -> bool {
        self.words[(n / 64) as usize] >> (n % 64) & 1 == 1
    }

    /// Whether any of the lowest `n` bits is set.
    fn any_below(&self, n: u64) -> bool {
        let (whole, rest) = ((n / 64) as usize, n % 64);
        if whole >= self.len {
            return self.len > 0;
        }
        self.words[..whole].iter().any(|w| *w != 0) || self.words[whole] & ((1 << rest) - 1) != 0
    }

    /// The number of bits from `n` on that are the same as `value`.
    fn run(&self, n: u64, value: bool) -> u64 {
        let flip = if value { u64::MAX } else { 0 };
        let (at, bit) = ((n / 64) as usize, n % 64);
        let first = u64::from(((self.words[at] ^ flip) >> bit).trailing_zeros());
        if first < 64 - bit {
            return first;
        }
        let mut run = 64 - bit;
        for w in &self.words[at + 1..self.len] {
            let zeros = (w ^ flip).trailing_zeros();
            run += u64::from(zeros);
            if zeros < 64 {
                break;
            }
        }
        run
    }

    /// `self >> n`, with the last bit set.
    fn odd(&self, n: u64) -> (Int, i64) {
        let (by, bit) = ((n / 64) as usize, n % 64);
        let mut out = [0; R];
        let len = self.len.saturating_sub(by);
        for (i, o) in out.iter_mut().enumerate().take(len) {
            let high = self.words.get(i + by + 1).copied().unwrap_or(0);
            let wide = u128::from(high) << 64 | u128::from(self.words[i + by]);
            *o = (wide >> bit) as u64;
        }
        out[0] |= 1;
        let len = out.iter().rposition(|w| *w != 0).map_or(0, |i| i + 1);
        let bits = len as i64 * 64 - i64::from(out[len - 1].leading_zeros());
        (from_words::<R>(&out[..len]), bits)
    }

    /// The number, which is not zero, rounded to `prec` bits (0: all of
    /// them). `more`: it goes on with a bit that is set, and is longer than
    /// `prec` bits.
    fn round(&self, prec: u64, cut: Cut, more: bool) -> Odd {
        let bits = self.bits();
        let n = if prec == 0 {
            0
        } else {
            bits.saturating_sub(prec)
        };
        let up = n > 0
            && match cut {
                Cut::Down => false,
                Cut::Up => more || self.any_below(n),
                Cut::Nearest => {
                    self.bit(n - 1) && (more || self.any_below(n - 1) || n < bits && self.bit(n))
                }
            };
        // One more than a number that ends in ones has as many zeros there,
        // and the bit above them set: no need to add.
        let zeros = if n < bits { self.run(n, up) } else { 0 };
        let (man, bits) = self.odd(n + zeros);
        Odd {
            man,
            exp: (n + zeros) as i64,
            bits,
        }
    }
}

/// The words of `n` as 64-bit ones, whatever the size of the machine's.
#[cfg(target_pointer_width = "64")]
pub fn words_of(n: &UBig) -> Cow<'_, [u64]> {
    Cow::Borrowed(n.as_words())
}

/// The number with these words.
#[cfg(target_pointer_width = "64")]
pub fn of_words(words: &[u64]) -> UBig {
    UBig::from_words(words)
}

/// The words of `n` as 64-bit ones, whatever the size of the machine's.
#[cfg(not(target_pointer_width = "64"))]
pub fn words_of(n: &UBig) -> Cow<'_, [u64]> {
    let pair = |w: &[Word]| (0..w.len()).fold(0, |a, i| a | u64::from(w[i]) << (32 * i));
    Cow::Owned(n.as_words().chunks(2).map(pair).collect())
}

/// The number with these words.
#[cfg(not(target_pointer_width = "64"))]
pub fn of_words(words: &[u64]) -> UBig {
    let halves = words.iter().flat_map(|w| [*w as Word, (w >> 32) as Word]);
    UBig::from_words(&halves.collect::<Vec<_>>())
}

/// The number with these words, of which the last is not zero.
pub fn from_words<const R: usize>(words: &[u64]) -> Int {
    match words {
        [w] => return Int::from(*w),
        [low, high] => {
            let wide = u128::from(*high) << 64 | u128::from(*low);
            return Int::from_ubig(UBig::from(wide));
        }
        _ => {}
    }
    if Word::BITS == 64 {
        let mut own = [0 as Word; R];
        for (o, w) in own.iter_mut().zip(words) {
            *o = *w as Word;
        }
        return Int::from_ubig(UBig::from_words(&own[..words.len()]));
    }
    let per = (64 / Word::BITS) as usize;
    let word = |i: usize| (words[i / per] >> (i % per * Word::BITS as usize)) as Word;
    let own: Vec<Word> = (0..words.len() * per).map(word).collect();
    Int::from_ubig(UBig::from_words(&own))
}

/// `|n| * 2**exp` in fixed point: the whole part, and a fraction of `N` words
/// of which the lowest comes first. What does not fit is cut off; `None` if
/// the whole part is too long.
pub fn fraction<const N: usize>(n: &Int, exp: i64) -> Option<(u64, [u64; N])> {
    let small = [n.as_i64().map_or(0, i64::unsigned_abs)];
    let big = n.words();
    let word = |i: i64| {
        let i = usize::try_from(i).ok()?;
        if big.is_empty() {
            small.get(i).copied()
        } else if Word::BITS == 64 {
            big.get(i).map(|w| u128::from(*w) as u64)
        } else {
            let per = (64 / Word::BITS) as usize;
            let parts = big.get(i.checked_mul(per)?..)?.iter().take(per);
            parts
                .enumerate()
                .map(|(j, w)| (u128::from(*w) as u64) << (j as u32 * Word::BITS))
                .reduce(|a, b| a | b)
        }
    };
    // the 64 bits of `n` from the bit `at` on
    let bits = |at: i64| {
        let (i, bit) = (at.div_euclid(64), at.rem_euclid(64));
        let low = word(i).unwrap_or(0) >> bit;
        if bit == 0 {
            low
        } else {
            low | word(i + 1).unwrap_or(0) << (64 - bit)
        }
    };
    let least = exp.checked_neg()?.checked_sub(64 * N as i64)?;
    if n.bit_length() as i64 > least.checked_add(64 * N as i64 + 64)? {
        return None;
    }
    let words = std::array::from_fn(|i| bits(least + 64 * i as i64));
    Some((bits(least + 64 * N as i64), words))
}

/// The words that `|n|` takes.
fn size(n: &Int) -> usize {
    n.words().len().div_ceil((64 / Word::BITS) as usize).max(1)
}

/// `|n|`, which is not zero, rounded to `prec` bits.
pub fn round(n: &Int, prec: u64, cut: Cut) -> Option<Odd> {
    if size(n) < LITTLE {
        return Some(Words::<LITTLE>::of(n, LITTLE - 1)?.round(prec, cut, false));
    }
    if size(n) < MIDDLE {
        return Some(Words::<MIDDLE>::of(n, MIDDLE - 1)?.round(prec, cut, false));
    }
    Some(Words::<ROOM>::of(n, ROOM - 1)?.round(prec, cut, false))
}

/// `|a*b|`, which is not zero, rounded to `prec` bits.
pub fn mul_round(a: &Int, b: &Int, prec: u64, cut: Cut) -> Option<Odd> {
    if size(a) + size(b) < LITTLE {
        return mul_in::<LITTLE>(a, b, prec, cut);
    }
    if size(a) + size(b) < MIDDLE {
        return mul_in::<MIDDLE>(a, b, prec, cut);
    }
    mul_in::<ROOM>(a, b, prec, cut)
}

fn mul_in<const R: usize>(a: &Int, b: &Int, prec: u64, cut: Cut) -> Option<Odd> {
    let product = Words::<R>::product(a, b)?;
    Some(product.round(prec, cut, false))
}

impl<const R: usize> Words<R> {
    /// `|a*b|`, for which there must be room.
    #[inline(always)]
    fn product(a: &Int, b: &Int) -> Option<Words<R>> {
        let (a, b) = (Words::<R>::of(a, MOST)?, Words::<R>::of(b, MOST)?);
        let mut out = Words::<R>::ZERO;
        for (i, x) in a.own().iter().enumerate() {
            let mut carry = 0;
            for (o, y) in out.words[i..].iter_mut().zip(b.own()) {
                let v = u128::from(*x) * u128::from(*y) + u128::from(*o) + carry;
                *o = v as u64;
                carry = v >> 64;
            }
            out.words[i + b.len] = carry as u64;
        }
        Some(out.trim(a.len + b.len))
    }
}

/// `|a|*2**n + |b|*2**m`, or their difference, rounded to `prec` bits: how
/// to round it is asked for with whether the difference is negative. The
/// difference 0 is `Ok(None)`.
#[allow(clippy::result_unit_err)]
pub fn add_round(
    a: (&Int, u64),
    b: (&Int, u64),
    subtract: bool,
    prec: u64,
    cut: impl FnOnce(bool) -> Cut,
) -> Result<Option<(bool, Odd)>, ()> {
    let words = |(x, n): (&Int, u64)| (n / 64).saturating_add(size(x) as u64 + 2);
    let most = words(a).max(words(b));
    if most <= LITTLE as u64 {
        return add_in::<LITTLE>(a, b, subtract, prec, cut);
    }
    if most <= FEW as u64 {
        return add_in::<FEW>(a, b, subtract, prec, cut);
    }
    if most <= MIDDLE as u64 {
        return add_in::<MIDDLE>(a, b, subtract, prec, cut);
    }
    add_in::<ROOM>(a, b, subtract, prec, cut)
}

fn add_in<const R: usize>(
    (a, n): (&Int, u64),
    (b, m): (&Int, u64),
    subtract: bool,
    prec: u64,
    cut: impl FnOnce(bool) -> Cut,
) -> Result<Option<(bool, Odd)>, ()> {
    let shifted = |x: &Int, n: u64| Words::<R>::of(x, MOST).and_then(|x| x.shl(n));
    let (a, b) = (shifted(a, n).ok_or(())?, shifted(b, m).ok_or(())?);
    add_words(&a, &b, subtract, prec, cut)
}

/// `|a*b|*2**n + |c*d|*2**m`, or their difference: [`add_round`] of two
/// products.
#[allow(clippy::result_unit_err)]
pub fn dot_round(
    a: (&Int, &Int, u64),
    b: (&Int, &Int, u64),
    subtract: bool,
    prec: u64,
    cut: impl FnOnce(bool) -> Cut,
) -> Result<Option<(bool, Odd)>, ()> {
    let words =
        |(x, y, n): (&Int, &Int, u64)| (n / 64).saturating_add((size(x) + size(y)) as u64 + 2);
    let most = words(a).max(words(b));
    if most <= LITTLE as u64 {
        return dot_in::<LITTLE>(a, b, subtract, prec, cut);
    }
    if most <= FEW as u64 {
        return dot_in::<FEW>(a, b, subtract, prec, cut);
    }
    if most <= MIDDLE as u64 {
        return dot_in::<MIDDLE>(a, b, subtract, prec, cut);
    }
    if most <= ROOM as u64 {
        return dot_in::<ROOM>(a, b, subtract, prec, cut);
    }
    Err(())
}

fn dot_in<const R: usize>(
    (a, b, n): (&Int, &Int, u64),
    (c, d, m): (&Int, &Int, u64),
    subtract: bool,
    prec: u64,
    cut: impl FnOnce(bool) -> Cut,
) -> Result<Option<(bool, Odd)>, ()> {
    let shifted = |x: &Int, y: &Int, n: u64| {
        let product = Words::<R>::product(x, y)?;
        if n == 0 {
            Some(product)
        } else {
            product.shl(n)
        }
    };
    let (a, b) = (shifted(a, b, n).ok_or(())?, shifted(c, d, m).ok_or(())?);
    add_words(&a, &b, subtract, prec, cut)
}

fn add_words<const R: usize>(
    a: &Words<R>,
    b: &Words<R>,
    subtract: bool,
    prec: u64,
    cut: impl FnOnce(bool) -> Cut,
) -> Result<Option<(bool, Odd)>, ()> {
    let most = a.len.max(b.len) + 1;
    if most > R {
        return Err(());
    }
    let smaller = (a.len, a.own().iter().rev().cmp(b.own().iter().rev()));
    let negative = subtract && (smaller.0 < b.len || smaller.0 == b.len && smaller.1.is_lt());
    let (a, b) = if negative { (b, a) } else { (a, b) };
    let mut out = Words::<R>::ZERO;
    let mut carry = false;
    for i in 0..most {
        let (x, y) = (a.words[i], b.words[i]);
        let (v, c, d);
        if subtract {
            let (w, first) = x.overflowing_sub(y);
            (v, d) = w.overflowing_sub(u64::from(carry));
            c = first;
        } else {
            let (w, first) = x.overflowing_add(y);
            (v, d) = w.overflowing_add(u64::from(carry));
            c = first;
        }
        out.words[i] = v;
        carry = c || d;
    }
    let out = out.trim(most);
    if out.len == 0 {
        return Ok(None);
    }
    Ok(Some((negative, out.round(prec, cut(negative), false))))
}

/// `|a|/|b|`, neither zero, rounded to `prec` bits, with the exponent.
pub fn div_round(a: &Int, b: &Int, prec: u64, cut: Cut) -> Option<Odd> {
    let most = (prec / 64)
        .saturating_add(size(b) as u64 + 1)
        .max(size(a) as u64);
    if most + 3 <= LITTLE as u64 {
        return div_in::<LITTLE>(a, b, prec, cut);
    }
    if most + 3 <= FEW as u64 {
        return div_in::<FEW>(a, b, prec, cut);
    }
    if most + 3 <= MIDDLE as u64 {
        return div_in::<MIDDLE>(a, b, prec, cut);
    }
    div_in::<ROOM>(a, b, prec, cut)
}

fn div_in<const R: usize>(a: &Int, b: &Int, prec: u64, cut: Cut) -> Option<Odd> {
    let (a, b) = (Words::<R>::of(a, MOST)?, Words::<R>::of(b, MOST)?);
    // (enough bits to round, and one word at least)
    let extra = (prec + b.bits() + 2).saturating_sub(a.bits());
    // the divisor's first bit is set
    let norm = u64::from(b.words[b.len - 1].leading_zeros());
    let mut rest = a.shl(extra + norm)?;
    let b = b.shl(norm)?;
    let (own, m) = (b.own(), b.len);
    let mut quotient = Words::<R>::ZERO;
    if rest.len < m {
        return None;
    }
    if rest.len + 1 > R {
        return None;
    }
    // Knuth's algorithm D
    let top = u128::from(own[m - 1]);
    let next = if m > 1 { u128::from(own[m - 2]) } else { 0 };
    let steps = rest.len - m + 1;
    for j in (0..steps).rev() {
        let high = u128::from(rest.words[j + m]) << 64 | u128::from(rest.words[j + m - 1]);
        let below = if m > 1 {
            u128::from(rest.words[j + m - 2])
        } else {
            0
        };
        let (mut q, mut r) = (high / top, high % top);
        while q >> 64 != 0 || q * next > (r << 64 | below) {
            q -= 1;
            r += top;
            if r >> 64 != 0 {
                break;
            }
        }
        // rest -= q*b
        let (mut carry, mut borrow) = (0u128, false);
        for (w, y) in rest.words[j..=j + m].iter_mut().zip(own.iter().chain([&0])) {
            let p = q * u128::from(*y) + carry;
            carry = p >> 64;
            let (v, c) = w.overflowing_sub(p as u64);
            let (v, d) = v.overflowing_sub(u64::from(borrow));
            *w = v;
            borrow = c || d;
        }
        if borrow {
            q -= 1;
            let mut carry = false;
            for (w, y) in rest.words[j..=j + m].iter_mut().zip(own.iter().chain([&0])) {
                let (v, c) = w.overflowing_add(*y);
                let (v, d) = v.overflowing_add(u64::from(carry));
                *w = v;
                carry = c || d;
            }
        }
        quotient.words[j] = q as u64;
    }
    let more = rest.words[..m].iter().any(|w| *w != 0);
    let mut odd = quotient.trim(steps).round(prec, cut, more);
    odd.exp -= extra as i64;
    Some(odd)
}

impl Int {
    /// The words of the magnitude, the lowest first; none for an `i64`.
    fn words(&self) -> &[Word] {
        self.as_big().map_or(&[], |b: &IBig| b.as_sign_words().1)
    }
}

/// The words of `|n|`, the lowest first.
pub(crate) fn put_words(n: &Int, out: &mut Vec<u64>) {
    out.clear();
    if let Some(v) = n.as_i64() {
        if v != 0 {
            out.push(v.unsigned_abs());
        }
        return;
    }
    let per = (64 / Word::BITS) as usize;
    let word = |w: &[Word]| {
        let bits = |(i, w): (usize, &Word)| (u128::from(*w) as u64) << (i * Word::BITS as usize);
        w.iter().enumerate().map(bits).fold(0, |a, b| a | b)
    };
    out.extend(n.words().chunks(per).map(word));
}

/// The sum of `(a*b) >> shift`, or `(-a*b) >> shift` with `true`: each product
/// is rounded down on its own, as Python does.
///
/// Memory is needed for the whole sum once, not for each product, and most of
/// the words that the shift drops are never worked out.
pub fn sum_mul_shr<'a>(pairs: impl Iterator<Item = (&'a Int, &'a Int, bool)>, shift: u64) -> Int {
    let (whole, bits) = ((shift / 64) as usize, shift % 64);
    let (mut x, mut y, mut product) = (vec![], vec![], vec![]);
    // (two's complement)
    let mut sum = vec![0u64; 2];
    for (a, b, negate) in pairs {
        if a.is_zero() || b.is_zero() {
            continue;
        }
        let negative = a.is_negative() != b.is_negative();
        let negative = negative != negate;
        put_words(a, &mut x);
        put_words(b, &mut y);
        // Without the columns below `from` the product is too small by less
        // than `x.len()` in the word `from + 1`.
        let mut from = whole.saturating_sub(2);
        loop {
            product_from(&x, &y, from, &mut product);
            let sure = from == 0 || {
                let guard = product.get(from + 1).copied().unwrap_or(0);
                guard != 0 && guard < u64::MAX - x.len() as u64
            };
            if sure {
                break;
            }
            from = 0;
        }
        let lost = product[..whole.min(product.len())].iter().any(|w| *w != 0)
            || product
                .get(whole)
                .is_some_and(|w| w & ((1 << bits) - 1) != 0);
        let kept = product.get(whole..).unwrap_or(&[]);
        if sum.len() < kept.len() + 2 {
            let sign = if sum[sum.len() - 1] >> 63 == 1 {
                u64::MAX
            } else {
                0
            };
            sum.resize(kept.len() + 2, sign);
        }
        // (`-q` is `!q + 1`, and what was lost takes one more)
        let flip = if negative { u64::MAX } else { 0 };
        let mut carry = negative && !lost;
        for (i, s) in sum.iter_mut().enumerate() {
            let low = kept.get(i).copied().unwrap_or(0);
            let high = kept.get(i + 1).copied().unwrap_or(0);
            let word = (((u128::from(high) << 64 | u128::from(low)) >> bits) as u64) ^ flip;
            let (v, c) = s.overflowing_add(word);
            let (v, d) = v.overflowing_add(u64::from(carry));
            (*s, carry) = (v, c || d);
        }
        // (one spare word is enough for 2**63 products of the same length)
    }
    let negative = sum[sum.len() - 1] >> 63 == 1;
    if negative {
        let mut carry = true;
        for s in &mut sum {
            (*s, carry) = (!*s).overflowing_add(u64::from(carry));
        }
    }
    let len = sum.iter().rposition(|w| *w != 0).map_or(0, |i| i + 1);
    let per = (64 / Word::BITS) as usize;
    let words = (sum[..len].iter())
        .flat_map(|w| (0..per).map(move |i| (w >> ((i * Word::BITS as usize) % 64)) as Word))
        .collect::<Vec<Word>>();
    let n = Int::from_ubig(UBig::from_words(&words));
    if negative { -n } else { n }
}

/// The product of two magnitudes, of which the words below `from` are 0 and
/// the partial products that belong there are left out.
fn product_from(x: &[u64], y: &[u64], from: usize, out: &mut Vec<u64>) {
    out.clear();
    out.resize(x.len() + y.len(), 0);
    for (i, a) in x.iter().enumerate() {
        let start = from.saturating_sub(i);
        if start >= y.len() {
            continue;
        }
        let mut carry = 0;
        for (o, b) in out[i + start..].iter_mut().zip(&y[start..]) {
            let v = u128::from(*a) * u128::from(*b) + u128::from(*o) + carry;
            *o = v as u64;
            carry = v >> 64;
        }
        out[i + y.len()] = carry as u64;
    }
}

/// A signed fixed-point number of `N` words on the stack, for sums of series.
/// The operations round as Python's `>>` and `//` do, down; they give `None`
/// if the result has no room.
#[derive(Clone, Copy, Debug)]
pub struct Fixed<const N: usize> {
    /// (never of zero)
    negative: bool,
    words: [u64; N],
}

impl<const N: usize> Fixed<N> {
    pub fn of(n: &Int) -> Option<Fixed<N>> {
        let own = Words::<MOST>::of(n, N)?;
        let mut words = [0; N];
        words.copy_from_slice(&own.words[..N]);
        Some(Fixed {
            negative: n.is_negative(),
            words,
        })
    }

    pub fn int(&self) -> Int {
        let Some(last) = self.words.iter().rposition(|w| *w != 0) else {
            return Int::ZERO;
        };
        let n = from_words::<N>(&self.words[..=last]);
        if self.negative { -n } else { n }
    }

    pub fn is_zero(&self) -> bool {
        self.words.iter().all(|w| *w == 0)
    }

    pub fn negated(mut self) -> Fixed<N> {
        self.negative = !self.negative && !self.is_zero();
        self
    }

    pub fn add(&self, rhs: &Fixed<N>) -> Option<Fixed<N>> {
        let mut words = [0; N];
        if self.negative == rhs.negative {
            let mut carry = false;
            for (o, (a, b)) in words.iter_mut().zip(self.words.iter().zip(&rhs.words)) {
                let (sum, c1) = a.overflowing_add(*b);
                let (sum, c2) = sum.overflowing_add(u64::from(carry));
                (*o, carry) = (sum, c1 || c2);
            }
            return (!carry).then_some(Fixed {
                negative: self.negative,
                words,
            });
        }
        let less = self.words.iter().rev().lt(rhs.words.iter().rev());
        let (large, small) = if less { (rhs, self) } else { (self, rhs) };
        let mut borrow = false;
        for (o, (a, b)) in words.iter_mut().zip(large.words.iter().zip(&small.words)) {
            let (rest, b1) = a.overflowing_sub(*b);
            let (rest, b2) = rest.overflowing_sub(u64::from(borrow));
            (*o, borrow) = (rest, b1 || b2);
        }
        let mut sum = Fixed {
            negative: large.negative,
            words,
        };
        sum.negative &= !sum.is_zero();
        Some(sum)
    }

    /// One more away from zero, for a negative number that lost something.
    fn floored(mut self, rest: bool) -> Option<Fixed<N>> {
        if self.negative && rest {
            for w in &mut self.words {
                let carry;
                (*w, carry) = w.overflowing_add(1);
                if !carry {
                    return Some(self);
                }
            }
            return None;
        }
        self.negative &= !self.is_zero();
        Some(self)
    }

    /// `(self * rhs) >> n`.
    pub fn mul_shr(&self, rhs: &Fixed<N>, n: u64) -> Option<Fixed<N>> {
        const { assert!(N <= MOST) };
        // (the terms of a series become short)
        let len = rhs.words.iter().rposition(|w| *w != 0).map_or(0, |i| i + 1);
        let mut product = [0u64; 2 * MOST];
        for (i, a) in self.words.iter().enumerate() {
            if *a == 0 {
                continue;
            }
            let mut carry = 0;
            for (o, b) in product[i..i + len].iter_mut().zip(&rhs.words[..len]) {
                let wide = u128::from(*a) * u128::from(*b) + u128::from(*o) + u128::from(carry);
                (*o, carry) = (wide as u64, (wide >> 64) as u64);
            }
            product[i + len] = carry;
        }
        let (by, bit) = (usize::try_from(n / 64).ok()?, n % 64);
        if by >= 2 * N {
            return None;
        }
        let word = |i: usize| match product[..2 * N].get(i + by) {
            None => 0,
            Some(low) => {
                let high = product[..2 * N].get(i + by + 1).copied().unwrap_or(0);
                ((u128::from(high) << 64 | u128::from(*low)) >> bit) as u64
            }
        };
        if (N..2 * N).any(|i| word(i) != 0) {
            return None;
        }
        let rest = product[..by].iter().any(|w| *w != 0) || product[by] & ((1 << bit) - 1) != 0;
        Fixed {
            negative: self.negative != rhs.negative,
            words: std::array::from_fn(word),
        }
        .floored(rest)
    }

    /// The magnitude in machine floats.
    pub fn size(&self) -> f64 {
        let words = self.words.iter().rev();
        words.fold(0.0, |size, w| size * 2f64.powi(64) + *w as f64)
    }

    /// Compares the magnitudes.
    pub fn cmp_abs(&self, rhs: &Fixed<N>) -> Ordering {
        self.words.iter().rev().cmp(rhs.words.iter().rev())
    }

    pub fn times(&self, k: i64) -> Option<Fixed<N>> {
        let mut carry = 0;
        let words = self.words.map(|w| {
            let wide = u128::from(w) * u128::from(k.unsigned_abs()) + u128::from(carry);
            carry = (wide >> 64) as u64;
            wide as u64
        });
        let mut product = Fixed {
            negative: self.negative != (k < 0),
            words,
        };
        product.negative &= !product.is_zero();
        (carry == 0).then_some(product)
    }

    /// `floor(self/rhs + 1/2)` for a `rhs` that is not zero.
    pub fn nearest_quotient(&self, rhs: &Fixed<N>) -> Option<i64> {
        let size = self.size() / rhs.size();
        if size.is_nan() || size >= 2f64.powi(50) {
            return None;
        }
        // the quotient is `up // twice`, and `twice` is positive
        let sign = if rhs.negative { -1 } else { 1 };
        let twice = rhs.times(2 * sign)?;
        let up = self.times(2 * sign)?.add(&rhs.times(sign)?)?;
        let same = self.negative == rhs.negative;
        let mut q = (if same { size } else { -size } + 0.5).floor() as i64;
        // (the guess is wrong by one at most)
        for _ in 0..3 {
            let rest = up.add(&twice.times(-q)?)?;
            if rest.negative {
                q -= 1;
            } else if rest.cmp_abs(&twice).is_ge() {
                q += 1;
            } else {
                return Some(q);
            }
        }
        None
    }

    /// `(a*b + c*d) >> n`.
    pub fn sum_shr(
        (a, b): (&Fixed<N>, &Fixed<N>),
        (c, d): (&Fixed<N>, &Fixed<N>),
        n: u64,
    ) -> Option<Fixed<N>> {
        const { assert!(2 * N <= LITTLE) };
        // (one word more, for the carry of the sum)
        let product = |a: &Fixed<N>, b: &Fixed<N>| {
            let mut words = [0u64; LITTLE + 1];
            for (i, x) in a.words.iter().enumerate() {
                let mut carry = 0;
                for (o, y) in words[i..i + N].iter_mut().zip(&b.words) {
                    let wide = u128::from(*x) * u128::from(*y) + u128::from(*o) + carry;
                    (*o, carry) = (wide as u64, wide >> 64);
                }
                words[i + N] = carry as u64;
            }
            Fixed {
                negative: a.negative != b.negative,
                words,
            }
        };
        let sum = product(a, b).add(&product(c, d))?;
        let (by, bit) = (usize::try_from(n / 64).ok()?, n % 64);
        let word = |i: usize| sum.words.get(i).copied().unwrap_or(0);
        let part = |i: usize| {
            ((u128::from(word(i + by + 1)) << 64 | u128::from(word(i + by))) >> bit) as u64
        };
        if (N..=LITTLE).any(|i| part(i) != 0) {
            return None;
        }
        let rest = (0..by).any(|i| word(i) != 0) || word(by) & ((1 << bit) - 1) != 0;
        Fixed {
            negative: sum.negative,
            words: std::array::from_fn(part),
        }
        .floored(rest)
    }

    /// `self // k` for `k > 0`.
    pub fn div_floor(mut self, k: u64) -> Option<Fixed<N>> {
        let mut rest = 0;
        for w in self.words.iter_mut().rev().skip_while(|w| **w == 0) {
            if let (0, Ok(low), Ok(k)) = (rest >> 32, u32::try_from(*w >> 32), u32::try_from(k)) {
                // two divisions of 64 bits are cheaper than one of 128
                let (k, high) = (u64::from(k), rest << 32 | u64::from(low));
                let low = (high % k) << 32 | (*w & 0xffff_ffff);
                (*w, rest) = (((high / k) << 32) | (low / k), low % k);
                continue;
            }
            let wide = u128::from(rest) << 64 | u128::from(*w);
            *w = (wide / u128::from(k)) as u64;
            rest = (wide % u128::from(k)) as u64;
        }
        self.floored(rest != 0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn random(state: &mut u64, bits: u64) -> Int {
        let mut n = Int::ZERO;
        let mut left = bits;
        while left > 0 {
            *state = state
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            let now = left.min(32);
            // (long runs of the same bit are what goes wrong)
            let word = match *state >> 61 {
                0 => 0,
                1 => u64::from(u32::MAX),
                _ => *state >> 32,
            };
            n = (&n << now) + Int::from((word & ((1 << now) - 1)) as i64);
            left -= now;
        }
        if n.is_zero() { Int::ONE } else { n }
    }

    /// `n*2**exp` rounded, with [`Int`]s; `more` as for [`Words::round`].
    fn slowly(n: &Int, prec: u64, cut: Cut, more: bool) -> Odd {
        let bits = n.bit_length();
        let drop = if prec == 0 {
            0
        } else {
            bits.saturating_sub(prec)
        };
        let mut man = n >> drop;
        let lost = n - &(&man << drop);
        let twice = &(&lost << 1) + &Int::from(i64::from(more));
        let half = &Int::ONE << drop;
        let up = match cut {
            Cut::Down => false,
            Cut::Up => !twice.is_zero(),
            Cut::Nearest => twice > half || twice == half && man.is_odd(),
        };
        if up && drop > 0 {
            man = &man + 1;
        }
        let zeros = man.trailing_zeros().expect("not zero");
        let man = &man >> zeros;
        Odd {
            bits: man.bit_length() as i64,
            man,
            exp: (drop + zeros) as i64,
        }
    }

    /// Also where a word of a large number has 32 bits.
    #[test]
    fn fractions_in_fixed_point() {
        let mut state = 5;
        for bits in 0..400 {
            let n = random(&mut state, bits);
            for exp in [-420, -340, -256, -200, -65, -64, -33] {
                let (whole, words) = match fraction::<4>(&n, exp) {
                    Some(v) => v,
                    None => {
                        assert!(n.bit_length() as i64 > 64 - exp);
                        continue;
                    }
                };
                let mut got = Int::from(whole);
                for w in words.iter().rev() {
                    got = &(&got << 64) + &Int::from(*w);
                }
                let up = &n << 256;
                assert_eq!(got, &up >> (-exp) as u64, "{n} {exp}");
            }
        }
    }

    #[test]
    fn same_as_int() {
        let mut state = 3;
        let mut size = 7u64;
        for i in 0..60_000 {
            size = (size * 131 + 17) % 1024;
            // (for `ROOM`, `MIDDLE` and `LITTLE`)
            let most = [1024, 500, 230][i as usize % 3];
            let a = random(&mut state, size % most + 1);
            let b = random(&mut state, (size * 7 + i) % most + 1);
            let prec = match i % 5 {
                0 => 0,
                1 => 53,
                _ => (size * 13 + i) % 700 + 1,
            };
            let cut = [Cut::Down, Cut::Up, Cut::Nearest][(i / 5 % 3) as usize];
            assert_eq!(round(&a, prec, cut), Some(slowly(&a, prec, cut, false)));
            assert_eq!(
                mul_round(&a, &b, prec, cut),
                Some(slowly(&(&a * &b), prec, cut, false)),
                "{a} * {b} to {prec} {cut:?}"
            );
            let (n, m) = if i % 2 == 0 {
                (size % 300, 0)
            } else {
                (0, size % 90)
            };
            let (x, y) = (&a << n, &b << m);
            for subtract in [false, true] {
                let v = if subtract { &x - &y } else { &x + &y };
                let own = add_round((&a, n), (&b, m), subtract, prec, |_| cut);
                let expected =
                    (!v.is_zero()).then(|| (v.is_negative(), slowly(&v.abs(), prec, cut, false)));
                assert_eq!(own, Ok(expected), "{x} {y} {subtract} to {prec} {cut:?}");
            }
            let (c, d) = (
                random(&mut state, size % 190 + 1),
                random(&mut state, i % most + 1),
            );
            let (x, y) = (&(&a * &b) << n, &(&c * &d) << m);
            for subtract in [false, true] {
                let v = if subtract { &x - &y } else { &x + &y };
                let own = dot_round((&a, &b, n), (&c, &d, m), subtract, prec, |_| cut);
                let expected =
                    (!v.is_zero()).then(|| (v.is_negative(), slowly(&v.abs(), prec, cut, false)));
                // (the largest have no room)
                assert!(own.is_ok() || a.bit_length() + b.bit_length() + n > 1000);
                if own.is_ok() {
                    assert_eq!(
                        own,
                        Ok(expected),
                        "{a} {b} {c} {d} {subtract} to {prec} {cut:?}"
                    );
                }
            }
            if prec > 0 {
                let extra = (prec + b.bit_length() + 2).saturating_sub(a.bit_length());
                let (q, r) = (&a << extra).div_mod(&b).unwrap();
                let mut expected = slowly(&q, prec, cut, !r.is_zero());
                expected.exp -= extra as i64;
                let own = div_round(&a, &b, prec, cut);
                assert!(own.is_some() || prec + b.bit_length() > 1000, "{prec}");
                if let Some(own) = own {
                    assert_eq!(own, expected, "{a} / {b} to {prec} {cut:?}");
                }
            }
        }
    }

    #[test]
    fn sums_of_shifted_products() {
        let mut state = 11;
        for i in 0..4_000u64 {
            let (most, shift) = ([90, 700, 2500][i as usize % 3], (i * 37) % 1500);
            let mut number = |k: u64| {
                let n = random(&mut state, (i * 131 + k * 53) % most + 1);
                // (also products that end in many zeros)
                let n = if (i + k).is_multiple_of(7) {
                    n << (shift / 2 + 3)
                } else {
                    n
                };
                if (i ^ k).is_multiple_of(3) { -n } else { n }
            };
            let numbers: Vec<_> = (0..i % 9).map(|k| (number(k), number(k + 20))).collect();
            let sign = |k: usize| k % 2 == 1;
            let expected = numbers
                .iter()
                .enumerate()
                .fold(Int::ZERO, |s, (k, (a, b))| {
                    let p = if sign(k) { -&(a * b) } else { a * b };
                    s + &(&p >> shift)
                });
            let pairs = numbers
                .iter()
                .enumerate()
                .map(|(k, (a, b))| (a, b, sign(k)));
            assert_eq!(sum_mul_shr(pairs, shift), expected, "{numbers:?} {shift}");
        }
    }

    fn fixed<const N: usize>(numbers: &[Int]) {
        let (max, mut checked) = (Int::ONE << (64 * N as u64), 0);
        let same = |x: Option<Fixed<N>>, y: Int| match x {
            Some(x) => {
                assert_eq!(x.int(), y);
                assert!(!(x.is_zero() && x.negative));
            }
            None => assert!(y.abs() >= max || y.is_negative(), "{y}"),
        };
        for a in numbers {
            let Some(x) = Fixed::<N>::of(a) else {
                assert!(a.abs() >= max);
                continue;
            };
            assert_eq!(x.int(), *a);
            assert_eq!(x.negated().int(), -a);
            for k in [1u64, 2, 3, 90, 7 << 40, u64::MAX] {
                same(x.div_floor(k), a.floor_div(&Int::from(k)).unwrap());
            }
            for b in numbers {
                let Some(y) = Fixed::<N>::of(b) else { continue };
                same(x.add(&y), a + b);
                assert_eq!(x.cmp_abs(&y), a.abs().cmp(&b.abs()));
                if let Some(q) = (!y.is_zero()).then(|| x.nearest_quotient(&y)).flatten() {
                    let twice = b * &Int::from(2);
                    let up = a * &Int::from(2) + b;
                    assert_eq!(Int::from(q), up.floor_div(&twice).unwrap(), "{a} {b}");
                }
                for n in [1, 63, 64, 64 * N as u64 - 5] {
                    let z = x.mul_shr(&y, n);
                    checked += usize::from(z.is_some());
                    same(z, (a * b) >> n);
                }
            }
        }
        assert!(checked > 1000);
    }

    #[test]
    fn fixed_point() {
        let mut numbers = vec![Int::ZERO];
        for n in [
            0u64, 1, 31, 62, 63, 64, 65, 100, 127, 128, 200, 255, 256, 300, 511,
        ] {
            for more in [0i64, 1, -1, 12345] {
                let v = (Int::ONE << n) + Int::from(more);
                let w = &v * &Int::from(0x1234_5678_9abc_def1_i64);
                numbers.extend([-&v, v, -&w, w]);
            }
        }
        fixed::<2>(&numbers);
        fixed::<4>(&numbers);
        fixed::<8>(&numbers);
        sums::<2>(&numbers);
        sums::<3>(&numbers);
        sums::<4>(&numbers);
    }

    fn sums<const N: usize>(numbers: &[Int]) {
        let numbers = numbers.iter().filter_map(|n| Some((n, Fixed::<N>::of(n)?)));
        let numbers = numbers.collect::<Vec<_>>();
        let mut checked = 0;
        for (i, (a, x)) in numbers.iter().enumerate() {
            assert!((x.size() / a.abs().to_f64().unwrap() - 1.0).abs() < 1e-15 || a.is_zero());
            for k in [0, 1, -1, 5, -77, i64::MAX, i64::MIN] {
                match x.times(k) {
                    Some(v) => assert_eq!(v.int(), *a * &Int::from(k)),
                    None => assert!((*a * &Int::from(k)).bit_length() > 64 * N as u64),
                }
            }
            for (j, (b, y)) in numbers.iter().enumerate() {
                let ((c, z), (d, w)) = (
                    &numbers[(i * 7 + j) % numbers.len()],
                    &numbers[(i + j * 5) % numbers.len()],
                );
                for n in [1, 64, 113, 163] {
                    let exact = (*a * *b + *c * *d) >> n;
                    match Fixed::sum_shr((x, y), (z, w), n) {
                        Some(v) => {
                            checked += 1;
                            assert_eq!(v.int(), exact, "{a}*{b} + {c}*{d} >> {n}");
                        }
                        None => assert!(exact.bit_length() >= 64 * N as u64),
                    }
                }
            }
        }
        assert!(checked > 1000);
    }
}
