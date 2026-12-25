//! Arithmetic on the mantissas of floating-point numbers of up to a thousand
//! bits, without memory from the heap but for the result.
//!
//! What a binary float does with its mantissas is always the same: one
//! product, sum or quotient, rounded to some bits, without the zeros at its
//! end. As [`Int`] operations that is four or five numbers, each with memory
//! of its own. Here all of them but the last stay on the stack. The
//! functions give `None` for numbers that are too long.

use dashu_int::{IBig, UBig, Word};

use crate::int::Int;

/// The most words of an operand.
const MOST: usize = 16;
/// Room for a product, and for a sum of numbers of different size.
const ROOM: usize = 2 * MOST + 4;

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
struct Words {
    words: [u64; ROOM],
    len: usize,
}

impl Words {
    const ZERO: Words = Words {
        words: [0; ROOM],
        len: 0,
    };

    fn of(n: &Int, most: usize) -> Option<Words> {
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
    fn trim(mut self, most: usize) -> Words {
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
    fn shl(&self, n: u64) -> Option<Words> {
        let (by, bit) = (usize::try_from(n / 64).ok()?, n % 64);
        if self.len + by + 1 > ROOM {
            return None;
        }
        let mut out = Words::ZERO;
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
        let mut out = [0; MOST * 2 + 4];
        let len = self.len.saturating_sub(by);
        for (i, o) in out.iter_mut().enumerate().take(len) {
            let high = self.words.get(i + by + 1).copied().unwrap_or(0);
            let wide = u128::from(high) << 64 | u128::from(self.words[i + by]);
            *o = (wide >> bit) as u64;
        }
        out[0] |= 1;
        let len = out.iter().rposition(|w| *w != 0).map_or(0, |i| i + 1);
        let bits = len as i64 * 64 - i64::from(out[len - 1].leading_zeros());
        (from_words(&out[..len]), bits)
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

/// The number with these words, of which the last is not zero.
fn from_words(words: &[u64]) -> Int {
    if let [w] = words {
        return Int::from(*w);
    }
    let per = (64 / Word::BITS) as usize;
    let mut own = [0 as Word; ROOM * 2];
    for (i, o) in own.iter_mut().enumerate().take(words.len() * per) {
        *o = (words[i / per] >> (i % per * Word::BITS as usize)) as Word;
    }
    Int::from_ubig(UBig::from_words(&own[..words.len() * per]))
}

/// `|n|`, which is not zero, rounded to `prec` bits.
pub fn round(n: &Int, prec: u64, cut: Cut) -> Option<Odd> {
    Some(Words::of(n, ROOM - 1)?.round(prec, cut, false))
}

/// `|a*b|`, which is not zero, rounded to `prec` bits.
pub fn mul_round(a: &Int, b: &Int, prec: u64, cut: Cut) -> Option<Odd> {
    let (a, b) = (Words::of(a, MOST)?, Words::of(b, MOST)?);
    let mut out = Words::ZERO;
    for (i, x) in a.own().iter().enumerate() {
        let mut carry = 0;
        for (o, y) in out.words[i..].iter_mut().zip(b.own()) {
            let v = u128::from(*x) * u128::from(*y) + u128::from(*o) + carry;
            *o = v as u64;
            carry = v >> 64;
        }
        out.words[i + b.len] = carry as u64;
    }
    Some(out.trim(a.len + b.len).round(prec, cut, false))
}

/// `|a|*2**n + |b|*2**m`, or their difference, rounded to `prec` bits: how
/// to round it is asked for with whether the difference is negative. The
/// difference 0 is `Ok(None)`.
#[allow(clippy::result_unit_err)]
pub fn add_round(
    (a, n): (&Int, u64),
    (b, m): (&Int, u64),
    subtract: bool,
    prec: u64,
    cut: impl FnOnce(bool) -> Cut,
) -> Result<Option<(bool, Odd)>, ()> {
    let shifted = |x: &Int, n: u64| Words::of(x, MOST).and_then(|x| x.shl(n));
    let (a, b) = (shifted(a, n).ok_or(())?, shifted(b, m).ok_or(())?);
    let most = a.len.max(b.len) + 1;
    if most > ROOM {
        return Err(());
    }
    let smaller = (a.len, a.own().iter().rev().cmp(b.own().iter().rev()));
    let negative = subtract && (smaller.0 < b.len || smaller.0 == b.len && smaller.1.is_lt());
    let (a, b) = if negative { (b, a) } else { (a, b) };
    let mut out = Words::ZERO;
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
    let (a, b) = (Words::of(a, MOST)?, Words::of(b, MOST)?);
    // (enough bits to round, and one word at least)
    let extra = (prec + b.bits() + 2).saturating_sub(a.bits());
    // the divisor's first bit is set
    let norm = u64::from(b.words[b.len - 1].leading_zeros());
    let mut rest = a.shl(extra + norm)?;
    let b = b.shl(norm)?;
    let (own, m) = (b.own(), b.len);
    let mut quotient = Words::ZERO;
    if rest.len < m {
        return None;
    }
    if rest.len + 1 > ROOM {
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

    #[test]
    fn same_as_int() {
        let mut state = 3;
        let mut size = 7u64;
        for i in 0..60_000 {
            size = (size * 131 + 17) % 1024;
            let a = random(&mut state, size + 1);
            let b = random(&mut state, (size * 7 + i) % 1024 + 1);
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
}
