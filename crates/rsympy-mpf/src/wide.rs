//! Integers of up to 255 bits for loops over fixed-point numbers, without
//! memory from the heap.

use rsympy_num::Int;

/// A number of 256 bits in two's complement, least significant word first.
/// Sums may not leave that range: whoever computes with them keeps
/// [`Wide::bits`] small.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Wide([u64; 4]);

impl Wide {
    pub(crate) const ZERO: Wide = Wide([0; 4]);

    pub(crate) fn from_int(x: &Int) -> Option<Wide> {
        if x.bit_length() > 254 {
            return None;
        }
        let size = x.abs();
        let mut words = [0; 4];
        for (i, w) in words.iter_mut().enumerate() {
            let part = &size >> (64 * i as u64);
            let above = &(&part >> 64) << 64;
            *w = (&part - &above).as_u64()?;
        }
        let w = Wide(words);
        Some(if x.is_negative() { w.neg() } else { w })
    }

    pub(crate) fn to_int(self) -> Int {
        let size = self.abs().0;
        let x = size
            .iter()
            .rev()
            .fold(Int::ZERO, |x, w| (x << 64) + Int::from(*w));
        if self.is_negative() { -x } else { x }
    }

    pub(crate) fn is_zero(self) -> bool {
        self.0 == [0; 4]
    }

    pub(crate) fn is_negative(self) -> bool {
        self.0[3] >> 63 == 1
    }

    /// The bits of the absolute value.
    pub(crate) fn bits(self) -> u32 {
        let size = self.abs().0;
        match size.iter().rposition(|w| *w != 0) {
            None => 0,
            Some(i) => 64 * (i as u32 + 1) - size[i].leading_zeros(),
        }
    }

    pub(crate) fn add(self, o: Wide) -> Wide {
        let (mut out, mut carry) = ([0; 4], false);
        for (i, w) in out.iter_mut().enumerate() {
            (*w, carry) = self.0[i].carrying_add(o.0[i], carry);
        }
        Wide(out)
    }

    pub(crate) fn sub(self, o: Wide) -> Wide {
        let (mut out, mut borrow) = ([0; 4], false);
        for (i, w) in out.iter_mut().enumerate() {
            (*w, borrow) = self.0[i].borrowing_sub(o.0[i], borrow);
        }
        Wide(out)
    }

    pub(crate) fn neg(self) -> Wide {
        Wide::ZERO.sub(self)
    }

    pub(crate) fn abs(self) -> Wide {
        if self.is_negative() { self.neg() } else { self }
    }

    pub(crate) fn lt(self, o: Wide) -> bool {
        self.sub(o).is_negative()
    }

    /// `self*t`, for a `self` of at most 190 bits.
    pub(crate) fn times(self, t: i64) -> Wide {
        let (size, t_size) = (self.abs().0, t.unsigned_abs());
        let (mut out, mut carry) = ([0; 4], 0);
        for i in 0..4 {
            (out[i], carry) = size[i].carrying_mul(t_size, carry);
        }
        let w = Wide(out);
        if self.is_negative() != (t < 0) {
            w.neg()
        } else {
            w
        }
    }

    /// The nearest double, or one of its neighbours.
    pub(crate) fn to_f64(self) -> f64 {
        let size = self.abs().0;
        let x = size
            .iter()
            .rev()
            .fold(0.0, |x, w| x * 2f64.powi(64) + *w as f64);
        if self.is_negative() { -x } else { x }
    }
}

/// `(a*b + c*d) >> prec`, for numbers of at most 254 bits whose result has
/// at most 255.
pub(crate) fn dot_shr(a: Wide, b: Wide, c: Wide, d: Wide, prec: u32) -> Wide {
    let (x, y) = (product(a, b), product(c, d));
    let (mut sum, mut carry) = ([0; 8], false);
    for i in 0..8 {
        (sum[i], carry) = x[i].carrying_add(y[i], carry);
    }
    let (words, bits) = ((prec / 64) as usize, prec % 64);
    let fill = if sum[7] >> 63 == 1 { u64::MAX } else { 0 };
    let at = |i: usize| sum.get(i).copied().unwrap_or(fill);
    Wide(std::array::from_fn(|i| {
        let low = at(i + words) >> bits;
        match bits {
            0 => low,
            _ => low | at(i + words + 1) << (64 - bits),
        }
    }))
}

/// `a*b` in two's complement of 512 bits.
fn product(a: Wide, b: Wide) -> [u64; 8] {
    let (x, y) = (a.abs().0, b.abs().0);
    let mut out = [0; 8];
    for i in 0..4 {
        let mut carry = 0;
        for j in 0..4 {
            (out[i + j], carry) = x[i].carrying_mul_add(y[j], out[i + j], carry);
        }
        out[i + 4] = carry;
    }
    if a.is_negative() != b.is_negative() {
        let mut carry = true;
        for w in &mut out {
            (*w, carry) = (!*w).overflowing_add(u64::from(carry));
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Numbers of all sizes up to `bits` bits.
    fn numbers(bits: u64) -> Vec<Int> {
        let mut seed = 7_u64;
        let mut next = || {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            seed >> 7
        };
        let mut out = vec![Int::ZERO, Int::ONE, Int::NEG_ONE];
        for i in 0..200 {
            let x = (0..5).fold(Int::ZERO, |x, _| (x << 57) + Int::from(next()));
            let size = x.bit_length();
            let x = &x >> size.saturating_sub(1 + next() % bits);
            out.push(if i % 2 == 0 { x } else { -x });
        }
        out
    }

    #[test]
    fn same_as_int() {
        let wide = |x: &Int| Wide::from_int(x).expect("fits");
        let all = numbers(250);
        for (i, a) in all.iter().enumerate() {
            let (wa, b) = (wide(a), &all[(i * 7 + 3) % all.len()]);
            let wb = wide(b);
            assert_eq!(wa.to_int(), *a);
            assert_eq!(u64::from(wa.bits()), a.bit_length());
            assert_eq!(wa.add(wb).to_int(), a + b);
            assert_eq!(wa.sub(wb).to_int(), a - b);
            assert_eq!(wa.lt(wb), a < b);
            assert_eq!(wa.is_zero(), a.is_zero());
            let f = a.to_f64().expect("not too large");
            assert!((wa.to_f64() - f).abs() <= f.abs() * 1e-15);
        }
        let all = numbers(190);
        for (i, a) in all.iter().enumerate() {
            let at = |k: usize| &all[(i * k + 3) % all.len()];
            let (b, c, d) = (at(7), at(11), at(13));
            for t in [0, 1, -1, 123_456_789, i64::MIN, i64::MAX] {
                assert_eq!(wide(a).times(t).to_int(), a * &Int::from(t));
            }
            for prec in [128, 140, 163, 192] {
                let r = dot_shr(wide(a), wide(b), wide(c), wide(d), prec);
                assert_eq!(r.to_int(), (a * b + c * d) >> u64::from(prec));
            }
        }
    }
}
