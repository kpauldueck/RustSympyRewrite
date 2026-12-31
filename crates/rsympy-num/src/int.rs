//! Arbitrary-precision integers with Python's semantics.
//!
//! `Int` stores values that fit in an `i64` inline and falls back to
//! `dashu`'s `IBig` otherwise. The representation is canonical (a value that
//! fits in `i64` is never stored as `IBig`), so derived equality and hashing
//! are value equality and hashing.
//!
//! Division follows Python: `//` floors and `%` takes the sign of the
//! divisor. `>>` on negative numbers floors too, as in Python.

use std::borrow::Cow;
use std::cmp::Ordering;
use std::fmt;
use std::ops::{Add, BitAnd, Mul, Neg, Shl, Shr, Sub};
use std::str::FromStr;

use dashu_int::ops::{Abs, BitTest, DivRem, Gcd, SquareRootRem, UnsignedAbs};
use dashu_int::{IBig, Sign, UBig};

#[derive(Clone, PartialEq, Eq, Hash)]
enum Repr {
    Small(i64),
    Big(IBig),
}

/// An arbitrary-precision integer that behaves like Python's `int`.
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct Int(Repr);

/// Raised where Python raises `ZeroDivisionError`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ZeroDivision;

impl fmt::Display for ZeroDivision {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("integer division or modulo by zero")
    }
}

impl std::error::Error for ZeroDivision {}

/// The two halves of [`Int::frexp_abs`].
fn top_of(b: &IBig) -> (f64, u64) {
    let (_, words) = b.as_sign_words();
    let Some((&high, rest)) = words.split_last() else {
        return (0.0, 0);
    };
    // The top 64 bits, the last of them set if any bit below is, and let the
    // hardware round, as CPython does.
    let word = u64::from(dashu_int::Word::BITS);
    let e = words.len() as u64 * word - u64::from(high.leading_zeros());
    let mut top = u128::from(high);
    let mut filled = word - u64::from(high.leading_zeros());
    let mut below = rest;
    while filled <= 64
        && let Some((&next, rest)) = below.split_last()
    {
        (top, filled, below) = ((top << word) | u128::from(next), filled + word, rest);
    }
    let mut sticky = below.iter().any(|w| *w != 0);
    if filled > 64 {
        let extra = filled - 64;
        sticky |= top & ((1 << extra) - 1) != 0;
        (top, filled) = (top >> extra, 64);
    }
    let x = (top as u64 | u64::from(sticky)) as f64 / 2f64.powi(filled as i32);
    if x == 1.0 { (0.5, e + 1) } else { (x, e) }
}

impl Int {
    pub const ZERO: Int = Int(Repr::Small(0));
    pub const ONE: Int = Int(Repr::Small(1));
    pub const NEG_ONE: Int = Int(Repr::Small(-1));

    pub const fn small(v: i64) -> Int {
        Int(Repr::Small(v))
    }

    fn from_ibig(v: IBig) -> Int {
        // (a word can have 32 bits)
        let few = v.as_sign_words().1.len() <= (64 / dashu_int::Word::BITS) as usize;
        let small = few.then(|| i64::try_from(&v).ok()).flatten();
        match small {
            Some(s) => Int(Repr::Small(s)),
            None => {
                crate::limit::made(v.as_sign_words().1.len());
                Int(Repr::Big(v))
            }
        }
    }

    /// Borrows the value as an `IBig`, converting only the inline case.
    fn big(&self) -> Cow<'_, IBig> {
        match &self.0 {
            Repr::Small(s) => Cow::Owned(IBig::from(*s)),
            Repr::Big(b) => Cow::Borrowed(b),
        }
    }

    /// The value, if it does not fit in an `i64`.
    pub(crate) fn as_big(&self) -> Option<&IBig> {
        match &self.0 {
            Repr::Small(_) => None,
            Repr::Big(b) => Some(b),
        }
    }

    fn to_ibig(&self) -> IBig {
        match &self.0 {
            Repr::Small(s) => IBig::from(*s),
            Repr::Big(b) => b.clone(),
        }
    }

    pub fn from_ubig(v: UBig) -> Int {
        Int::from_ibig(IBig::from(v))
    }

    /// The magnitude as a `UBig`.
    pub fn to_ubig_abs(&self) -> UBig {
        match &self.0 {
            Repr::Small(s) => UBig::from(s.unsigned_abs()),
            Repr::Big(b) => b.unsigned_abs(),
        }
    }

    pub fn as_i64(&self) -> Option<i64> {
        match self.0 {
            Repr::Small(s) => Some(s),
            Repr::Big(_) => None,
        }
    }

    pub fn as_u64(&self) -> Option<u64> {
        match &self.0 {
            Repr::Small(s) => u64::try_from(*s).ok(),
            Repr::Big(b) => u64::try_from(b).ok(),
        }
    }

    /// The magnitude, if it has at most 128 bits.
    pub fn magnitude_u128(&self) -> Option<u128> {
        match &self.0 {
            Repr::Small(s) => Some(u128::from(s.unsigned_abs())),
            Repr::Big(b) => {
                let words = b.as_sign_words().1;
                let bits = dashu_int::Word::BITS as usize;
                let all = |v, (i, w): (usize, &dashu_int::Word)| v | u128::from(*w) << (i * bits);
                (words.len() * bits <= 128).then(|| words.iter().enumerate().fold(0, all))
            }
        }
    }

    /// The number with this magnitude, negative or not.
    pub fn from_magnitude(negative: bool, v: u128) -> Int {
        match i64::try_from(v) {
            Ok(v) => Int::small(if negative { -v } else { v }),
            Err(_) => {
                let v = IBig::from(v);
                Int::from_ibig(if negative { -v } else { v })
            }
        }
    }

    /// `(self * rhs) >> n`, as Python's: what fixed-point numbers do. Short
    /// numbers never leave the machine's registers.
    pub fn mul_shr(&self, rhs: &Int, n: u64) -> Int {
        if let (Some(a), Some(b)) = (self.magnitude_u128(), rhs.magnitude_u128())
            && let Some((v, rest)) = shr_256(mul_128(a, b), n)
        {
            let negative = self.is_negative() != rhs.is_negative();
            // (a floor: what is cut off a negative number moves it down)
            match v.checked_add(u128::from(negative && rest)) {
                Some(v) => return Int::from_magnitude(negative, v),
                None => return (self * rhs) >> n,
            }
        }
        (self * rhs) >> n
    }

    /// `|self * rhs| >> n` and whether any bit that is cut off is set, if
    /// all of it has at most 128 bits.
    pub fn mul_shr_u128(&self, rhs: &Int, n: u64) -> Option<(u128, bool)> {
        shr_256(mul_128(self.magnitude_u128()?, rhs.magnitude_u128()?), n)
    }

    pub fn as_usize(&self) -> Option<usize> {
        self.as_u64().and_then(|v| usize::try_from(v).ok())
    }

    pub fn as_u32(&self) -> Option<u32> {
        self.as_u64().and_then(|v| u32::try_from(v).ok())
    }

    pub fn is_zero(&self) -> bool {
        matches!(self.0, Repr::Small(0))
    }

    pub fn is_one(&self) -> bool {
        matches!(self.0, Repr::Small(1))
    }

    pub fn is_negative(&self) -> bool {
        match &self.0 {
            Repr::Small(s) => *s < 0,
            Repr::Big(b) => b.sign() == Sign::Negative,
        }
    }

    pub fn is_positive(&self) -> bool {
        !self.is_negative() && !self.is_zero()
    }

    pub fn signum(&self) -> i32 {
        if self.is_zero() {
            0
        } else if self.is_negative() {
            -1
        } else {
            1
        }
    }

    pub fn is_even(&self) -> bool {
        match &self.0 {
            Repr::Small(s) => s & 1 == 0,
            Repr::Big(b) => !b.bit(0),
        }
    }

    pub fn is_odd(&self) -> bool {
        !self.is_even()
    }

    pub fn abs(&self) -> Int {
        match &self.0 {
            Repr::Small(s) => match s.checked_abs() {
                Some(a) => Int::small(a),
                None => Int::from_ibig(IBig::from(*s).abs()),
            },
            // (the magnitude of -2**63 - 1 and less does not fit in an i64)
            Repr::Big(b) => Int(Repr::Big(b.abs())),
        }
    }

    /// Python's `int.bit_length()`: bits in the magnitude, 0 for 0.
    pub fn bit_length(&self) -> u64 {
        match &self.0 {
            Repr::Small(s) => 64 - u64::from(s.unsigned_abs().leading_zeros()),
            Repr::Big(b) => {
                let words = b.as_sign_words().1;
                let high = words.last().expect("not 0").leading_zeros();
                words.len() as u64 * u64::from(dashu_int::Word::BITS) - u64::from(high)
            }
        }
    }

    /// Whether bit `n` of the magnitude is set.
    pub fn bit(&self, n: u64) -> bool {
        match &self.0 {
            Repr::Small(s) => n < 64 && (s.unsigned_abs() >> n) & 1 == 1,
            Repr::Big(b) => {
                let word = u64::from(dashu_int::Word::BITS);
                let words = b.as_sign_words().1;
                (n / word) < words.len() as u64
                    && (words[(n / word) as usize] >> (n % word)) & 1 == 1
            }
        }
    }

    /// Index of the lowest set bit of the magnitude (`gmpy2.bit_scan1`), or
    /// `None` for 0.
    pub fn trailing_zeros(&self) -> Option<u64> {
        match &self.0 {
            Repr::Small(0) => None,
            Repr::Small(s) => Some(u64::from(s.trailing_zeros())),
            Repr::Big(b) => {
                let words = b.as_sign_words().1;
                let i = words.iter().position(|w| *w != 0)?;
                let word = u64::from(dashu_int::Word::BITS);
                Some(i as u64 * word + u64::from(words[i].trailing_zeros()))
            }
        }
    }

    /// Python `a // b` (floor division).
    pub fn floor_div(&self, rhs: &Int) -> Result<Int, ZeroDivision> {
        Ok(self.div_mod(rhs)?.0)
    }

    /// Python `a % b` (result has the sign of `b`).
    pub fn py_mod(&self, rhs: &Int) -> Result<Int, ZeroDivision> {
        Ok(self.div_mod(rhs)?.1)
    }

    /// Python `divmod(a, b)`.
    pub fn div_mod(&self, rhs: &Int) -> Result<(Int, Int), ZeroDivision> {
        if rhs.is_zero() {
            return Err(ZeroDivision);
        }
        if let (Repr::Small(a), Repr::Small(b)) = (&self.0, &rhs.0)
            && let (Some(q), Some(r)) = (a.checked_div(*b), a.checked_rem(*b))
        {
            return Ok(if r != 0 && ((r < 0) != (*b < 0)) {
                (Int::small(q - 1), Int::small(r + b))
            } else {
                (Int::small(q), Int::small(r))
            });
        }
        if let (Some(a), Repr::Small(b)) = (self.magnitude_u128(), &rhs.0) {
            // (most of the divisions of a series: by its small counter)
            let d = b.unsigned_abs();
            let (high, low) = ((a >> 64) as u64, a as u64);
            let (q, r) = match u32::try_from(d) {
                Ok(_) => {
                    let (h, r) = (high / d, high % d);
                    let top = (r << 32) | (low >> 32);
                    let (m, r) = (top / d, top % d);
                    let last = (r << 32) | (low & 0xffff_ffff);
                    let low = (u128::from(m) << 32) + u128::from(last / d);
                    ((u128::from(h) << 64) + low, last % d)
                }
                Err(_) => (a / u128::from(d), (a % u128::from(d)) as u64),
            };
            let negative = self.is_negative() != (*b < 0);
            let exact = r == 0;
            let q = Int::from_magnitude(negative, q);
            let own = Int::from_magnitude(self.is_negative(), u128::from(r));
            return Ok(if negative && !exact {
                (q - 1, own + rhs)
            } else {
                (q, own)
            });
        }
        let (a, b) = (self.big(), rhs.big());
        let (q, r) = a.as_ref().div_rem(b.as_ref());
        let r_neg = r.sign() == Sign::Negative;
        if r != IBig::ZERO && r_neg != (b.sign() == Sign::Negative) {
            Ok((Int::from_ibig(q - 1), Int::from_ibig(r + b.as_ref())))
        } else {
            Ok((Int::from_ibig(q), Int::from_ibig(r)))
        }
    }

    /// Division truncated toward zero, with the matching remainder (C
    /// semantics). Used where SymPy's code calls `int(a / b)`-free helpers
    /// that need it, and for exact division.
    pub fn div_rem_trunc(&self, rhs: &Int) -> Result<(Int, Int), ZeroDivision> {
        if rhs.is_zero() {
            return Err(ZeroDivision);
        }
        if let (Repr::Small(a), Repr::Small(b)) = (&self.0, &rhs.0)
            && let (Some(q), Some(r)) = (a.checked_div(*b), a.checked_rem(*b))
        {
            return Ok((Int::small(q), Int::small(r)));
        }
        let (q, r) = self.big().as_ref().div_rem(rhs.big().as_ref());
        Ok((Int::from_ibig(q), Int::from_ibig(r)))
    }

    /// `a / b` for `b` known to divide `a`.
    pub fn div_exact(&self, rhs: &Int) -> Int {
        if let (Repr::Big(_), Some(z)) = (&self.0, rhs.trailing_zeros())
            && rhs.is_positive()
            && z + 1 == rhs.bit_length()
        {
            debug_assert!(self.trailing_zeros() >= Some(z), "div_exact of {self}");
            return self >> z;
        }
        let (q, r) = self.div_rem_trunc(rhs).expect("div_exact by zero");
        debug_assert!(r.is_zero(), "div_exact: {self} not divisible by {rhs}");
        q
    }

    /// `self ** exp`.
    pub fn pow(&self, exp: u64) -> Int {
        if let Repr::Small(b) = self.0 {
            match b {
                0 => return if exp == 0 { Int::ONE } else { Int::ZERO },
                1 => return Int::ONE,
                -1 => {
                    return if exp.is_multiple_of(2) {
                        Int::ONE
                    } else {
                        Int::NEG_ONE
                    };
                }
                _ => {
                    if let Ok(e) = u32::try_from(exp)
                        && let Some(v) = b.checked_pow(e)
                    {
                        return Int::small(v);
                    }
                }
            }
        }
        crate::limit::before_bits(self.bit_length().saturating_mul(exp));
        let e = usize::try_from(exp).expect("exponent too large");
        Int::from_ibig(self.to_ibig().pow(e))
    }

    /// Python's three-argument `pow(self, exp, m)` for `exp >= 0`, `m != 0`.
    /// The result has the sign of `m`, as in Python.
    pub fn pow_mod(&self, exp: &Int, m: &Int) -> Result<Int, ZeroDivision> {
        assert!(!exp.is_negative(), "pow_mod: negative exponent");
        if m.is_zero() {
            return Err(ZeroDivision);
        }
        let mabs = m.abs();
        if mabs.is_one() {
            return Ok(Int::ZERO);
        }
        let base = self.py_mod(&mabs)?;
        let r = if let (Some(b), Some(md)) = (base.as_u64(), mabs.as_u64()) {
            if md <= u64::from(u32::MAX) {
                Int::from(pow_mod_u64(b, exp, md))
            } else {
                pow_mod_big(&base, exp, &mabs)
            }
        } else {
            pow_mod_big(&base, exp, &mabs)
        };
        if m.is_negative() && !r.is_zero() {
            Ok(&r + m)
        } else {
            Ok(r)
        }
    }

    /// Non-negative gcd, as `math.gcd`.
    pub fn gcd(&self, rhs: &Int) -> Int {
        if let (Repr::Small(a), Repr::Small(b)) = (&self.0, &rhs.0) {
            return Int::from(gcd_u64(a.unsigned_abs(), b.unsigned_abs()));
        }
        if self.is_zero() {
            return rhs.abs();
        }
        if rhs.is_zero() {
            return self.abs();
        }
        // (what the denominators of bisected intervals are)
        let (za, zb) = (self.trailing_zeros(), rhs.trailing_zeros());
        let two_power = |x: &Int, z: Option<u64>| z.is_some_and(|z| z + 1 == x.bit_length());
        if two_power(self, za) || two_power(rhs, zb) {
            return &Int::ONE << za.min(zb).expect("not 0");
        }
        match (&self.0, &rhs.0) {
            (Repr::Big(a), Repr::Small(b)) | (Repr::Small(b), Repr::Big(a)) => {
                let b = b.unsigned_abs();
                Int::from(gcd_u64(rem_u64(a.as_sign_words().1, b), b))
            }
            _ => Int::from_ubig(self.big().as_ref().gcd(rhs.big().as_ref())),
        }
    }

    /// Non-negative lcm, as `math.lcm`.
    pub fn lcm(&self, rhs: &Int) -> Int {
        if self.is_zero() || rhs.is_zero() {
            return Int::ZERO;
        }
        let g = self.gcd(rhs);
        &self.abs().div_exact(&g) * &rhs.abs()
    }

    /// `math.isqrt`; `None` for negative input.
    pub fn isqrt(&self) -> Option<Int> {
        self.sqrt_rem().map(|(s, _)| s)
    }

    /// `(isqrt(n), n - isqrt(n)**2)` for `n >= 0`.
    pub fn sqrt_rem(&self) -> Option<(Int, Int)> {
        if self.is_negative() {
            return None;
        }
        if let Some(v) = self.as_u64() {
            let mut s = (v as f64).sqrt() as u64;
            // Correct the float estimate.
            while s.checked_mul(s).is_none_or(|sq| sq > v) {
                s -= 1;
            }
            while (s + 1).checked_mul(s + 1).is_some_and(|sq| sq <= v) {
                s += 1;
            }
            return Some((Int::from(s), Int::from(v - s * s)));
        }
        let (s, r) = self.to_ubig_abs().sqrt_rem();
        Some((Int::from_ubig(s), Int::from_ubig(r)))
    }

    /// `floor(self ** (1/n))` for `self >= 0`, `n >= 1`.
    pub fn nth_root_floor(&self, n: u64) -> Int {
        assert!(!self.is_negative() && n >= 1);
        if n == 1 || self.is_zero() || self.is_one() {
            return self.clone();
        }
        if n >= self.bit_length() {
            return Int::ONE;
        }
        let bits = self.bit_length();
        if bits > 512 && bits / n < 40 {
            // The root is small: estimate it from the logarithm, and correct
            // the estimate with (large) powers.
            let shift = bits - 64;
            let top = (self >> shift).to_f64().expect("64 bits");
            let log2 = top.log2() + shift as f64;
            let mut r = Int::from((log2 / n as f64).exp2() as i64);
            while r.pow(n) > *self {
                r = &r - 1;
            }
            loop {
                let next = &r + 1;
                if next.pow(n) > *self {
                    return r;
                }
                r = next;
            }
        }
        if bits > 512 {
            // The upper half of the digits by recursion, then Newton's
            // iteration, which falls to the floor from above.
            let k = bits / n / 2;
            let upper = (self >> (k * n)).nth_root_floor(n);
            let mut x = (&upper + 1) << k;
            loop {
                let q = self.floor_div(&x.pow(n - 1)).expect("a positive estimate");
                let next = (&(&x * &Int::from(n - 1)) + &q)
                    .floor_div(&Int::from(n))
                    .expect("n is not 0");
                if next >= x {
                    return x;
                }
                x = next;
            }
        }
        // (deprecated since dashu-int 0.6.5, whose trait 0.6.4 doesn't have)
        #[allow(deprecated)]
        let root = self.to_ubig_abs().nth_root(n as usize);
        Int::from_ubig(root)
    }

    /// Python's `float(int)`: round half to even, `None` on overflow
    /// (Python raises `OverflowError`).
    pub fn to_f64(&self) -> Option<f64> {
        match &self.0 {
            Repr::Small(s) => Some(i64_to_f64(*s)),
            Repr::Big(b) => {
                let (x, e) = top_of(b);
                if e > 1024 {
                    return None;
                }
                let v = x * 2.0 * 2f64.powi(e as i32 - 1);
                if v.is_infinite() {
                    return None;
                }
                Some(if b.sign() == Sign::Negative { -v } else { v })
            }
        }
    }

    /// Python's `math.frexp` for an `int` of any size (its magnitude):
    /// `(x, e)` with `abs(self) == x * 2**e` rounded half to even and
    /// `0.5 <= x < 1`.
    pub fn frexp_abs(&self) -> (f64, u64) {
        match &self.0 {
            Repr::Small(s) => top_of(&IBig::from(*s)),
            Repr::Big(b) => top_of(b),
        }
    }

    /// `self += rhs`.
    pub fn add_in_place(&mut self, rhs: &Int) {
        match (&mut self.0, &rhs.0) {
            (Repr::Big(a), Repr::Big(b)) => {
                *a += b;
                if let Ok(small) = i64::try_from(&*a) {
                    self.0 = Repr::Small(small);
                }
            }
            _ => *self = &*self + rhs,
        }
    }

    /// Python's `int(f)` for a finite float: truncates toward zero, exactly.
    /// `None` for infinities and NaN (Python raises).
    pub fn from_f64_trunc(f: f64) -> Option<Int> {
        if !f.is_finite() {
            return None;
        }
        let t = f.trunc();
        if t.abs() < 9.0e18 {
            return Some(Int::small(t as i64));
        }
        // |t| >= 2**63: an integer times a power of two.
        let bits = t.abs().to_bits();
        let exp = ((bits >> 52) & 0x7ff) as i64 - 1075;
        let man = (bits & ((1u64 << 52) - 1)) | (1u64 << 52);
        let v = &Int::from(man) << exp as u64;
        Some(if t < 0.0 { -v } else { v })
    }

    /// Decimal digits of the magnitude.
    pub fn num_decimal_digits(&self) -> usize {
        let s = self.abs().to_string();
        s.len()
    }

    /// Python `int(s)` for decimal input: optional sign, surrounding
    /// whitespace and single underscores between digits.
    pub fn parse_python(s: &str) -> Option<Int> {
        let t = s.trim();
        let (neg, digits) = match t.as_bytes().first()? {
            b'-' => (true, &t[1..]),
            b'+' => (false, &t[1..]),
            _ => (false, t),
        };
        if digits.is_empty()
            || digits.starts_with('_')
            || digits.ends_with('_')
            || digits.contains("__")
            || !digits.bytes().all(|c| c.is_ascii_digit() || c == b'_')
        {
            return None;
        }
        let clean: String = digits.chars().filter(|&c| c != '_').collect();
        let v = if clean.len() <= 18 {
            Int::small(clean.parse::<i64>().ok()?)
        } else {
            Int::from_ibig(IBig::from_str(&clean).ok()?)
        };
        Some(if neg { -v } else { v })
    }
}

/// The high and the low half of a product.
fn mul_128(a: u128, b: u128) -> (u128, u128) {
    const LOW: u128 = u64::MAX as u128;
    let ((a1, a0), (b1, b0)) = ((a >> 64, a & LOW), (b >> 64, b & LOW));
    if a1 == 0 && b1 == 0 {
        return (0, a0 * b0);
    }
    let low = a0 * b0;
    let mid = a1 * b0 + (low >> 64);
    let mid2 = a0 * b1 + (mid & LOW);
    let high = a1 * b1 + (mid >> 64) + (mid2 >> 64);
    (high, (mid2 << 64) | (low & LOW))
}

/// 256 bits shifted right by `n`, if at most 128 are left, and whether a bit
/// that is cut off is set.
fn shr_256((high, low): (u128, u128), n: u64) -> Option<(u128, bool)> {
    match n {
        0 => (high == 0).then_some((low, false)),
        1..128 => {
            let lost = low << (128 - n) != 0;
            (high >> n == 0).then(|| ((high << (128 - n)) | (low >> n), lost))
        }
        128 => Some((high, low != 0)),
        129..256 => {
            let n = n - 128;
            Some((high >> n, low != 0 || high << (128 - n) != 0))
        }
        _ => Some((0, (high | low) != 0)),
    }
}

/// The gcd of two machine integers, without divisions.
pub(crate) fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    if a == 0 || b == 0 {
        return a | b;
    }
    if a == 1 || b == 1 {
        return 1;
    }
    let shift = (a | b).trailing_zeros();
    a >>= a.trailing_zeros();
    b >>= b.trailing_zeros();
    while a != b {
        if a > b {
            std::mem::swap(&mut a, &mut b);
        }
        b -= a;
        b >>= b.trailing_zeros();
    }
    a << shift
}

/// A magnitude modulo `m`.
fn rem_u64(words: &[dashu_int::Word], m: u64) -> u64 {
    let bits = dashu_int::Word::BITS;
    if m <= u64::from(u32::MAX) && bits == 64 {
        // two steps of 32 bits are cheaper than a division of 128 bits
        return words.iter().rev().fold(0, |r, &w| {
            let w = u128::from(w) as u64;
            let r = ((r << 32) | (w >> 32)) % m;
            ((r << 32) | (w & 0xffff_ffff)) % m
        });
    }
    let step = |r: u64, &w: &dashu_int::Word| {
        (((u128::from(r) << bits) | u128::from(w)) % u128::from(m)) as u64
    };
    words.iter().rev().fold(0, step)
}

fn i64_to_f64(v: i64) -> f64 {
    // `as` rounds to nearest, ties to even, like CPython.
    v as f64
}

fn pow_mod_u64(base: u64, exp: &Int, m: u64) -> u64 {
    // m <= u32::MAX so products fit in u64.
    let mut result = 1 % m;
    let mut b = base % m;
    let nbits = exp.bit_length();
    for i in 0..nbits {
        if exp.bit(i) {
            result = result * b % m;
        }
        b = b * b % m;
    }
    result
}

fn pow_mod_big(base: &Int, exp: &Int, m: &Int) -> Int {
    if exp.bit_length() <= 8 {
        // Short exponents (squares and cubes in ECM and Lucas sequences):
        // plain square-and-multiply beats setting up a Montgomery ring.
        let mut result = Int::ONE;
        for i in (0..exp.bit_length()).rev() {
            result = (&result * &result).py_mod(m).expect("m != 0");
            if exp.bit(i) {
                result = (&result * base).py_mod(m).expect("m != 0");
            }
        }
        return result;
    }
    use dashu_int::fast_div::ConstDivisor;
    let ring = ConstDivisor::new(m.to_ubig_abs());
    let b = ring.reduce(base.to_ubig_abs());
    if m.bit_length() < 1 << 12 || exp.bit_length() < 1 << 6 {
        return Int::from_ubig(b.pow(&exp.to_ubig_abs()).residue());
    }
    // four bits at a time, with a look at the clock between them
    let mut powers = vec![ring.reduce(1u8)];
    for i in 1..16 {
        powers.push(&powers[i - 1] * &b);
    }
    let mut result = powers[0].clone();
    for i in (0..exp.bit_length().div_ceil(4)).rev() {
        crate::limit::check();
        for _ in 0..4 {
            result = result.sqr();
        }
        let digit = (0..4).filter(|j| exp.bit(4 * i + j)).map(|j| 1 << j);
        result *= &powers[digit.sum::<usize>()];
    }
    Int::from_ubig(result.residue())
}

impl Default for Int {
    fn default() -> Self {
        Int::ZERO
    }
}

impl From<i64> for Int {
    fn from(v: i64) -> Self {
        Int::small(v)
    }
}

impl From<i32> for Int {
    fn from(v: i32) -> Self {
        Int::small(i64::from(v))
    }
}

impl From<u32> for Int {
    fn from(v: u32) -> Self {
        Int::small(i64::from(v))
    }
}

impl From<u64> for Int {
    fn from(v: u64) -> Self {
        match i64::try_from(v) {
            Ok(s) => Int::small(s),
            Err(_) => Int(Repr::Big(IBig::from(v))),
        }
    }
}

impl From<usize> for Int {
    fn from(v: usize) -> Self {
        Int::from(v as u64)
    }
}

impl From<i128> for Int {
    fn from(v: i128) -> Self {
        match i64::try_from(v) {
            Ok(s) => Int::small(s),
            Err(_) => Int(Repr::Big(IBig::from(v))),
        }
    }
}

impl From<IBig> for Int {
    fn from(v: IBig) -> Self {
        Int::from_ibig(v)
    }
}

impl From<&Int> for IBig {
    fn from(v: &Int) -> Self {
        v.to_ibig()
    }
}

impl FromStr for Int {
    type Err = ();
    fn from_str(s: &str) -> Result<Self, ()> {
        Int::parse_python(s).ok_or(())
    }
}

impl fmt::Display for Int {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.0 {
            Repr::Small(s) => write!(f, "{s}"),
            Repr::Big(b) => write!(f, "{b}"),
        }
    }
}

impl fmt::Debug for Int {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl Ord for Int {
    fn cmp(&self, other: &Self) -> Ordering {
        match (&self.0, &other.0) {
            (Repr::Small(a), Repr::Small(b)) => a.cmp(b),
            (Repr::Big(a), Repr::Big(b)) => a.cmp(b),
            // A Big is always outside i64's range.
            (Repr::Small(_), Repr::Big(b)) => {
                if b.sign() == Sign::Negative {
                    Ordering::Greater
                } else {
                    Ordering::Less
                }
            }
            (Repr::Big(a), Repr::Small(_)) => {
                if a.sign() == Sign::Negative {
                    Ordering::Less
                } else {
                    Ordering::Greater
                }
            }
        }
    }
}

impl PartialOrd for Int {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl PartialEq<i64> for Int {
    fn eq(&self, other: &i64) -> bool {
        matches!(self.0, Repr::Small(s) if s == *other)
    }
}

impl PartialOrd<i64> for Int {
    fn partial_cmp(&self, other: &i64) -> Option<Ordering> {
        Some(self.cmp(&Int::small(*other)))
    }
}

macro_rules! binop {
    ($trait:ident, $method:ident, $wide:expr, $big:expr) => {
        impl $trait<&Int> for &Int {
            type Output = Int;
            fn $method(self, rhs: &Int) -> Int {
                if let (Repr::Small(a), Repr::Small(b)) = (&self.0, &rhs.0) {
                    // (no result of two 64-bit numbers leaves 128 bits)
                    let f: fn(i128, i128) -> i128 = $wide;
                    return Int::from(f(i128::from(*a), i128::from(*b)));
                }
                let f: fn(&IBig, &IBig) -> IBig = $big;
                Int::from_ibig(f(&self.big(), &rhs.big()))
            }
        }
        impl $trait<Int> for Int {
            type Output = Int;
            fn $method(self, rhs: Int) -> Int {
                self.$method(&rhs)
            }
        }
        impl $trait<&Int> for Int {
            type Output = Int;
            fn $method(self, rhs: &Int) -> Int {
                match self.0 {
                    // (into the memory of the first number)
                    Repr::Big(a) => Int::from_ibig(a.$method(rhs.big().as_ref())),
                    _ => (&self).$method(rhs),
                }
            }
        }
        impl $trait<Int> for &Int {
            type Output = Int;
            fn $method(self, rhs: Int) -> Int {
                self.$method(&rhs)
            }
        }
        impl $trait<i64> for &Int {
            type Output = Int;
            fn $method(self, rhs: i64) -> Int {
                self.$method(&Int::small(rhs))
            }
        }
        impl $trait<i64> for Int {
            type Output = Int;
            fn $method(self, rhs: i64) -> Int {
                (&self).$method(&Int::small(rhs))
            }
        }
    };
}

binop!(Add, add, |a, b| a + b, |a, b| a + b);
binop!(Sub, sub, |a, b| a - b, |a, b| a - b);
binop!(Mul, mul, |a, b| a * b, |a, b| a * b);

impl Neg for &Int {
    type Output = Int;
    fn neg(self) -> Int {
        match &self.0 {
            Repr::Small(s) => match s.checked_neg() {
                Some(v) => Int::small(v),
                None => Int::from_ibig(-IBig::from(*s)),
            },
            Repr::Big(b) => Int::from_ibig(-b.clone()),
        }
    }
}

impl Neg for Int {
    type Output = Int;
    fn neg(self) -> Int {
        match self.0 {
            Repr::Big(b) => Int::from_ibig(-b),
            _ => -&self,
        }
    }
}

impl Shl<u64> for &Int {
    type Output = Int;
    fn shl(self, n: u64) -> Int {
        if let Repr::Small(s) = self.0
            && n < 63
            && (s.unsigned_abs() >> (63 - n)) == 0
        {
            return Int::small(s << n);
        }
        Int::from_ibig(self.big().as_ref() << (n as usize))
    }
}

impl Shl<u64> for Int {
    type Output = Int;
    fn shl(self, n: u64) -> Int {
        match self.0 {
            Repr::Big(b) => Int(Repr::Big(b << (n as usize))),
            _ => &self << n,
        }
    }
}

impl Shr<u64> for &Int {
    type Output = Int;
    /// Arithmetic (flooring) shift, as Python's `>>`.
    fn shr(self, n: u64) -> Int {
        match &self.0 {
            Repr::Small(s) => Int::small(if n >= 64 {
                if *s < 0 { -1 } else { 0 }
            } else {
                s >> n
            }),
            Repr::Big(b) => Int::from_ibig(b >> (n as usize)),
        }
    }
}

impl Shr<u64> for Int {
    type Output = Int;
    fn shr(self, n: u64) -> Int {
        match self.0 {
            Repr::Big(b) => Int::from_ibig(b >> (n as usize)),
            _ => &self >> n,
        }
    }
}

impl BitAnd<&Int> for &Int {
    type Output = Int;
    /// Two's-complement `&`, as Python's.
    fn bitand(self, rhs: &Int) -> Int {
        if let (Repr::Small(a), Repr::Small(b)) = (&self.0, &rhs.0) {
            return Int::small(a & b);
        }
        Int::from_ibig(self.big().as_ref() & rhs.big().as_ref())
    }
}

impl std::iter::Sum for Int {
    fn sum<I: Iterator<Item = Int>>(iter: I) -> Int {
        iter.fold(Int::ZERO, |a, b| a + b)
    }
}

impl std::iter::Product for Int {
    fn product<I: Iterator<Item = Int>>(iter: I) -> Int {
        iter.fold(Int::ONE, |a, b| a * b)
    }
}

#[cfg(test)]
mod float_tests {
    use super::Int;

    /// A square of 384,001 bits that dashu-int 0.6.2 got wrong (a lost carry).
    #[test]
    fn large_square_keeps_its_carries() {
        let mut words = [[u64::MAX, u64::MAX >> 1, 0]; 2000].concat();
        words.push(1);
        let x = Int::from_ubig(crate::limbs::of_words(&words));
        let p = Int::from((1i64 << 61) - 1);
        let rest = |n: &Int| n.div_rem_trunc(&p).expect("not by zero").1;
        let want = rest(&(&rest(&x) * &rest(&x)));
        assert_eq!(rest(&(&x * &x)), want);
        assert_eq!(rest(&x.pow(2)), want);
    }

    /// What fits in an `i64` has one form, also where a word has 32 bits.
    #[test]
    fn one_form_for_each_number() {
        for bits in 0..64 {
            for v in [1i64 << bits, (1i64 << bits).wrapping_sub(1)] {
                for v in [v, v.wrapping_neg()] {
                    let big = Int::from_ibig(dashu_int::IBig::from(v));
                    assert_eq!(big, Int::from(v));
                    assert_eq!(big.as_i64(), Some(v));
                    let magnitude = u128::from(v.unsigned_abs());
                    assert_eq!(big.magnitude_u128(), Some(magnitude));
                }
            }
        }
        for bits in [64, 65, 95, 96, 97, 127] {
            let v = (1u128 << bits) + 12_345;
            assert_eq!(Int::from_magnitude(false, v).magnitude_u128(), Some(v));
            assert_eq!(Int::from_magnitude(false, v).as_i64(), None);
        }
        assert_eq!((&Int::ONE << 128).magnitude_u128(), None);
    }

    /// `to_f64` and `frexp_abs` against the rounding of a decimal text.
    #[test]
    fn floats_of_large_ints() {
        let mut v = Int::from(3);
        let step = Int::from(1_000_000_007);
        for i in 0..200u64 {
            let edge = &Int::ONE << (60 + 4 * i);
            for x in [
                v.clone(),
                &edge - &Int::ONE,
                &edge + &Int::ONE,
                &(&edge << 53) + &edge,
                &(&(&edge << 53) + &edge) + &Int::ONE,
                -(&(&edge << 53) - &edge),
            ] {
                let text: f64 = x.to_string().parse().expect("a number");
                assert_eq!(x.to_f64(), Some(text).filter(|t| t.is_finite()), "{x}");
                let (m, e) = x.frexp_abs();
                assert!((0.5..1.0).contains(&m), "{x}");
                if e < 1000 {
                    assert_eq!(m * 2f64.powi(e as i32), text.abs(), "{x}");
                }
            }
            v = &(&v * &step) + &Int::from(i as i64);
        }
    }

    #[test]
    fn short_kernels_agree_with_the_long_way() {
        let mut v: Vec<Int> = Vec::new();
        for e in [
            0u64, 1, 30, 31, 32, 62, 63, 64, 65, 90, 126, 127, 128, 129, 200,
        ] {
            for d in [-3i64, -1, 0, 1, 5] {
                v.push((&Int::ONE << e) + d);
                v.push(-((&Int::from(3) << e) + d));
            }
        }
        for a in &v {
            for b in &v {
                for n in [0, 1, 5, 63, 64, 100, 127, 128, 129, 190, 255, 256, 300] {
                    assert_eq!(a.mul_shr(b, n), (a * b) >> n, "{a} * {b} >> {n}");
                    if let Some((q, lost)) = a.mul_shr_u128(b, n) {
                        let p = (a * b).abs();
                        assert_eq!(Int::from_magnitude(false, q), &p >> n);
                        assert_eq!(lost, (Int::from_magnitude(false, q) << n) != p);
                    }
                }
                if let Ok((q, r)) = a.div_mod(b) {
                    assert_eq!(&(&q * b) + &r, *a, "{a} / {b}");
                    assert!(r.is_zero() || r.is_negative() == b.is_negative());
                    assert!(r.abs() < b.abs());
                }
                assert_eq!(&(a + b) - b, *a);
                assert_eq!(a.clone() - b, a + &-b);
                assert_eq!(a.gcd(b), b.gcd(&(a + b)), "gcd({a}, {b})");
            }
        }
    }

    #[test]
    fn add_in_place_stays_canonical() {
        let big = &Int::ONE << 70;
        for (a, b) in [
            (big.clone(), -&big),
            (big.clone(), Int::ONE),
            (Int::ONE, big),
        ] {
            let mut c = a.clone();
            c.add_in_place(&b);
            assert_eq!(c, &a + &b);
        }
    }
}
