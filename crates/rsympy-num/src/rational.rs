//! Exact rationals, as SymPy's `PythonMPQ` and `Rational` hold them: a
//! reduced fraction with a positive denominator.

use std::cmp::Ordering;
use std::fmt;
use std::ops::{Add, Mul, Neg, Sub};

use crate::int::{Int, ZeroDivision, gcd_u64};

#[derive(Clone, PartialEq, Eq, Hash)]
pub struct Rational {
    num: Int,
    den: Int,
}

impl Rational {
    pub const ZERO: Rational = Rational {
        num: Int::ZERO,
        den: Int::ONE,
    };
    pub const ONE: Rational = Rational {
        num: Int::ONE,
        den: Int::ONE,
    };

    /// `num/den` in lowest terms.
    pub fn new(num: Int, den: Int) -> Result<Rational, ZeroDivision> {
        if den.is_zero() {
            return Err(ZeroDivision);
        }
        let g = num.gcd(&den);
        let (mut n, mut d) = if g.is_one() {
            (num, den)
        } else {
            (num.div_exact(&g), den.div_exact(&g))
        };
        if d.is_negative() {
            n = -n;
            d = -d;
        }
        Ok(Rational { num: n, den: d })
    }

    /// Builds from parts already in lowest terms with `den > 0`.
    pub fn from_reduced(num: Int, den: Int) -> Rational {
        debug_assert!(den.is_positive() && num.gcd(&den).is_one());
        Rational { num, den }
    }

    pub fn from_int(n: Int) -> Rational {
        Rational {
            num: n,
            den: Int::ONE,
        }
    }

    pub fn numer(&self) -> &Int {
        &self.num
    }

    pub fn denom(&self) -> &Int {
        &self.den
    }

    pub fn into_parts(self) -> (Int, Int) {
        (self.num, self.den)
    }

    pub fn is_integer(&self) -> bool {
        self.den.is_one()
    }

    pub fn is_zero(&self) -> bool {
        self.num.is_zero()
    }

    pub fn is_negative(&self) -> bool {
        self.num.is_negative()
    }

    pub fn signum(&self) -> i32 {
        self.num.signum()
    }

    pub fn abs(&self) -> Rational {
        Rational {
            num: self.num.abs(),
            den: self.den.clone(),
        }
    }

    pub fn recip(&self) -> Result<Rational, ZeroDivision> {
        let (num, den) = (self.den.clone(), self.num.clone());
        match den.signum() {
            0 => Err(ZeroDivision),
            1 => Ok(Rational { num, den }),
            _ => Ok(Rational {
                num: -num,
                den: -den,
            }),
        }
    }

    pub fn div(&self, rhs: &Rational) -> Result<Rational, ZeroDivision> {
        if rhs.is_zero() {
            return Err(ZeroDivision);
        }
        let Rational { num, den } = product((&self.num, &self.den), (&rhs.den, &rhs.num));
        Ok(if den.is_negative() {
            Rational {
                num: -num,
                den: -den,
            }
        } else {
            Rational { num, den }
        })
    }

    /// `self ** e` for an integer exponent.
    pub fn pow(&self, e: i64) -> Result<Rational, ZeroDivision> {
        let u = e.unsigned_abs();
        let r = Rational {
            num: self.num.pow(u),
            den: self.den.pow(u),
        };
        if e < 0 { r.recip() } else { Ok(r) }
    }

    /// Python `math.floor`.
    pub fn floor(&self) -> Int {
        self.num.floor_div(&self.den).expect("den > 0")
    }

    /// Python `math.ceil`.
    pub fn ceil(&self) -> Int {
        -((-&self.num).floor_div(&self.den).expect("den > 0"))
    }

    /// `float(Fraction)`: correctly rounded num/den.
    pub fn to_f64(&self) -> f64 {
        if let (Some(n), Some(d)) = (self.num.as_i64(), self.den.as_i64()) {
            // Exact when both fit in 53 bits.
            if n.unsigned_abs() < 1 << 53 && d < 1 << 53 {
                return n as f64 / d as f64;
            }
        }
        // CPython's int.__truediv__ algorithm: scale to get 55 bits of
        // quotient, then round once.
        let a = self.num.abs();
        let b = &self.den;
        let shift = b.bit_length() as i64 - a.bit_length() as i64 + 55;
        let (a2, b2) = if shift >= 0 {
            (&a << shift as u64, b.clone())
        } else {
            (a.clone(), b << (-shift) as u64)
        };
        let (q, r) = a2.div_mod(&b2).expect("den > 0");
        let mut q = q;
        if !r.is_zero() {
            q = &(&q << 1) + 1; // sticky
            let v = q.to_f64().unwrap_or(f64::INFINITY);
            let v = scale(v, -(shift + 1));
            return if self.num.is_negative() { -v } else { v };
        }
        let v = scale(q.to_f64().unwrap_or(f64::INFINITY), -shift);
        if self.num.is_negative() { -v } else { v }
    }
}

/// `a/b * c/d`, both in lowest terms: only a numerator and the other
/// denominator can have a common factor.
fn product((a, b): (&Int, &Int), (c, d): (&Int, &Int)) -> Rational {
    if b.is_one() && d.is_one() {
        return Rational {
            num: a * c,
            den: Int::ONE,
        };
    }
    if a.is_zero() || c.is_zero() {
        return Rational::ZERO;
    }
    if let (Some(a), Some(b), Some(c), Some(d)) = (a.as_i64(), b.as_i64(), c.as_i64(), d.as_i64()) {
        let gcd = |x: i64, y: i64| i128::from(gcd_u64(x.unsigned_abs(), y.unsigned_abs()));
        let (g, h) = (gcd(a, d), gcd(c, b));
        let [a, b, c, d] = [a, b, c, d].map(i128::from);
        return Rational {
            num: Int::from((a / g) * (c / h)),
            den: Int::from((b / h) * (d / g)),
        };
    }
    let (g, h) = (a.gcd(d), c.gcd(b));
    let by = |x: &Int, g: &Int| {
        if g.is_one() {
            x.clone()
        } else {
            x.div_exact(g)
        }
    };
    Rational {
        num: by(a, &g) * by(c, &h),
        den: by(b, &h) * by(d, &g),
    }
}

/// `a/b + c/d`, both in lowest terms (Knuth, 4.5.1).
fn sum((a, b): (&Int, &Int), (c, d): (&Int, &Int)) -> Rational {
    if b.is_one() && d.is_one() {
        return Rational {
            num: a + c,
            den: Int::ONE,
        };
    }
    if let (Some(a), Some(b), Some(c), Some(d)) = (a.as_i64(), b.as_i64(), c.as_i64(), d.as_i64()) {
        let g = gcd_u64(b as u64, d as u64) as i64;
        let (b, d) = (b / g, d / g);
        let t = i128::from(a) * i128::from(d) + i128::from(c) * i128::from(b);
        if t == 0 {
            return Rational::ZERO;
        }
        let h = match g {
            1 => 1,
            g => gcd_u64((t % i128::from(g)).unsigned_abs() as u64, g as u64) as i64,
        };
        return Rational {
            num: Int::from(t / i128::from(h)),
            den: Int::from(i128::from(b) * i128::from(d) * i128::from(g / h)),
        };
    }
    let g = if b == d { b.clone() } else { b.gcd(d) };
    if g.is_one() {
        return Rational {
            num: a * d + c * b,
            den: b * d,
        };
    }
    let (b, d) = (b.div_exact(&g), d.div_exact(&g));
    let t = a * &d + c * &b;
    if t.is_zero() {
        return Rational::ZERO;
    }
    let h = t.gcd(&g);
    let den = b * d;
    if h.is_one() {
        Rational {
            num: t,
            den: den * g,
        }
    } else {
        Rational {
            num: t.div_exact(&h),
            den: den * g.div_exact(&h),
        }
    }
}

fn scale(v: f64, e: i64) -> f64 {
    // ldexp; split to avoid overflowing powi's intermediate.
    let mut v = v;
    let mut e = e;
    while e > 1000 {
        v *= 2f64.powi(1000);
        e -= 1000;
    }
    while e < -1000 {
        v *= 2f64.powi(-1000);
        e += 1000;
    }
    v * 2f64.powi(e as i32)
}

impl From<Int> for Rational {
    fn from(n: Int) -> Self {
        Rational::from_int(n)
    }
}

impl From<i64> for Rational {
    fn from(n: i64) -> Self {
        Rational::from_int(Int::from(n))
    }
}

impl Ord for Rational {
    fn cmp(&self, other: &Self) -> Ordering {
        if self.den == other.den {
            return self.num.cmp(&other.num);
        }
        (&self.num * &other.den).cmp(&(&other.num * &self.den))
    }
}

impl PartialOrd for Rational {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Add<&Rational> for &Rational {
    type Output = Rational;
    fn add(self, rhs: &Rational) -> Rational {
        sum((&self.num, &self.den), (&rhs.num, &rhs.den))
    }
}

impl Sub<&Rational> for &Rational {
    type Output = Rational;
    fn sub(self, rhs: &Rational) -> Rational {
        sum((&self.num, &self.den), (&-&rhs.num, &rhs.den))
    }
}

impl Mul<&Rational> for &Rational {
    type Output = Rational;
    fn mul(self, rhs: &Rational) -> Rational {
        product((&self.num, &self.den), (&rhs.num, &rhs.den))
    }
}

impl Neg for &Rational {
    type Output = Rational;
    fn neg(self) -> Rational {
        Rational {
            num: -&self.num,
            den: self.den.clone(),
        }
    }
}

impl Neg for Rational {
    type Output = Rational;
    fn neg(self) -> Rational {
        Rational {
            num: -self.num,
            den: self.den,
        }
    }
}

impl fmt::Display for Rational {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.den.is_one() {
            write!(f, "{}", self.num)
        } else {
            write!(f, "{}/{}", self.num, self.den)
        }
    }
}

impl fmt::Debug for Rational {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Sums, products and quotients against the fraction that is reduced at
    /// the end, over small and large numbers with common factors.
    #[test]
    fn arithmetic_stays_in_lowest_terms() {
        let ints: Vec<Int> = [1, 2, 3, 4, 6, 12, 35, 1 << 31, i64::MAX, i64::MIN]
            .into_iter()
            .map(Int::from)
            .chain([
                Int::from(10).pow(25),
                Int::from(6).pow(40),
                -(Int::ONE << 90),
                Int::from(7).pow(30),
            ])
            .collect();
        let mut v = vec![Rational::ZERO];
        for a in &ints {
            for b in &ints {
                v.push(Rational::new(a.clone(), b.clone()).unwrap());
            }
        }
        for x in &v {
            for y in &v {
                let (a, b, c, d) = (&x.num, &x.den, &y.num, &y.den);
                let new = |n: Int, d: Int| Rational::new(n, d).unwrap();
                assert_eq!(x + y, new(a * d + c * b, b * d), "{x} + {y}");
                assert_eq!(x - y, new(a * d - c * b, b * d), "{x} - {y}");
                assert_eq!(x * y, new(a * c, b * d), "{x} * {y}");
                match x.div(y) {
                    Ok(q) => assert_eq!(q, new(a * d, b * c), "{x} / {y}"),
                    Err(_) => assert!(y.is_zero()),
                }
            }
        }
    }

    #[test]
    fn small_gcds() {
        for a in (0..200u64).chain([u64::MAX, 1 << 63, 6 << 40]) {
            for b in (0..200u64).chain([u64::MAX, 1 << 62, 9 << 40]) {
                let (mut x, mut y) = (a, b);
                while y != 0 {
                    (x, y) = (y, x % y);
                }
                assert_eq!(gcd_u64(a, b), x);
            }
        }
    }

    #[test]
    fn arithmetic_gives_reduced_fractions() {
        let big = &Int::from(6).pow(90) + &Int::from(30);
        let nums = [0, 1, -1, 2, 6, -15, 30, 77].map(Int::from);
        let nums: Vec<Int> = nums.iter().flat_map(|n| [n.clone(), n * &big]).collect();
        let dens: Vec<&Int> = nums.iter().filter(|d| d.is_positive()).collect();
        let all: Vec<Rational> = (nums.iter())
            .flat_map(|n| dens.iter().map(move |d| (n, *d)))
            .map(|(n, d)| Rational::new(n.clone(), d.clone()).unwrap())
            .collect();
        for (a, b) in all.iter().flat_map(|a| all.iter().map(move |b| (a, b))) {
            let ((n1, d1), (n2, d2)) = ((&a.num, &a.den), (&b.num, &b.den));
            let whole = |n: Int| Rational::new(n, d1 * d2).unwrap();
            assert_eq!(a + b, whole(n1 * d2 + n2 * d1));
            assert_eq!(a - b, whole(n1 * d2 - n2 * d1));
            assert_eq!(a * b, whole(n1 * n2));
        }
    }
}
