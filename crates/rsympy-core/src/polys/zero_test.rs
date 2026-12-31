//! Whether a number made of rational numbers and roots is 0.
//!
//! SymPy finds that out from its minimal polynomial, whose degree is that of
//! a field that has every conjugate: for a sum with the roots of a cubic
//! equation it factors a polynomial of degree 50 or more, which takes
//! minutes. But a number that is not 0 cannot be arbitrarily small: with the
//! bounds of Burnikel, Funke, Mehlhorn, Schirra and Schmitt ("A separation
//! bound for real algebraic expressions", 2001) its value to a few thousand
//! bits decides.
//!
//! Write the number as U/L with algebraic integers U and L, and let u and l
//! be bounds of the absolute values of their conjugates. The norm of U is an
//! integer, so if U is not 0, |U| >= u^(1 - D), where D is at least the
//! degree of a field that has U in it, and the number is >= u^(1 - D)/l.

use rsympy_mpf::{
    FONE, FZERO, Mpc, Mpf, Rnd, from_int, from_rational, mpc_add, mpc_mul, mpc_nthroot,
    mpc_reciprocal,
};
use rsympy_num::{Int, PyDict};

use crate::expr::Expr;
use crate::generated::ClassId as C;

/// More bits than this are not tried.
const MOST_BITS: f64 = 200_000.0;
/// Bits that every operation may lose, all together with the rounding of
/// both parts and the constant factors of the error estimates.
const SLACK: i64 = 6;

/// Whether e is 0, or `None` if it has other parts than rational numbers,
/// `I`, sums, products and rational powers, or a part that is not told apart
/// from 0 where that matters.
pub fn is_zero(e: &Expr) -> Option<bool> {
    if let Some(q) = e.as_rational() {
        return Some(q.is_zero());
    }
    let mut size = Size::default();
    let (u, l) = size.bounds(e)?;
    let degree: f64 = size.roots.iter().map(|(_, q)| *q as f64).product();
    // the number is 0 or at least 2^-bits
    let bits = (degree - 1.0) * u + l + 2.0;
    if bits.is_nan() || bits > MOST_BITS {
        return None;
    }
    let bits = bits.ceil() as i64;
    for prec in [128, bits + 128, 2 * bits + 1024] {
        let v = Values::new(prec).value(e)?;
        if v.least().is_some() {
            return Some(false);
        }
        if v.most() < -bits {
            return Some(true);
        }
    }
    None
}

/// The exponent n/d of a power, d < 1000.
fn exponent(e: &Expr) -> Option<(Int, i64)> {
    let q = e.as_rational()?;
    let d = q.denom().as_i64().filter(|d| *d < 1000)?;
    Some((q.numer().clone(), d))
}

#[derive(Default)]
struct Size {
    known: PyDict<Expr, (f64, f64)>,
    /// The index of the root that is taken of each radicand.
    roots: PyDict<Expr, i64>,
}

impl Size {
    /// The binary logarithms of u and l.
    fn bounds(&mut self, e: &Expr) -> Option<(f64, f64)> {
        if let Some(q) = e.as_rational() {
            // (or a little more)
            let log = |n: &Int| match n.bit_length() {
                1 => 0.0,
                bits => bits as f64,
            };
            return (!q.is_zero()).then(|| (log(q.numer()), log(q.denom())));
        }
        if let Some(known) = self.known.get(e) {
            return Some(*known);
        }
        let found = match e.cls() {
            C::ImaginaryUnit => {
                self.roots.insert(e.clone(), 2);
                (0.0, 0.0)
            }
            C::Add => {
                let parts = (e.args().iter())
                    .map(|a| self.bounds(a))
                    .collect::<Option<Vec<_>>>()?;
                let l: f64 = parts.iter().map(|p| p.1).sum();
                let u = parts.iter().map(|p| p.0 - p.1).fold(f64::MIN, f64::max);
                (u + l + (parts.len() as f64).log2(), l)
            }
            C::Mul => {
                let mut sum = (0.0, 0.0);
                for a in e.args() {
                    let (u, l) = self.bounds(a)?;
                    sum = (sum.0 + u, sum.1 + l);
                }
                sum
            }
            C::Pow => {
                let (n, d) = exponent(e.arg(1))?;
                let (mut u, mut l) = self.bounds(e.arg(0))?;
                if d > 1 {
                    let q = self.roots.get(e.arg(0)).copied().unwrap_or(1);
                    let lcm = Int::from(q).lcm(&Int::from(d)).as_i64()?;
                    self.roots.insert(e.arg(0).clone(), lcm);
                    // U/L = U*L^(d-1)/L^d = U^d/(U^(d-1)*L)
                    let k = d as f64;
                    if u >= l {
                        u = (u + (k - 1.0) * l) / k;
                    } else {
                        l = ((k - 1.0) * u + l) / k;
                    }
                }
                let times = n.abs().as_i64()? as f64;
                let (u, l) = (u * times, l * times);
                if n.is_negative() { (l, u) } else { (u, l) }
            }
            _ => return None,
        };
        self.known.insert(e.clone(), found);
        Some(found)
    }
}

/// A complex number that is at most 2^error away from `at`.
#[derive(Clone)]
struct Near {
    at: Mpc,
    error: i64,
    /// All that it is made of is real.
    real: bool,
}

/// n where 2^(n-1) <= |x| < 2^n.
fn magnitude(x: &Mpf) -> i64 {
    if x.man.is_zero() {
        return EXACT;
    }
    x.exp.as_i64().unwrap_or(i64::MAX / 4) + x.bc
}

/// The error of what is exact.
const EXACT: i64 = i64::MIN / 4;

impl Near {
    fn size(&self) -> i64 {
        magnitude(&self.at.0).max(magnitude(&self.at.1))
    }

    /// n where the absolute value is below 2^n.
    fn most(&self) -> i64 {
        self.size().max(self.error) + 2
    }

    /// n where the absolute value is at least 2^n, if it is not 0.
    fn least(&self) -> Option<i64> {
        (self.size() - 3 > self.error).then(|| self.size() - 2)
    }
}

struct Values {
    prec: i64,
    known: PyDict<Expr, Near>,
}

impl Values {
    fn new(prec: i64) -> Values {
        Values {
            prec,
            known: PyDict::new(),
        }
    }

    /// `at` with the error `error` of its parts, and its own.
    fn near(&self, at: Mpc, error: i64, real: bool) -> Near {
        let mut v = Near {
            at,
            error: EXACT,
            real,
        };
        v.error = error.max(v.size() - self.prec) + SLACK;
        v
    }

    fn times(&self, a: &Near, b: &Near) -> Near {
        let error = (a.error + b.most()).max(b.error + a.most());
        let at = mpc_mul(&a.at, &b.at, self.prec, Rnd::Nearest);
        self.near(at, error, a.real && b.real)
    }

    fn value(&mut self, e: &Expr) -> Option<Near> {
        if let Some(known) = self.known.get(e) {
            return Some(known.clone());
        }
        let prec = self.prec;
        let found = if let Some(n) = e.as_int() {
            self.near((from_int(n, prec, Rnd::Nearest), FZERO), EXACT, true)
        } else if let Some(q) = e.as_rational() {
            let at = from_rational(q.numer(), q.denom(), prec, Rnd::Nearest).ok()?;
            self.near((at, FZERO), EXACT, true)
        } else {
            match e.cls() {
                C::ImaginaryUnit => self.near((FZERO, FONE), EXACT, false),
                C::Add => {
                    let mut sum = self.value(e.arg(0))?;
                    for a in &e.args()[1..] {
                        let a = self.value(a)?;
                        let at = mpc_add(&sum.at, &a.at, prec, Rnd::Nearest);
                        sum = self.near(at, sum.error.max(a.error), sum.real && a.real);
                    }
                    sum
                }
                C::Mul => {
                    let mut product = self.value(e.arg(0))?;
                    for a in &e.args()[1..] {
                        let a = self.value(a)?;
                        product = self.times(&product, &a);
                    }
                    product
                }
                C::Pow => {
                    let (n, d) = exponent(e.arg(1))?;
                    let base = self.value(e.arg(0))?;
                    let base = self.root(base, d)?;
                    self.power(base, &n)?
                }
                _ => return None,
            }
        };
        self.known.insert(e.clone(), found.clone());
        Some(found)
    }

    /// The principal root.
    fn root(&self, a: Near, d: i64) -> Option<Near> {
        if d == 1 {
            return Some(a);
        }
        let least = a.least()?;
        // on which side of the cut it is must be known
        let (re, im) = &a.at;
        if re.sign == 1 && !a.real && magnitude(im) - 2 <= a.error {
            return None;
        }
        let at = mpc_nthroot(&a.at, d, self.prec + 10, Rnd::Nearest).ok()?;
        let relative = a.error - least;
        let size = magnitude(&at.0).max(magnitude(&at.1)) + 1;
        Some(self.near(at, relative + size, a.real && re.sign == 0))
    }

    fn power(&self, a: Near, n: &Int) -> Option<Near> {
        let mut left = n.abs().as_u64()?;
        let mut square = a;
        let mut product: Option<Near> = None;
        loop {
            if left & 1 == 1 {
                product = Some(match product {
                    Some(p) => self.times(&p, &square),
                    None => square.clone(),
                });
            }
            left >>= 1;
            if left == 0 {
                break;
            }
            square = self.times(&square, &square);
        }
        let product = product?;
        if !n.is_negative() {
            return Some(product);
        }
        let least = product.least()?;
        let at = mpc_reciprocal(&product.at, self.prec, Rnd::Nearest).ok()?;
        Some(self.near(at, product.error - 2 * least, product.real))
    }
}

#[cfg(debug_assertions)]
pub(crate) mod tests {
    use super::is_zero;
    use crate::polyhooks::minimal_polynomial_says;
    use crate::sympify::sympify_str;

    fn parse(text: &str) -> crate::expr::Expr {
        sympify_str(text, true)
    }

    pub(crate) fn as_the_minimal_polynomial_says() {
        crate::ctx::reset();
        let zero = [
            "sqrt(5 + 2*sqrt(6)) - sqrt(2) - sqrt(3)",
            "sqrt(3 - 2*sqrt(2)) - sqrt(2) + 1",
            "(2 + sqrt(5))**(S(1)/3) - (1 + sqrt(5))/2",
            "(26 + 15*sqrt(3))**(S(1)/3) - 2 - sqrt(3)",
            "(-1)**(S(1)/3) - S(1)/2 - sqrt(3)*I/2",
            "sqrt(2*I) - 1 - I",
            "1/(sqrt(3) - sqrt(2)) - sqrt(3) - sqrt(2)",
            "(7 + 5*sqrt(2))**(-S(1)/3) + 1 - sqrt(2)",
            "sqrt(-3 - 4*I) - 1 + 2*I",
        ];
        let not_zero = [
            "sqrt(5 + 2*sqrt(6)) - sqrt(2) - sqrt(3) + S(1)/10**12",
            "sqrt(1000001) + sqrt(1000025) + sqrt(1000031) - sqrt(1000084) - sqrt(1000087) - 1000",
            "(2 - sqrt(5))**(S(1)/3) - (1 - sqrt(5))/2",
            "sqrt(10**40 + 1) - 10**20",
            "sqrt(-3 - 4*I) + 1 - 2*I",
            "(-8)**(S(1)/3) + 2",
        ];
        for (texts, expected) in [(&zero[..], true), (&not_zero[..], false)] {
            for text in texts {
                let e = parse(text);
                assert_eq!(is_zero(&e), Some(expected), "{text}");
                if !text.contains("1000001") {
                    assert_eq!(minimal_polynomial_says(&e), Some(expected), "{text}");
                }
            }
        }
        for text in ["sqrt(2) + pi", "x", "sin(1)", "2**sqrt(2)", "sqrt(1.5)"] {
            assert_eq!(is_zero(&parse(text)), None, "{text}");
        }
        // a root of what is 0, though that is not known
        assert_eq!(
            is_zero(&parse("sqrt(sqrt(3 - 2*sqrt(2)) - sqrt(2) + 1)")),
            None
        );
    }
}
