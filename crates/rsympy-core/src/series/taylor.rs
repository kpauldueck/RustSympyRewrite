//! Power series with rational coefficients, computed directly.
//!
//! The coefficients of the Laurent expansion of a function are unique, so
//! where SymPy's series and limits find an answer at all, they find these.
//! SymPy gets there by rewriting expressions term by term; for an expression
//! made of rational numbers, one variable, powers and elementary functions
//! whose expansion has rational coefficients only, arithmetic on lists of
//! fractions gives the same numbers in a small part of the time. Everything
//! else (parameters, `pi`, `log(x)`, fractional powers of the variable) is
//! left to the general code: the functions here return `None` for it.

use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use rsympy_num::{Int, Rational};

/// The numbers of coefficients tried in turn.
const LENGTHS: [usize; 3] = [6, 14, 32];

/// The highest order (of a series) and degree (of a power) handled here.
const LARGEST: i64 = 60;

/// Why there is no expansion.
enum Stop {
    /// It is not one with rational coefficients, or not known to be.
    Other,
    /// All coefficients known so far cancel: more are needed.
    More,
}

type Res<T> = Result<T, Stop>;

/// `t**start*(c[0] + c[1]*t + ...) + O(t**(start + c.len()))`, for `t > 0`.
/// `c[0]` is not zero; without coefficients only the order is known.
#[derive(Clone)]
struct Laurent {
    start: i64,
    c: Vec<Rational>,
}

fn zero() -> Rational {
    Rational::from(0)
}

fn one() -> Rational {
    Rational::from(1)
}

impl Laurent {
    fn new(mut start: i64, mut c: Vec<Rational>) -> Laurent {
        let zeros = c.iter().take_while(|x| x.is_zero()).count();
        c.drain(..zeros);
        start += zeros as i64;
        Laurent { start, c }
    }

    /// `q*t**start`, to `len` coefficients.
    fn monomial(q: Rational, start: i64, len: usize) -> Laurent {
        let mut c = vec![zero(); len];
        c[0] = q;
        Laurent::new(start, c)
    }

    fn end(&self) -> i64 {
        self.start + self.c.len() as i64
    }

    fn add(&self, o: &Laurent) -> Laurent {
        let start = self.start.min(o.start);
        let end = self.end().min(o.end()).max(start);
        let mut c = vec![zero(); (end - start) as usize];
        for x in [self, o] {
            for (i, a) in x.c.iter().enumerate() {
                if let Some(to) = c.get_mut((x.start - start) as usize + i) {
                    *to = &*to + a;
                }
            }
        }
        Laurent::new(start, c)
    }

    fn mul(&self, o: &Laurent) -> Laurent {
        Laurent::new(self.start + o.start, product(&self.c, &o.c))
    }

    /// `self**r`, a real number for `t > 0`.
    fn pow(&self, r: &Rational) -> Res<Laurent> {
        let Some(lead) = self.c.first() else {
            return Err(Stop::More);
        };
        let start = r * &Rational::from(self.start);
        let start = start.is_integer().then(|| start.numer().as_i64()).flatten();
        let (Some(start), Some(q)) = (start, rational_power(lead, r)) else {
            return Err(Stop::Other);
        };
        let inverse = lead.recip().expect("not zero");
        let g: Vec<Rational> = self.c.iter().map(|a| a * &inverse).collect();
        let c = unit_power(&g, r).iter().map(|a| a * &q).collect();
        Ok(Laurent::new(start, c))
    }

    /// The coefficients of `t**0`, `t**1`, ... if the series has no pole.
    fn taylor(&self) -> Res<Vec<Rational>> {
        if self.start < 0 && !self.c.is_empty() {
            return Err(Stop::Other);
        }
        if self.end() <= 0 {
            return Err(Stop::More);
        }
        if self.start > LARGEST {
            return Err(Stop::Other);
        }
        let mut c = vec![zero(); self.start.max(0) as usize];
        c.extend(self.c.iter().cloned());
        Ok(c)
    }
}

/// The product of two power series known to `len` coefficients, the
/// smaller number of theirs.
fn product(a: &[Rational], b: &[Rational]) -> Vec<Rational> {
    let len = a.len().min(b.len());
    (0..len).map(|k| convolve(a, b, k)).collect()
}

/// The coefficient of `t**k` of `a*b`.
fn convolve(a: &[Rational], b: &[Rational], k: usize) -> Rational {
    let mut sum = zero();
    for i in 0..=k {
        if !a[i].is_zero() && !b[k - i].is_zero() {
            sum = &sum + &(&a[i] * &b[k - i]);
        }
    }
    sum
}

fn int(k: usize) -> Rational {
    Rational::from(k as i64)
}

fn over(q: &Rational, k: usize) -> Rational {
    q.div(&int(k)).expect("k > 0")
}

/// `g**r` for `g[0] = 1`.
fn unit_power(g: &[Rational], r: &Rational) -> Vec<Rational> {
    // y = g**r satisfies g*y' = r*g'*y
    let mut y = vec![one()];
    for k in 1..g.len() {
        let mut sum = zero();
        for j in (1..=k).filter(|j| !g[*j].is_zero()) {
            let w = &(r * &int(j)) - &int(k - j);
            sum = &sum + &(&(&w * &g[j]) * &y[k - j]);
        }
        y.push(over(&sum, k));
    }
    y
}

/// `q**r` if it is a rational number and `q` is positive or `r` an integer.
fn rational_power(q: &Rational, r: &Rational) -> Option<Rational> {
    let p = r.numer().as_i64().filter(|p| p.abs() <= LARGEST)?;
    let base = if r.is_integer() {
        q.clone()
    } else {
        let n = r.denom().as_i64().filter(|n| *n <= LARGEST)? as u64;
        if q.is_negative() {
            return None;
        }
        let root = |i: &Int| {
            let r = i.nth_root_floor(n);
            (Rational::from(r.clone()).pow(n as i64).ok()? == Rational::from(i.clone()))
                .then_some(r)
        };
        Rational::from_reduced(root(q.numer())?, root(q.denom())?)
    };
    base.pow(p).ok()
}

/// `t*u'`, whose coefficients are `k*u[k]`.
fn slope(u: &[Rational]) -> Vec<Rational> {
    u.iter().enumerate().map(|(k, a)| a * &int(k)).collect()
}

/// The function `y` with `y(0) = 0` and `y' = u'*w`.
fn integral(u: &[Rational], w: &[Rational]) -> Vec<Rational> {
    let mut y = product(&slope(u), w);
    for (k, a) in y.iter_mut().enumerate().skip(1) {
        *a = over(a, k);
    }
    y
}

/// `exp(u)` for `u[0] = 0`.
fn exponential(u: &[Rational]) -> Vec<Rational> {
    let du = slope(u);
    let mut y = vec![one()];
    for k in 1..u.len() {
        y.push(zero());
        y[k] = over(&convolve(&du, &y, k), k);
    }
    y
}

/// `(sin(u), cos(u))` for `u[0] = 0`, or `(sinh(u), cosh(u))`.
fn sine_and_cosine(u: &[Rational], hyperbolic: bool) -> (Vec<Rational>, Vec<Rational>) {
    let du = slope(u);
    let (mut sin, mut cos) = (vec![zero()], vec![one()]);
    for k in 1..u.len() {
        sin.push(zero());
        cos.push(zero());
        let c = over(&convolve(&du, &sin, k), k);
        sin[k] = over(&convolve(&du, &cos, k), k);
        cos[k] = if hyperbolic { c } else { -c };
    }
    (sin, cos)
}

/// `(1 + sign*u**2)**r` for `u[0] = 0`.
fn quadratic(u: &[Rational], sign: i64, r: &Rational) -> Vec<Rational> {
    let sign = Rational::from(sign);
    let mut g: Vec<Rational> = product(u, u).iter().map(|a| a * &sign).collect();
    g[0] = one();
    unit_power(&g, r)
}

/// What to do with an expression.
struct Expansion<'a> {
    x: &'a Expr,
    /// The expansion of `x`.
    at: Laurent,
    /// How many coefficients to keep.
    len: usize,
    /// Whether `Abs` and `sign` may take the side of the limit.
    signs: bool,
}

impl Expansion<'_> {
    fn constant(&self, q: Rational) -> Laurent {
        Laurent::monomial(q, 0, self.len)
    }

    fn of(&self, e: &Expr) -> Res<Laurent> {
        if e == self.x {
            return Ok(self.at.clone());
        }
        if e.is_Rational() {
            let q = e.as_rational().ok_or(Stop::Other)?;
            if q.is_zero() {
                return Err(Stop::Other);
            }
            return Ok(self.constant(q));
        }
        if e.is_Add() {
            let mut sum: Option<Laurent> = None;
            for a in e.args() {
                let a = self.of(a)?;
                sum = Some(sum.map_or(a.clone(), |s| s.add(&a)));
            }
            return sum.ok_or(Stop::Other);
        }
        if e.is_Mul() {
            let mut product = self.constant(one());
            for a in e.args() {
                product = product.mul(&self.of(a)?);
            }
            return Ok(product);
        }
        if e.is_Pow() {
            let r = e.arg(1).as_rational().ok_or(Stop::Other)?;
            return self.of(e.arg(0))?.pow(&r);
        }
        self.function(e)
    }

    fn function(&self, e: &Expr) -> Res<Laurent> {
        // (not coth and csch: SymPy loses terms of theirs near a pole, for
        // example in `series(coth(x**2)*atan(2*x), x, 0, 1)`)
        let known = [
            C::Exp,
            C::Log,
            C::Sin,
            C::Cos,
            C::Tan,
            C::Cot,
            C::Sec,
            C::Csc,
            C::Sinh,
            C::Cosh,
            C::Tanh,
            C::Sech,
            C::Asin,
            C::Atan,
            C::Asinh,
            C::Atanh,
        ];
        let cls = e.cls();
        let side = self.signs && matches!(cls, C::Abs | C::Sign);
        if !side && !known.contains(&cls) || e.args().len() != 1 {
            return Err(Stop::Other);
        }
        let arg = self.of(e.arg(0))?;
        if side {
            let lead = arg.c.first().ok_or(Stop::More)?;
            let sign = self.constant(Rational::from(i64::from(lead.signum())));
            return Ok(if cls == C::Abs { arg.mul(&sign) } else { sign });
        }
        let mut u = arg.taylor()?;
        let y = |c| Ok(Laurent::new(0, c));
        let minus_one = Rational::from(-1);
        if cls == C::Log {
            if u[0] != one() {
                return Err(Stop::Other);
            }
            let w = unit_power(&u, &minus_one);
            return y(integral(&u, &w));
        }
        if !u[0].is_zero() {
            return Err(Stop::Other);
        }
        u.truncate(self.len.max(1));
        let half = Rational::new(Int::from(-1), Int::from(2)).expect("not zero");
        let hyperbolic = matches!(cls, C::Sinh | C::Cosh | C::Tanh | C::Sech);
        match cls {
            C::Exp => return y(exponential(&u)),
            C::Asin => return y(integral(&u, &quadratic(&u, -1, &half))),
            C::Asinh => return y(integral(&u, &quadratic(&u, 1, &half))),
            C::Atan => return y(integral(&u, &quadratic(&u, 1, &minus_one))),
            C::Atanh => return y(integral(&u, &quadratic(&u, -1, &minus_one))),
            _ => {}
        }
        let (sin, cos) = sine_and_cosine(&u, hyperbolic);
        let (sin, cos) = (Laurent::new(0, sin), Laurent::new(0, cos));
        match cls {
            C::Sin | C::Sinh => Ok(sin),
            C::Cos | C::Cosh => Ok(cos),
            C::Tan | C::Tanh => Ok(sin.mul(&cos.pow(&minus_one)?)),
            C::Cot => Ok(cos.mul(&sin.pow(&minus_one)?)),
            C::Sec | C::Sech => cos.pow(&minus_one),
            _ => sin.pow(&minus_one),
        }
    }
}

/// The degree in `x` of a polynomial as it is written; `None` for another
/// expression.
fn degree(e: &Expr, x: &Expr) -> Option<i64> {
    if e == x {
        return Some(1);
    }
    if e.is_Rational() {
        return Some(0);
    }
    if e.is_Add() {
        let degrees = e.args().iter().map(|a| degree(a, x));
        return degrees.reduce(|a, b| Some(a?.max(b?))).flatten();
    }
    if e.is_Mul() {
        return e.args().iter().map(|a| degree(a, x)).sum();
    }
    if e.is_Pow() && e.arg(1).is_Integer() {
        let n = e
            .arg(1)
            .p()
            .as_i64()
            .filter(|n| (0..=LARGEST).contains(n))?;
        return Some(degree(e.arg(0), x)? * n);
    }
    None
}

/// Whether SymPy's expansion of `e` to the order `n` is `e` itself: for a
/// polynomial of a smaller degree, and powers `x**-k` added to it.
fn is_exact(e: &Expr, x: &Expr, n: i64) -> bool {
    let is_power = |a: &Expr| {
        a.mul_args()
            .iter()
            .all(|f| f.is_Rational() || f.is_Pow() && f.arg(0) == x && f.arg(1).is_Integer())
    };
    let terms = e.add_args();
    terms
        .iter()
        .all(|a| degree(a, x).map_or_else(|| is_power(a), |d| d < n))
}

/// `e.series(x, 0, n)` for a positive `x`.
pub(crate) fn series(e: &Expr, x: &Expr, n: i64) -> Option<Expr> {
    if !(1..=LARGEST).contains(&n) || !e.is_Add() && !e.is_Mul() && !e.is_Pow() && !e.is_Function()
    {
        return None;
    }
    let mut found = None;
    for more in [2, 10, 40] {
        let len = n as usize + more;
        let at = Laurent::monomial(one(), 1, len);
        let expansion = Expansion {
            x,
            at,
            len,
            signs: false,
        };
        match expansion.of(e) {
            Ok(l) if l.end() >= n => {
                found = Some(l);
                break;
            }
            Ok(_) | Err(Stop::More) => {}
            Err(Stop::Other) => return None,
        }
    }
    let l = found?;
    let mut terms = Vec::new();
    for (k, q) in (l.start..n).zip(&l.c) {
        if !q.is_zero() {
            let power = ops::pow(x, &Expr::integer(k));
            terms.push(ops::mul(&Expr::from_rational(q), &power));
        }
    }
    if terms.is_empty() {
        return None;
    }
    if !is_exact(e, x, n) {
        let order = ops::pow(x, &Expr::integer(n));
        terms.push(crate::order::order(&order, std::slice::from_ref(x)));
    }
    Some(crate::add::add(terms))
}

/// `limit(e, x, x0, dir)` for a rational or infinite `x0` and `dir` `"+"`
/// or `"-"`.
pub(crate) fn limit(e: &Expr, x: &Expr, x0: &Expr, dir: &str) -> Option<Expr> {
    if !x.is_symbol() {
        return None;
    }
    let infinite = if *x0 == s::infinity() {
        Some(one())
    } else if *x0 == s::negative_infinity() {
        Some(Rational::from(-1))
    } else if x0.is_Rational() {
        None
    } else {
        return None;
    };
    for len in LENGTHS {
        let at = match &infinite {
            Some(sign) => Laurent::monomial(sign.clone(), -1, len),
            None => {
                let mut c = vec![zero(); len + 1];
                c[0] = x0.as_rational()?;
                c[1] = Rational::from(if dir == "-" { -1 } else { 1 });
                Laurent::new(0, c)
            }
        };
        let expansion = Expansion {
            x,
            at,
            len,
            signs: true,
        };
        let l = match expansion.of(e) {
            Ok(l) => l,
            Err(Stop::More) => continue,
            Err(Stop::Other) => return None,
        };
        if l.start > 0 {
            return Some(s::zero());
        }
        let Some(lead) = l.c.first() else {
            continue;
        };
        return Some(if l.start == 0 {
            Expr::from_rational(lead)
        } else if lead.is_negative() {
            s::negative_infinity()
        } else {
            s::infinity()
        });
    }
    None
}
