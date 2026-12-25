//! `mpmath.identification`: the PSLQ algorithm for integer relation
//! detection ([`pslq`]) and the constant recognition built on it
//! ([`findpoly`], [`identify`]), at the context's working precision.

use rsympy_num::{Int, ZeroDivision};

use crate::ctx::{self, CtxError, CtxResult, Num, Value};
use crate::intmath::sqrt_fixed;
use crate::mpf::{MpfError, to_fixed};
use crate::wide::{Wide, dot_shr};

/// `round_fixed(x, prec)`: to the nearest integer.
fn round_fixed(x: &Int, prec: u64) -> Int {
    ((x + &(Int::ONE << (prec - 1))) >> prec) << prec
}

fn value_error(message: &str) -> CtxError {
    CtxError::Mpf(MpfError::Value(message.to_string()))
}

/// `ctx.mpf(x)` in fixed point.
fn fixed(x: &Value, prec: i64) -> CtxResult<Int> {
    Ok(to_fixed(&ctx::mpf(&Num::Val(x.clone()))?, prec))
}

/// `a // b` for a `b` that is not zero.
fn div(a: Int, b: &Int) -> Int {
    a.floor_div(b).expect("not zero")
}

/// A matrix of fixed-point numbers with indices from 1.
struct Matrix {
    n: usize,
    a: Vec<Int>,
}

impl Matrix {
    fn new(n: usize) -> Matrix {
        Matrix {
            n,
            a: vec![Int::ZERO; n * n],
        }
    }

    fn at(&self, i: usize, j: usize) -> &Int {
        &self.a[(i - 1) * self.n + j - 1]
    }

    fn set(&mut self, i: usize, j: usize, v: Int) {
        self.a[(i - 1) * self.n + j - 1] = v;
    }

    /// `M[i,j] += (t*M[k,l] >> prec)`, or `-=`.
    fn add_multiple(&mut self, to: (usize, usize), t: &Int, by: (usize, usize), prec: u64) {
        let v = self.at(to.0, to.1) + &((t * self.at(by.0, by.1)) >> prec);
        self.set(to.0, to.1, v);
    }

    fn sub_multiple(&mut self, to: (usize, usize), t: &Int, by: (usize, usize), prec: u64) {
        let v = self.at(to.0, to.1) - &((t * self.at(by.0, by.1)) >> prec);
        self.set(to.0, to.1, v);
    }

    fn swap(&mut self, a: (usize, usize), b: (usize, usize)) {
        let n = self.n;
        self.a
            .swap((a.0 - 1) * n + a.1 - 1, (b.0 - 1) * n + b.1 - 1);
    }
}

/// The state of [`pslq`] that a reduction step changes. Indices are from 1,
/// as in Bailey's description of the algorithm.
struct Reduction {
    n: usize,
    prec: u64,
    y: Vec<Int>,
    b: Matrix,
    h: Matrix,
}

impl Reduction {
    fn new(x: &[Int], fixed_prec: i64) -> Result<Reduction, ZeroDivision> {
        let (n, prec) = (x.len() - 1, fixed_prec as u64);
        // Initialization
        // step 1
        let mut r = Reduction {
            n,
            prec,
            y: x.to_vec(),
            b: Matrix::new(n),
            h: Matrix::new(n),
        };
        for i in 1..=n {
            r.b.set(i, i, Int::ONE << prec);
        }
        // step 2
        let mut s = vec![Int::ZERO; n + 1];
        for k in 1..=n {
            let t: Int = x[k..].iter().map(|xj| (xj * xj) >> prec).sum();
            s[k] = sqrt_fixed(&t, fixed_prec);
        }
        let t = s[1].clone();
        for k in 1..=n {
            r.y[k] = (&x[k] << prec).floor_div(&t)?;
            s[k] = (&s[k] << prec).floor_div(&t)?;
        }
        // step 3
        for i in 1..=n {
            if i < n && !s[i].is_zero() {
                r.h.set(i, i, div(&s[i + 1] << prec, &s[i]));
            }
            for j in 1..i {
                let sjj1 = &s[j] * &s[j + 1];
                if !sjj1.is_zero() {
                    let v = (-(&r.y[i] * &r.y[j])) << prec;
                    r.h.set(i, j, div(v, &sjj1));
                }
            }
        }
        // step 4
        for i in 2..=n {
            for j in (1..i).rev() {
                // t = floor(H[i,j]/H[j,j] + 0.5)
                if !r.h.at(j, j).is_zero() {
                    let t = round_fixed(&div(r.h.at(i, j) << prec, r.h.at(j, j)), prec);
                    r.reduce(i, j, &t);
                }
            }
        }
        Ok(r)
    }

    /// The main algorithm.
    fn search(mut self, g: &Int, tol: &Int, maxcoeff: i64, maxsteps: usize) -> Option<Vec<Int>> {
        let r = &mut self;
        let (n, prec, fixed_prec) = (r.n, r.prec, r.prec as i64);
        for _rep in 0..maxsteps {
            // Step 1
            let mut m = 0;
            let mut szmax = Int::from(-1);
            for i in 1..n {
                let sz = (g.pow(i as u64) * r.h.at(i, i).abs()) >> (prec * (i as u64 - 1));
                if sz > szmax {
                    m = i;
                    szmax = sz;
                }
            }
            // Step 2
            r.y.swap(m, m + 1);
            for i in 1..=n {
                r.h.swap((m, i), (m + 1, i));
                r.b.swap((i, m), (i, m + 1));
            }
            // Step 3
            if m + 2 <= n {
                let (hm, hm1) = (r.h.at(m, m).clone(), r.h.at(m, m + 1).clone());
                let t0 = sqrt_fixed(&((&hm * &hm + &hm1 * &hm1) >> prec), fixed_prec);
                // A zero element probably indicates that the precision has been
                // exhausted.
                if t0.is_zero() {
                    break;
                }
                let t1 = div(hm << prec, &t0);
                let t2 = div(hm1 << prec, &t0);
                for i in m..=n {
                    let (t3, t4) = (r.h.at(i, m).clone(), r.h.at(i, m + 1).clone());
                    r.h.set(i, m, (&t1 * &t3 + &t2 * &t4) >> prec);
                    r.h.set(i, m + 1, (-(&t2 * &t3) + &t1 * &t4) >> prec);
                }
            }
            // Step 4
            for i in m + 1..=n {
                for j in (1..=(i - 1).min(m + 1)).rev() {
                    // Precision probably exhausted
                    let Ok(q) = (r.h.at(i, j) << prec).floor_div(r.h.at(j, j)) else {
                        break;
                    };
                    r.reduce(i, j, &round_fixed(&q, prec));
                }
            }
            for i in 1..=n {
                // Maybe we are done?
                if r.y[i].abs() < *tol {
                    // We are done if the coefficients are acceptable
                    let vec: Vec<Int> = (1..=n)
                        .map(|j| round_fixed(r.b.at(j, i), prec) >> prec)
                        .collect();
                    if vec.iter().all(|v| v.abs() < maxcoeff) {
                        return Some(vec);
                    }
                }
            }
            // Calculate a lower bound for the norm.
            let recnorm = r.h.a.iter().map(Int::abs).max().expect("not empty");
            if recnorm.is_zero() {
                break; // norm = ctx.inf
            }
            let norm = div(Int::ONE << (2 * prec), &recnorm) >> prec;
            if div(norm, &Int::from(100)) >= maxcoeff {
                break;
            }
        }
        None
    }

    /// Subtracts the multiple `t` of row `j` from row `i`. (mpmath also keeps
    /// a matrix `A` that it never reads.)
    fn reduce(&mut self, i: usize, j: usize, t: &Int) {
        let prec = self.prec;
        self.y[j] = &self.y[j] + &((t * &self.y[i]) >> prec);
        for k in 1..=j {
            self.h.sub_multiple((i, k), t, (j, k), prec);
        }
        for k in 1..=self.n {
            self.b.add_multiple((k, j), t, (k, i), prec);
        }
    }
}

/// [`Reduction`] with numbers of a fixed size, for at most [`Small::PREC`]
/// bits. The multiples of a reduction step are whole numbers, and so are the
/// entries of `B`: they are kept without their factor `2**prec`.
struct Small {
    n: usize,
    prec: u32,
    /// (`y` and `H` have at most `prec + 10` bits, so that all products
    /// fit.)
    y: Vec<Wide>,
    b: Vec<i128>,
    h: Vec<Wide>,
    tol: Wide,
    /// The powers of `g`, exactly and as doubles for `g = 2**prec`.
    g: Vec<(Int, f64)>,
}

impl Small {
    const PREC: u64 = 180;

    fn new(r: &Reduction, g: &Int, tol: &Int) -> Option<Small> {
        if r.prec > Small::PREC {
            return None;
        }
        let limit = r.prec as u32 + 10;
        let wide = |v: &[Int]| -> Option<Vec<Wide>> {
            v.iter()
                .map(|x| Wide::from_int(x).filter(|w| w.bits() <= limit))
                .collect()
        };
        let b = r.b.a.iter().map(|x| {
            let x = x >> r.prec;
            Some(i128::from(x.as_i64()?))
        });
        let one = 2f64.powi(r.prec as i32);
        let ratio = g.to_f64()? / one;
        Some(Small {
            n: r.n,
            prec: r.prec as u32,
            y: wide(&r.y)?,
            b: b.collect::<Option<_>>()?,
            h: wide(&r.h.a)?,
            tol: wide(std::slice::from_ref(tol))?[0],
            g: (0..r.n as u64)
                .map(|i| (g.pow(i), ratio.powi(i as i32)))
                .collect(),
        })
    }

    /// The place of the entry `(i, j)`.
    fn at(&self, i: usize, j: usize) -> usize {
        (i - 1) * self.n + j - 1
    }

    /// The row in which `g**i*abs(H[i,i])` is largest, the first of them.
    fn largest(&self) -> usize {
        let exact = |i: usize| {
            let size = self.h[self.at(i, i)].abs().to_int();
            (&self.g[i].0 * &size) >> (u64::from(self.prec) * (i as u64 - 1))
        };
        let about = |i: usize| self.g[i].1 * self.h[self.at(i, i)].abs().to_f64();
        let mut m = 1;
        for i in 2..self.n {
            let (old, new) = (about(m), about(i));
            let clear = (old - new).abs() > 1e-9 * old.max(new) + 1e6;
            if if clear {
                new > old
            } else {
                exact(i) > exact(m)
            } {
                m = i;
            }
        }
        m
    }

    /// `floor(H[i,j]/H[j,j] + 1/2)` for a diagonal entry that is not zero,
    /// or `None` if it is too large.
    fn multiple(&self, i: usize, j: usize) -> Option<i64> {
        let (mut a, mut b) = (self.h[self.at(i, j)], self.h[self.at(j, j)]);
        if b.is_negative() {
            (a, b) = (a.neg(), b.neg());
        }
        let about = (a.to_f64() / b.to_f64() + 0.5).floor();
        if about.abs() > 1e9 {
            return None;
        }
        let mut t = about as i64;
        // 0 <= 2*(a - t*b) + b < 2*b
        let rest = a.sub(b.times(t));
        let mut rest = rest.add(rest).add(b);
        let twice = b.add(b);
        while rest.is_negative() {
            rest = rest.add(twice);
            t -= 1;
        }
        while !rest.lt(twice) {
            rest = rest.sub(twice);
            t += 1;
        }
        Some(t)
    }

    fn reduce(&mut self, i: usize, j: usize, t: i64) -> Option<()> {
        let limit = self.prec + 10;
        let fits = |w: Wide| (w.bits() <= limit).then_some(w);
        self.y[j] = fits(self.y[j].add(self.y[i].times(t)))?;
        for k in 1..=j {
            let (to, by) = (self.at(i, k), self.at(j, k));
            self.h[to] = fits(self.h[to].sub(self.h[by].times(t)))?;
        }
        for k in 1..=self.n {
            let (to, by) = (self.at(k, j), self.at(k, i));
            let more = self.b[by].checked_mul(i128::from(t))?;
            self.b[to] = self.b[to].checked_add(more)?;
        }
        Some(())
    }

    /// [`Reduction::search`], or `None` if a number gets too large.
    fn search(mut self, maxcoeff: i64, maxsteps: usize) -> Option<Option<Vec<Int>>> {
        let (n, prec) = (self.n, self.prec);
        let one = Wide::from_int(&(Int::ONE << u64::from(prec)))?;
        let hundredfold = maxcoeff.checked_mul(100)?;
        for _ in 0..maxsteps {
            // Step 1
            let m = self.largest();
            // Step 2
            self.y.swap(m, m + 1);
            for i in 1..=n {
                let (row, next) = (self.at(m, i), self.at(m + 1, i));
                self.h.swap(row, next);
                let (col, next) = (self.at(i, m), self.at(i, m + 1));
                self.b.swap(col, next);
            }
            // Step 3
            if m + 2 <= n {
                let (hm, hm1) = (self.h[self.at(m, m)], self.h[self.at(m, m + 1)]);
                let t0 = dot_shr(hm, hm, hm1, hm1, prec).to_int();
                let t0 = sqrt_fixed(&t0, i64::from(prec));
                if t0.is_zero() {
                    break;
                }
                let part = |x: Wide| Wide::from_int(&div(x.to_int() << u64::from(prec), &t0));
                let (t1, t2) = (part(hm)?, part(hm1)?);
                for i in m..=n {
                    let (p, q) = (self.at(i, m), self.at(i, m + 1));
                    let (t3, t4) = (self.h[p], self.h[q]);
                    if t3.bits().max(t4.bits()) > prec + 10 {
                        return None;
                    }
                    self.h[p] = dot_shr(t1, t3, t2, t4, prec);
                    self.h[q] = dot_shr(t2.neg(), t3, t1, t4, prec);
                }
            }
            // Step 4
            for i in m + 1..=n {
                for j in (1..=(i - 1).min(m + 1)).rev() {
                    if self.h[self.at(j, j)].is_zero() {
                        break;
                    }
                    let t = self.multiple(i, j)?;
                    if t != 0 {
                        self.reduce(i, j, t)?;
                    }
                }
            }
            for i in 1..=n {
                if self.y[i].abs().lt(self.tol) {
                    let row = (1..=n).map(|j| self.b[self.at(j, i)]);
                    if row.clone().all(|v| v.unsigned_abs() < maxcoeff as u128) {
                        return Some(Some(row.map(Int::from).collect()));
                    }
                }
            }
            // 2**prec // recnorm // 100 >= maxcoeff
            let mut recnorm = Wide::ZERO;
            for h in &self.h {
                let size = h.abs();
                if recnorm.lt(size) {
                    recnorm = size;
                }
            }
            if recnorm.bits() > prec + 10 {
                return None;
            }
            if recnorm.is_zero() || !one.lt(recnorm.times(hundredfold)) {
                break;
            }
        }
        Some(None)
    }
}

/// `ctx.pslq(x, tol, maxcoeff, maxsteps)`: integers `c` with
/// `|sum(c[k]*x[k])| < tol` and `max(|c[k]|) < maxcoeff`, or `None`.
pub fn pslq(
    x: &[Value],
    tol: Option<&Value>,
    maxcoeff: i64,
    maxsteps: usize,
) -> CtxResult<Option<Vec<Int>>> {
    let n = x.len();
    if n < 2 {
        return Err(value_error("n cannot be less than 2"));
    }
    // At too low precision, the algorithm becomes meaningless
    let prec = ctx::prec();
    if prec < 53 {
        return Err(value_error("prec cannot be less than 53"));
    }
    let tol = match tol {
        None => {
            let target = (prec as f64 * 0.75) as i64;
            ctx::pow_int(&ctx::convert_int(&Int::from(2)), &Int::from(-target))?
        }
        Some(tol) => tol.clone(),
    };
    let extra = 60;
    let prec = prec + extra;
    let Value::Mpf(tol) = &tol else {
        return Err(CtxError::Attribute("no to_fixed".to_string()));
    };
    let tol = to_fixed(tol, prec);
    if tol.is_zero() {
        return Err(CtxError::Assertion("tol".to_string()));
    }

    // Convert to fixed-point numbers. The first one is a dummy, for 1-based
    // indexing.
    let mut xs = vec![Int::ZERO];
    for xk in x {
        xs.push(fixed(xk, prec)?);
    }
    let x = xs;

    // Sanity check on magnitudes
    let minx = x[1..].iter().map(Int::abs).min().expect("two or more");
    if minx.is_zero() {
        return Err(value_error("PSLQ requires a vector of nonzero numbers"));
    }
    if minx < div(tol.clone(), &Int::from(100)) {
        return Ok(None);
    }

    relation(&x, &tol, prec, maxcoeff, maxsteps).map_err(|_| CtxError::Mpf(MpfError::ZeroDivision))
}

/// The search of [`pslq`], for numbers and a tolerance in fixed point.
/// (`x[0]` is not used.)
pub fn relation(
    x: &[Int],
    tol: &Int,
    fixed_prec: i64,
    maxcoeff: i64,
    maxsteps: usize,
) -> Result<Option<Vec<Int>>, ZeroDivision> {
    let g = sqrt_fixed(
        &div(Int::from(4) << fixed_prec as u64, &Int::from(3)),
        fixed_prec,
    );
    let start = Reduction::new(x, fixed_prec)?;
    if let Some(small) = Small::new(&start, &g, tol)
        && let Some(found) = small.search(maxcoeff, maxsteps)
    {
        return Ok(found);
    }
    Ok(start.search(&g, tol, maxcoeff, maxsteps))
}

/// `ctx.findpoly(x, n)`: the coefficients of an integer polynomial of degree
/// at most `n` with the root `x`, or `None`.
pub fn findpoly(x: &Value, n: usize) -> CtxResult<Option<Vec<Int>>> {
    let x = Value::Mpf(ctx::mpf(&Num::Val(x.clone()))?);
    if n < 1 {
        return Err(value_error("n cannot be less than 1"));
    }
    if !ctx::truthy(&x) {
        return Ok(Some(vec![Int::ONE, Int::ZERO]));
    }
    let mut xs = vec![ctx::one()];
    for i in 1..=n {
        xs.push(ctx::pow_int(&x, &Int::from(i))?);
        if let Some(mut a) = pslq(&xs, None, 1000, 100)? {
            a.reverse();
            return Ok(Some(a));
        }
    }
    Ok(None)
}

/// `fracgcd(p, q)`: `p/q` in lowest terms.
fn fracgcd(p: &Int, q: &Int) -> CtxResult<(Int, Int)> {
    ctx::mpq_reduce(p, q)
}

/// `pslqstring(r, constants)`: `r[0]*x + r[1]*c1 + ... == 0` solved for `x`.
fn pslqstring(r: &[Int], constants: &[(Value, String)]) -> CtxResult<String> {
    let mut s = Vec::new();
    for (p, (_, name)) in r[1..].iter().zip(constants) {
        if p.is_zero() {
            continue;
        }
        let (num, den) = fracgcd(&-p, &r[0])?;
        let number = match (den.is_one(), num.is_positive()) {
            (true, true) => num.to_string(),
            (true, false) => format!("({num})"),
            (false, _) => format!("({num}/{den})"),
        };
        s.push(match name.as_str() {
            "1" => number,
            name => format!("{number}*{name}"),
        });
    }
    let s = s.join(" + ");
    Ok(if s.is_empty() {
        "0".to_string()
    } else if s.contains(['+', '*']) {
        format!("({s})")
    } else {
        s
    })
}

/// `prodstring(r, constants)`: the same for a product of powers.
fn prodstring(r: &[Int], constants: &[(Value, String)]) -> CtxResult<Option<String>> {
    let (mut num, mut den) = (Vec::new(), Vec::new());
    for (p, (_, name)) in r[1..].iter().zip(constants) {
        if p.is_zero() {
            continue;
        }
        let (a, b) = fracgcd(&-p, &r[0])?;
        let abs = a.abs();
        let t = if !b.is_one() {
            format!("{name}**({abs}/{b})")
        } else if abs.is_one() {
            name.clone()
        } else {
            format!("{name}**{abs}")
        };
        (if a.is_negative() { &mut den } else { &mut num }).push(t);
    }
    let (num, den) = (num.join("*"), den.join("*"));
    Ok(match (num.is_empty(), den.is_empty()) {
        (false, false) => Some(format!("({num})/({den})")),
        (false, true) => Some(num),
        (true, false) => Some(format!("1/({den})")),
        (true, true) => None,
    })
}

/// `quadraticstring(ctx, t, a, b, c)`: the root of `a + b*x + c*x**2` that
/// is nearer to `t`.
fn quadraticstring(t: &Value, a: &Int, b: &Int, c: &Int) -> CtxResult<String> {
    let (mut a, mut b, mut c) = (a.clone(), b.clone(), c.clone());
    if c.is_negative() {
        (a, b, c) = (-a, -b, -c);
    }
    let four = &Int::from(4);
    let disc = &b * &b - four * &a * &c;
    let (minus_b, c2) = (-&b, &c * &Int::from(2));
    let sqrt = ctx::sqrt(&ctx::convert_int(&disc))?;
    let (vb, vc) = (ctx::convert_int(&minus_b), ctx::convert_int(&c2));
    let u1 = ctx::div(&ctx::add(&vb, &sqrt), &vc)?;
    let u2 = ctx::div(&ctx::sub(&vb, &sqrt), &vc)?;
    let distance = |u: &Value| ctx::abs(&ctx::sub(u, t));
    let plus = ctx::lt(&distance(&u1), &distance(&u2))?;
    let disc0 = -(four * &a * &c);
    Ok(match (plus, b.is_zero()) {
        (true, false) => format!("(({minus_b}+sqrt({disc}))/{c2})"),
        (true, true) => format!("(sqrt({disc0})/{c2})"),
        (false, false) => format!("(({minus_b}-sqrt({disc}))/{c2})"),
        (false, true) => format!("(-sqrt({disc0})/{c2})"),
    })
}

type Transform = (fn(&Value, &Value) -> CtxResult<Value>, &'static str, bool);

fn square(x: &Value) -> CtxResult<Value> {
    ctx::pow_int(x, &Int::from(2))
}

/// `ctx.exp(x)`, for a transformation of [`identify`]: infinity or 0 where
/// the exponent of the result is out of range. (`identify` skips values
/// that are that large or small.)
fn exp(x: &Value) -> CtxResult<Value> {
    let limit = ctx::ldexp(&ctx::one(), 60)?;
    if !ctx::isfinite(x) || ctx::le(&ctx::abs(x), &limit)? {
        return ctx::exp(x);
    }
    let zero = ctx::convert_int(&Int::ZERO);
    Ok(if ctx::gt(x, &zero)? {
        Value::Mpf(crate::FINF)
    } else {
        zero
    })
}

/// `identification.transforms`: `y = f(x, c)`, the inverse function
/// `x = f(y, c)`, and whether the transformation is redundant when `c = 1`.
const TRANSFORMS: [Transform; 27] = [
    (|x, c| Ok(ctx::mul(x, c)), "$y/$c", false),
    (|x, c| ctx::div(x, c), "$c*$y", true),
    (|x, c| ctx::div(c, x), "$c/$y", false),
    (|x, c| square(&ctx::mul(x, c)), "sqrt($y)/$c", false),
    (|x, c| square(&ctx::div(x, c)?), "$c*sqrt($y)", true),
    (|x, c| square(&ctx::div(c, x)?), "$c/sqrt($y)", false),
    (
        |x, c| Ok(ctx::mul(c, &square(x)?)),
        "sqrt($y)/sqrt($c)",
        true,
    ),
    (|x, c| ctx::div(&square(x)?, c), "sqrt($c)*sqrt($y)", true),
    (|x, c| ctx::div(c, &square(x)?), "sqrt($c)/sqrt($y)", true),
    (|x, c| ctx::sqrt(&ctx::mul(x, c)), "$y**2/$c", false),
    (|x, c| ctx::sqrt(&ctx::div(x, c)?), "$c*$y**2", true),
    (|x, c| ctx::sqrt(&ctx::div(c, x)?), "$c/$y**2", false),
    (|x, c| Ok(ctx::mul(c, &ctx::sqrt(x)?)), "$y**2/$c**2", true),
    (|x, c| ctx::div(&ctx::sqrt(x)?, c), "$c**2*$y**2", true),
    (|x, c| ctx::div(c, &ctx::sqrt(x)?), "$c**2/$y**2", true),
    (|x, c| exp(&ctx::mul(x, c)), "log($y)/$c", false),
    (|x, c| exp(&ctx::div(x, c)?), "$c*log($y)", true),
    (|x, c| exp(&ctx::div(c, x)?), "$c/log($y)", false),
    (|x, c| Ok(ctx::mul(c, &exp(x)?)), "log($y/$c)", true),
    (|x, c| ctx::div(&exp(x)?, c), "log($c*$y)", true),
    (|x, c| ctx::div(c, &exp(x)?), "log($c/$y)", false),
    (|x, c| ctx::ln(&ctx::mul(x, c)), "exp($y)/$c", false),
    (|x, c| ctx::ln(&ctx::div(x, c)?), "$c*exp($y)", true),
    (|x, c| ctx::ln(&ctx::div(c, x)?), "$c/exp($y)", false),
    (|x, c| Ok(ctx::mul(c, &ctx::ln(x)?)), "exp($y/$c)", true),
    (|x, c| ctx::div(&ctx::ln(x)?, c), "exp($c*$y)", true),
    (|x, c| ctx::div(c, &ctx::ln(x)?), "exp($c/$y)", false),
];

/// The options of [`identify`].
#[derive(Clone, Debug)]
pub struct IdentifyOptions {
    /// The `constants`: formulas and their values. (Python sorts them by
    /// name if they are given as a dict.)
    pub constants: Vec<(String, Value)>,
    /// `None` (or 0) for `eps**0.7`.
    pub tol: Option<Num>,
    pub maxcoeff: i64,
    /// Whether to go on after the first solution.
    pub full: bool,
}

impl Default for IdentifyOptions {
    fn default() -> Self {
        IdentifyOptions {
            constants: Vec::new(),
            tol: None,
            maxcoeff: 1000,
            full: false,
        }
    }
}

/// `ctx.identify(x, constants, tol, maxcoeff, full)`: formulas for the real
/// number `x`, shortest first; at most one unless `full`.
pub fn identify(x: &Value, options: &IdentifyOptions) -> CtxResult<Vec<String>> {
    let x = Value::Mpf(ctx::mpf(&Num::Val(x.clone()))?);
    let zero = ctx::convert_int(&Int::ZERO);
    // Further along, x will be assumed positive
    if !ctx::truthy(&x) {
        return Ok(vec!["0".to_string()]);
    }
    if ctx::lt(&x, &zero)? {
        let sol = identify(&ctx::neg(&x), options)?;
        return Ok(sol.iter().map(|s| format!("-({s})")).collect());
    }

    let tol = match &options.tol {
        Some(tol) if ctx::truthy(&ctx::convert(tol)?) => ctx::mpf(tol)?,
        _ => {
            // ctx.eps**0.7
            let eps = ctx::CtxConstant::Eps.value();
            match ctx::pow(&eps, &ctx::convert(&Num::Float(0.7))?)? {
                Value::Mpf(v) => v,
                Value::Mpc(_) => unreachable!("a power of a positive number"),
            }
        }
    };
    let tol = Value::Mpf(tol);
    let m = options.maxcoeff;

    // We always want to find at least rational terms
    let mut constants = vec![(ctx::one(), "1".to_string())];
    for (name, v) in &options.constants {
        constants.push((Value::Mpf(ctx::mpf(&Num::Val(v.clone()))?), name.clone()));
    }

    let mut solutions = Vec::new();
    let small = |v: &[Int]| v.iter().all(|u| u.abs() <= m);
    let with_values = |first: Value, others: &[(Value, String)]| {
        let mut v = vec![first];
        v.extend(others.iter().map(|(a, _)| a.clone()));
        v
    };

    // PSLQ with simple algebraic and functional transformations
    for (ft, ftn, red) in TRANSFORMS {
        for (c, cn) in &constants {
            if red && cn == "1" {
                continue;
            }
            let t = ft(&x, c)?;
            // Prevent exponential transforms from wreaking havoc
            let size = ctx::abs(&t);
            if ctx::gt(&size, &ctx::convert_int(&Int::from(m * m)))? || ctx::lt(&size, &tol)? {
                continue;
            }
            // Linear combination of base constants
            let r = pslq(&with_values(t.clone(), &constants), Some(&tol), m, 100)?;
            let mut s = None;
            if let Some(r) = r.filter(|r| small(r) && !r[0].is_zero()) {
                s = Some(pslqstring(&r, &constants)?);
            } else {
                // Quadratic algebraic numbers
                let q = pslq(&[ctx::one(), t.clone(), square(&t)?], Some(&tol), m, 100)?;
                if let Some(q) = q.filter(|q| small(q) && !q[2].is_zero()) {
                    s = Some(quadraticstring(&t, &q[0], &q[1], &q[2])?);
                }
            }
            if let Some(s) = s {
                let s = ftn.replace("$y", &s);
                solutions.push(if cn == "1" && ftn.contains("/$c") {
                    s.replace("/$c", "")
                } else {
                    s.replace("$c", cn)
                });
                if !options.full {
                    return Ok(solutions);
                }
            }
        }
    }

    // Check for a direct multiplicative formula
    if !ctx::eq(&x, &ctx::one()) {
        // Allow fractional powers of fractions
        let ilogs = [2, 3, 5, 7].map(|i| (i, ctx::ln(&ctx::convert_int(&Int::from(i)))));
        let mut logs = Vec::new();
        for (i, log) in ilogs {
            logs.push((log?, i.to_string()));
        }
        // Watch out for existing fractional powers of fractions
        let mut others = Vec::new();
        for (a, s) in &constants {
            let log = ctx::ln(a)?;
            let mut known = false;
            for (i, _) in &logs {
                known |= findpoly(&ctx::div(&log, i)?, 1)?.is_some();
            }
            if !known {
                others.push((log, s.clone()));
            }
        }
        logs.extend(others);
        let r = pslq(&with_values(ctx::ln(&x)?, &logs), Some(&tol), m, 100)?;
        if let Some(r) = r.filter(|r| small(r) && !r[0].is_zero()) {
            solutions.extend(prodstring(&r, &logs)?);
        }
    }
    solutions.sort_by_key(|s| s.chars().count());
    Ok(solutions)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The search with numbers of a fixed size finds what the plain one does.
    #[test]
    fn small_like_plain() {
        let mut seed = 5_u64;
        let mut next = || {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            seed >> 11
        };
        let (mut used, mut found) = (0, 0);
        for round in 0..400 {
            let n = 2 + round % 5;
            let prec = [113_u64, 143, 163, 180][round / 5 % 4];
            let mut number = || {
                let x = (0..4).fold(Int::ZERO, |x, _| (x << 53) + Int::from(next()));
                (x >> 212) + ((Int::from(next()) << (prec - 50)) + Int::from(next()))
            };
            let mut x: Vec<Int> = (0..=n).map(|_| number()).collect();
            if round % 3 > 0 {
                // a relation with small coefficients
                let sum: Int = x[1..n].iter().enumerate().fold(Int::ZERO, |s, (k, x)| {
                    s + x * &Int::from((round * (k + 3)) % 23) - x * &Int::from(11)
                });
                x[n] = div(sum, &Int::from(round % 7 + 1));
                if x[n].is_zero() {
                    x[n] = Int::ONE << (prec - 1);
                }
            }
            let tol = Int::ONE << (prec / 2);
            let g = sqrt_fixed(&div(Int::from(4) << prec, &Int::from(3)), prec as i64);
            let start = || Reduction::new(&x, prec as i64).expect("no zeros");
            let plain = start().search(&g, &tol, 1000, 100);
            let small = Small::new(&start(), &g, &tol).and_then(|s| s.search(1000, 100));
            if let Some(small) = small {
                used += 1;
                assert_eq!(small, plain, "round {round}");
                found += usize::from(plain.is_some());
            }
        }
        assert!(used > 350 && found > 150, "{used} {found}");
    }
}
