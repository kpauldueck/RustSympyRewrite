//! `mpmath.identification`: the PSLQ algorithm for integer relation
//! detection ([`pslq`]) and the constant recognition built on it
//! ([`findpoly`], [`identify`]), at the context's working precision.

use rsympy_num::Int;

use crate::ctx::{self, CtxError, CtxResult, Num, Value};
use crate::intmath::sqrt_fixed;
use crate::mpf::{MpfError, to_fixed};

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

/// The state of [`pslq`] in machine integers, which are enough at 15 digits.
/// `b` holds whole numbers, without the `prec` bits after the point, since
/// all multiples are whole. Indices are from 0. Whatever does not fit gives
/// `None`, and [`pslq`] starts again with its own numbers.
struct Small {
    n: usize,
    prec: u32,
    y: Vec<i128>,
    b: Vec<i128>,
    h: Vec<i128>,
}

/// `a*b + c*d` in two's complement, as the high and the low half.
fn sum_of_products(a: i128, b: i128, c: i128, d: i128) -> Option<(i128, u128)> {
    let ((h1, l1), (h2, l2)) = (wide_product(a, b), wide_product(c, d));
    let (low, carry) = l1.overflowing_add(l2);
    let high = h1.checked_add(h2)?.checked_add(i128::from(carry))?;
    Some((high, low))
}

/// `a*b` in two's complement, as the high and the low half.
fn wide_product(a: i128, b: i128) -> (i128, u128) {
    const LOW: u128 = u64::MAX as u128;
    let (x, y) = (a.unsigned_abs(), b.unsigned_abs());
    let (x0, x1, y0, y1) = (x & LOW, x >> 64, y & LOW, y >> 64);
    let (p00, p01, p10) = (x0 * y0, x0 * y1, x1 * y0);
    let middle = (p00 >> 64) + (p01 & LOW) + (p10 & LOW);
    let low = middle << 64 | p00 & LOW;
    // (at most 2**126)
    let high = (x1 * y1 + (p01 >> 64) + (p10 >> 64) + (middle >> 64)) as i128;
    if (a < 0) == (b < 0) {
        (high, low)
    } else {
        (!high + i128::from(low == 0), low.wrapping_neg())
    }
}

/// `v >> n`, rounded down, for `0 < n < 128`.
fn shift_down((high, low): (i128, u128), n: u32) -> Option<i128> {
    let fits = (high >> (n - 1)) == 0 || (high >> (n - 1)) == -1;
    fits.then(|| ((high as u128) << (128 - n) | low >> n) as i128)
}

impl Small {
    fn of(r: &Reduction) -> Option<Small> {
        let prec = u32::try_from(r.prec).ok().filter(|p| *p < 125)?;
        let all = |v: &[Int]| v.iter().map(Int::to_i128).collect::<Option<Vec<_>>>();
        Some(Small {
            n: r.n,
            prec,
            y: all(&r.y[1..])?,
            b: all(&r.b.a)?.into_iter().map(|b| b >> prec).collect(),
            h: all(&r.h.a)?,
        })
    }

    /// The row whose `g**(i + 1) * |H[i,i]|` is the largest, the first of
    /// equal ones.
    fn largest(&self, g: &Int, g_size: f64) -> usize {
        let n = self.n;
        let diagonal = |i: usize| self.h[i * n + i].unsigned_abs();
        let sizes = (0..n - 1).map(|i| g_size.powi(i as i32) * diagonal(i) as f64);
        let sizes = sizes.collect::<Vec<_>>();
        let most = sizes.iter().copied().fold(0.0, f64::max);
        let mut near = (0..n - 1).filter(|i| sizes[*i] >= most * (1.0 - 1e-9));
        if let (Some(m), None) = (near.next(), near.next()) {
            return m;
        }
        let (mut m, mut most) = (0, Int::from(-1));
        for i in 0..n - 1 {
            let size = (g.pow(i as u64 + 1) * Int::from(self.h[i * n + i]).abs())
                >> (u64::from(self.prec) * i as u64);
            if size > most {
                (m, most) = (i, size);
            }
        }
        m
    }

    /// The main loop.
    fn run(
        mut self,
        g: &Int,
        tol: &Int,
        maxcoeff: i64,
        maxsteps: usize,
    ) -> Option<Option<Vec<Int>>> {
        let (n, prec) = (self.n, self.prec);
        let (tol, maxcoeff) = (tol.to_i128()?, u128::try_from(maxcoeff).ok()?);
        let g_size = g.to_i128()? as f64 / (1u128 << prec) as f64;
        for _rep in 0..maxsteps {
            // Step 1
            let m = self.largest(g, g_size);
            // Step 2
            self.y.swap(m, m + 1);
            for i in 0..n {
                self.h.swap(m * n + i, (m + 1) * n + i);
                self.b.swap(i * n + m, i * n + m + 1);
            }
            // Step 3
            if m + 2 < n {
                let (hm, hm1) = (self.h[m * n + m], self.h[m * n + m + 1]);
                let square = shift_down(sum_of_products(hm, hm, hm1, hm1)?, prec)?;
                let t0 = sqrt_fixed(&Int::from(square), i64::from(prec));
                if t0.is_zero() {
                    return Some(None);
                }
                let t1 = div(Int::from(hm) << u64::from(prec), &t0).to_i128()?;
                let t2 = div(Int::from(hm1) << u64::from(prec), &t0).to_i128()?;
                for row in self.h[m * n..].chunks_mut(n) {
                    let (t3, t4) = (row[m], row[m + 1]);
                    row[m] = shift_down(sum_of_products(t1, t3, t2, t4)?, prec)?;
                    let minus = t2.checked_neg()?;
                    row[m + 1] = shift_down(sum_of_products(minus, t3, t1, t4)?, prec)?;
                }
            }
            // Step 4
            for i in m + 1..n {
                for j in (0..=(i - 1).min(m + 1)).rev() {
                    let by = self.h[j * n + j];
                    if by == 0 {
                        break;
                    }
                    // the integer nearest to H[i,j]/H[j,j]
                    let twice = by.checked_mul(2)?;
                    let up = self.h[i * n + j].checked_mul(2)?.checked_add(by)?;
                    let (q, rest) = (up.checked_div(twice)?, up % twice);
                    let t = q - i128::from(rest != 0 && (rest < 0) != (twice < 0));
                    self.reduce(i, j, t)?;
                }
            }
            for i in 0..n {
                if self.y[i].checked_abs()? < tol {
                    let column = self.b[i..].iter().step_by(n);
                    if column.clone().all(|v| v.unsigned_abs() < maxcoeff) {
                        return Some(Some(column.map(|v| Int::from(*v)).collect()));
                    }
                }
            }
            let most = self.h.iter().map(|h| h.unsigned_abs()).max()?;
            if most == 0 || (1u128 << prec) / most / 100 >= maxcoeff {
                return Some(None);
            }
        }
        Some(None)
    }

    /// [`Reduction::reduce`] with a whole `t`.
    fn reduce(&mut self, i: usize, j: usize, t: i128) -> Option<()> {
        if t == 0 {
            return Some(());
        }
        let n = self.n;
        self.y[j] = self.y[j].checked_add(t.checked_mul(self.y[i])?)?;
        for k in 0..=j {
            let by = t.checked_mul(self.h[j * n + k])?;
            self.h[i * n + k] = self.h[i * n + k].checked_sub(by)?;
        }
        for row in self.b.chunks_mut(n) {
            row[j] = row[j].checked_add(t.checked_mul(row[i])?)?;
        }
        Some(())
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
    pslq_with(x, tol, maxcoeff, maxsteps, true)
}

/// [`pslq`]; without `small` it does not try [`Small`].
fn pslq_with(
    x: &[Value],
    tol: Option<&Value>,
    maxcoeff: i64,
    maxsteps: usize,
    small: bool,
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

    let g = sqrt_fixed(&div(Int::from(4) << prec as u64, &Int::from(3)), prec);
    let fixed_prec = prec;
    let prec = prec as u64;
    // Initialization
    // step 1
    let mut r = Reduction {
        n,
        prec,
        y: x.clone(),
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
        let zero = |_| CtxError::Mpf(MpfError::ZeroDivision);
        r.y[k] = (&x[k] << prec).floor_div(&t).map_err(zero)?;
        s[k] = (&s[k] << prec).floor_div(&t).map_err(zero)?;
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
    // Main algorithm
    if small && let Some(done) = Small::of(&r).and_then(|s| s.run(&g, &tol, maxcoeff, maxsteps)) {
        return Ok(done);
    }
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
            if r.y[i].abs() < tol {
                // We are done if the coefficients are acceptable
                let vec: Vec<Int> = (1..=n)
                    .map(|j| round_fixed(r.b.at(j, i), prec) >> prec)
                    .collect();
                if vec.iter().all(|v| v.abs() < maxcoeff) {
                    return Ok(Some(vec));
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
    Ok(None)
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

    /// Machine integers find the same relations as [`Int`].
    #[test]
    fn small_pslq() {
        let mut seed = 11u64;
        let mut next = |n: u64| {
            seed = seed
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            (seed >> 33) % n
        };
        let whole = |n: u64| ctx::convert_int(&Int::from(n));
        let (mut found, mut none) = (0, 0);
        for case in 0..1500 {
            let n = 2 + next(4) as usize;
            let mut x = Vec::new();
            for _ in 0..n {
                let a = ctx::div(&whole(1 + next(500)), &whole(1 + next(50))).unwrap();
                x.push(match next(4) {
                    0 => a,
                    1 => ctx::sqrt(&a).unwrap(),
                    2 => ctx::exp(&ctx::div(&a, &whole(100)).unwrap()).unwrap(),
                    _ => ctx::neg(&a),
                });
            }
            if case % 2 == 0 {
                // a relation with small numbers
                let mut sum = ctx::mul(&x[0], &whole(1 + next(9)));
                for v in &x[1..] {
                    sum = ctx::add(&sum, &ctx::mul(v, &whole(next(12))));
                }
                x.push(ctx::div(&sum, &whole(1 + next(7))).unwrap());
            }
            let most = [10, 1000, 1 << 40][case % 3];
            let ask = |small| pslq_with(&x, None, most, 100, small).unwrap();
            let (got, want) = (ask(true), ask(false));
            assert_eq!(got, want, "{x:?}");
            *(if got.is_some() { &mut found } else { &mut none }) += 1;
        }
        assert!(found > 300 && none > 300, "{found} {none}");
    }

    #[test]
    fn wide_products() {
        let values = [
            0,
            1,
            -1,
            7,
            -9,
            i128::MAX,
            i128::MIN,
            1 << 64,
            -(1 << 90) + 5,
        ];
        let int = |v: i128| Int::from(v);
        for a in values {
            assert_eq!(int(a).to_i128(), Some(a));
            for b in values {
                for (c, d) in [(b, a), (3, -(1 << 100)), (a, 1)] {
                    let Some(sum) = sum_of_products(a, b, c, d) else {
                        continue;
                    };
                    let exact = &(&int(a) * &int(b) + &int(c) * &int(d)) >> 113;
                    assert_eq!(shift_down(sum, 113), exact.to_i128(), "{a}*{b} + {c}*{d}");
                }
            }
        }
    }
}
