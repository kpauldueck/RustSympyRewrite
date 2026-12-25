//! `evalf_table[Sum]` and `evalf_table[Product]`: `hypsum`, `evalf_sum`,
//! `evalf_prod` of `sympy.core.evalf`, with the part of mpmath's `nsum`
//! that `hypsum` uses (`method='richardson'`).

use rsympy_num::Rational;

use super::*;
use crate::concrete::{hooks, products, summations};
use crate::numbers::{float_to_rational, py_eq};
use crate::polys::poly::Poly;
use crate::univariate::{Coeffs, div_rem, gcd};

/// `prec` where Python has `float('inf')`.
fn is_inf_prec(prec: Acc) -> bool {
    prec >= INF
}

// ---------------------------------------------------------------------------
// Polynomials with rational coefficients, constant term first

fn quotient(a: &Rational, b: &Rational) -> Rational {
    a.div(b).expect("a nonzero divisor")
}

/// The value at the integer `n`, for integer coefficients.
fn eval_at(p: &[Int], n: i64) -> Int {
    p.iter()
        .rev()
        .fold(Int::from(0), |v, c| &(&v * &Int::from(n)) + c)
}

/// A quotient of successive terms, as `lambdify` makes it: the numerator
/// and the denominator have integer coefficients. (A common factor makes no
/// difference to what `hypsum` does with them.)
struct Quotient {
    num: Vec<Int>,
    den: Vec<Int>,
}

impl Quotient {
    fn new(num: &Coeffs, den: &Coeffs) -> Quotient {
        let m = num
            .iter()
            .chain(den)
            .fold(Int::from(1), |m, c| m.lcm(c.denom()));
        let ints = |p: &Coeffs| {
            let scaled = p.iter().map(|c| c * &Rational::from_int(m.clone()));
            scaled.map(|c| c.numer().clone()).collect()
        };
        Quotient {
            num: ints(num),
            den: ints(den),
        }
    }

    /// Term number `k + 1` from term number `k`.
    fn next(&self, term: &Int, k: i64) -> Int {
        floor_div(&(term * &eval_at(&self.num, k)), &eval_at(&self.den, k))
    }
}

fn floor_div(a: &Int, b: &Int) -> Int {
    a.floor_div(b).unwrap_or_else(|_| {
        raise(
            ErrorKind::ZeroDivisionError,
            "integer division or modulo by zero",
        )
    })
}

/// `check_convergence(numer, denom, n)`: `(h, g, p)` with the rate
/// `n!**h`, `g**n` or `n**p` at which the series converges.
fn check_convergence(num: &Coeffs, den: &Coeffs) -> (i64, Option<Rational>, Option<Rational>) {
    let (p, q) = (num.len(), den.len());
    let rate = q as i64 - p as i64;
    if rate != 0 {
        return (rate, None, None);
    }
    let lc = &den[q - 1];
    let constant = quotient(lc, &num[p - 1]);
    if constant.abs() != Rational::from(1) {
        return (0, Some(constant), None);
    }
    if p == 1 {
        return (0, Some(constant), Some(Rational::from(0)));
    }
    let slope = quotient(&(&den[q - 2] - &num[p - 2]), lc);
    (0, Some(constant), Some(slope))
}

/// `'%i' % x`.
fn percent_i(x: &Rational) -> Int {
    x.numer().div_rem_trunc(x.denom()).expect("a denominator").0
}

/// What is left of `hypsum` for a quotient `num/den` of successive terms
/// whose coefficients are not all rational.
fn hypsum_other(expr: &Expr, n: &Expr, num: &Expr, den: &Expr) -> ! {
    let gens = std::slice::from_ref(n);
    let degree = |e: &Expr| {
        let d = Poly::with_gens(e, gens).degree(0);
        d.unwrap_or_else(|| not_ported("hypsum of a zero quotient"))
    };
    let h = degree(den) - degree(num);
    if h < 0 {
        raise(
            ErrorKind::ValueError,
            format!("Sum diverges like (n!)^{}", -h),
        );
    }
    let at_zero = expr.subs(n, &s::zero());
    if at_zero.as_rational().is_some() {
        // (Floats, of which only the rate of convergence is worked out)
        let exact = |e: &Expr| {
            let rational = |a: &Expr| match a.as_float() {
                Some(_) => crate::numbers::float_to_rational(a),
                None => a.clone(),
            };
            let e = crate::traversal::bottom_up(e, &rational, true);
            hooks::as_rational_poly(&e, n).filter(|p| !p.is_empty())
        };
        if h == 0
            && let (Some(num), Some(den)) = (exact(num), exact(den))
        {
            let common = gcd(&num, &den);
            let (num, den) = (div_rem(&num, &common).0, div_rem(&den, &common).0);
            let one = Rational::from(1);
            if let (0, Some(g), p) = check_convergence(&num, &den) {
                if g.abs() < one {
                    raise(ErrorKind::ValueError, "Sum diverges like (c)^n");
                }
                if p.is_some_and(|p| p < one) {
                    raise(ErrorKind::ValueError, "Sum diverges like n^c");
                }
            }
        }
        not_ported("hypsum of a series with other than rational coefficients");
    }
    raise(
        ErrorKind::NotImplementedError,
        "Non rational term functionality is not implemented.",
    )
}

/// `hypsum(expr, n, start, prec)`: sums a rapidly convergent infinite
/// hypergeometric series.
pub(crate) fn hypsum(expr: &Expr, n: &Expr, start: &Int, prec: Acc) -> Mpf {
    if is_inf_prec(prec) {
        raise(ErrorKind::NotImplementedError, "does not support inf prec");
    }
    let mut prec = prec as i64;
    let mut expr = expr.clone();
    if !start.is_zero() {
        expr = expr.subs(n, &(n + Expr::integer(start.clone())));
    }
    let Some(hs) = hooks::hypersimp(&expr, n) else {
        raise(
            ErrorKind::NotImplementedError,
            "a hypergeometric series is required",
        )
    };
    // (Floats give a Poly over RR, whose exact values tell how it diverges)
    let floats = hs.atoms_where(|e| e.is_cls(C::Float));
    let inexact = !floats.is_empty();
    let hs = floats
        .iter()
        .fold(hs, |e, f| e.subs(f, &float_to_rational(f)));
    let (num, den) = hs.as_numer_denom();
    let coeffs = |e: &Expr| hooks::as_rational_poly(e, n).filter(|p| !p.is_empty());
    let (Some(num), Some(den)) = (coeffs(&num), coeffs(&den)) else {
        hypsum_other(&expr, n, &num, &den)
    };
    let common = gcd(&num, &den);
    let (num, den) = (div_rem(&num, &common).0, div_rem(&den, &common).0);
    let ratio = Quotient::new(&num, &den);
    let (h, g, p) = check_convergence(&num, &den);
    let diverges = |how: String| -> ! {
        raise(ErrorKind::ValueError, format!("Sum diverges like {how}"));
    };
    if h < 0 {
        diverges(format!("(n!)^{}", -h));
    }
    let Some(term) = expr.subs(n, &s::zero()).as_rational() else {
        raise(
            ErrorKind::NotImplementedError,
            "Non rational term functionality is not implemented.",
        )
    };
    let one = Rational::from(1);
    let first = |prec: i64| floor_div(&(term.numer() << prec as u64), term.denom());

    let exact = || {
        if inexact {
            not_ported("hypsum of terms with Floats");
        }
    };

    // Direct summation if geometric or faster
    if h > 0 || g.as_ref().is_some_and(|g| g.abs() > one) {
        exact();
        let mut term = first(prec);
        let mut sum = term.clone();
        let mut k = 0;
        while term.abs() > 5 {
            term = ratio.next(&term, k);
            sum = &sum + &term;
            k += 1;
        }
        return mlib::from_man_exp(&sum, -prec, 0, ROUND_FAST);
    }
    let g = g.expect("some at rate 0");
    let alt = g < Rational::from(0);
    if g.abs() < one {
        let r = quotient(&one, &g).abs();
        diverges(format!("({})^n", percent_i(&r)));
    }
    let p = p.expect("some for |g| = 1");
    if p < one || (p == one && !alt) {
        diverges(format!("n^{}", percent_i(&-&p)));
    }
    exact();
    // We have polynomial convergence: use Richardson extrapolation
    let mut vold = None;
    let float_prec = mlib::dps_to_prec(mlib::prec_to_dps(prec));
    loop {
        // Need to use at least quad precision because a lot of cancellation
        // might occur in the extrapolation process; we check the answer to
        // make sure that the desired precision has been reached, too.
        let prec2 = 4 * prec;
        let mut term = first(prec2);
        let mut summand = |k: i64| {
            if k > 0 {
                term = ratio.next(&term, k - 1);
            }
            mlib::from_man_exp(&term, -prec2, 0, ROUND_FAST)
        };
        let v = nsum_richardson(&mut summand, prec);
        let vf = mlib::mpf_pos(&v, float_prec, RND);
        if vold.as_ref() == Some(&vf) {
            return v;
        }
        prec += prec; // double precision each time
        vold = Some(vf);
    }
}

// ---------------------------------------------------------------------------
// mpmath

/// `nsum(f, [0, inf], method='richardson')` at the working precision
/// `prec`. `f` is called with `0, 1, 2, ...` once each.
fn nsum_richardson(f: &mut dyn FnMut(i64) -> Mpf, prec: i64) -> Mpf {
    mlib::mpf_pos(&adaptive_extrapolation(f, prec, false), prec, RND)
}

/// `nsum(f, [0, inf])` (`method='r+s'`) at the context's precision, for a
/// real `f`, which is called at the precision of the extrapolation.
pub(crate) fn nsum(f: &mut dyn FnMut(i64) -> Mpf) -> Mpf {
    let prec = mlib::ctx::prec();
    let v = mlib::ctx::workprec((prec + 10) * 4, || adaptive_extrapolation(f, prec, true));
    mlib::mpf_pos(&v, prec, RND)
}

/// `shanks(seq, table, randomized=True)`: adds to the table of the Shanks
/// transformation the rows for the new items of `seq`.
fn shanks(seq: &[Mpf], table: &mut Vec<Vec<Mpf>>, prec: i64) {
    let sub = |a: &Mpf, b: &Mpf| mlib::mpf_sub(a, b, prec, RND);
    let mut stop = seq.len() - 1;
    stop -= stop % 2;
    for i in table.len()..stop {
        let mut row: Vec<Mpf> = Vec::with_capacity(i + 1);
        for j in 0..=i {
            let (a, b) = match j {
                0 => (FZERO, sub(&seq[i + 1], &seq[i])),
                1 => (seq[i].clone(), sub(&row[0], &table[i - 1][0])),
                _ => (
                    table[i - 1][j - 2].clone(),
                    sub(&row[j - 1], &table[i - 1][j - 1]),
                ),
            };
            if b == FZERO {
                not_ported("mpmath.shanks: a random number for a zero denominator");
            }
            let q = mpf(mlib::mpf_div(&FONE, &b, prec, RND));
            row.push(mlib::mpf_add(&a, &q, prec, RND));
        }
        table.push(row);
    }
}

/// `adaptive_extrapolation(update, emfun, {'method': 'richardson'})`, or
/// with `'r+s'`.
fn adaptive_extrapolation(f: &mut dyn FnMut(i64) -> Mpf, orig: i64, mut try_shanks: bool) -> Mpf {
    let tol = mlib::mpf_shift(&FONE, 1 - orig - 10);
    let maxterms = mlib::prec_to_dps(orig) * 10;
    let prec = (orig + 10) * 4;
    let eps = mlib::mpf_shift(&FONE, 1 - prec);
    let distance = |a: &Mpf, b: &Mpf| mlib::mpf_abs(&mlib::mpf_sub(a, b, prec, RND), prec, RND);
    let mut try_richardson = true;
    let mut last_richardson_value = FZERO;
    let mut partial: Vec<Mpf> = Vec::new();
    let mut best = FZERO;
    let mut shanks_table: Vec<Vec<Mpf>> = Vec::new();
    let (mut index, mut step) = (0, 0);
    while index < maxterms {
        // Get new batch of terms
        step += 10;
        for k in index..index + step {
            let sum = partial.last().cloned().unwrap_or(FZERO);
            partial.push(mlib::mpf_add(&sum, &f(k), prec, RND));
        }
        index += step;

        // Check direct error
        best = partial[partial.len() - 1].clone();
        let mut error = distance(&best, &partial[partial.len() - 2]);
        if mlib::mpf_le(&error, &tol) {
            return best;
        }
        if try_richardson {
            let (value, maxc) = richardson(&partial, prec);
            let richardson_error = distance(&value, &last_richardson_value);
            if mlib::mpf_le(&richardson_error, &tol) {
                return value;
            }
            last_richardson_value = value.clone();
            // Unreliable due to cancellation
            if mlib::mpf_gt(&mlib::mpf_mul(&eps, &maxc, prec, RND), &tol) {
                try_richardson = false;
            }
            if mlib::mpf_lt(&richardson_error, &error) {
                error = richardson_error;
                best = value;
            }
        }
        if try_shanks {
            shanks(&partial, &mut shanks_table, prec);
            let [.., est2, maxc, est1] = shanks_table.last().expect("a row").as_slice() else {
                unreachable!("ten terms at least")
            };
            let shanks_error = distance(est1, est2);
            if mlib::mpf_le(&shanks_error, &tol) {
                return est1.clone();
            }
            let maxc = mlib::mpf_abs(maxc, prec, RND);
            if mlib::mpf_gt(&mlib::mpf_mul(&eps, &maxc, prec, RND), &tol) {
                try_shanks = false;
            }
            if mlib::mpf_lt(&shanks_error, &error) {
                best = est1.clone();
            }
        }
    }
    best
}

/// `richardson(seq)`: the limit of `seq` by Richardson extrapolation, and
/// the largest weight.
fn richardson(seq: &[Mpf], prec: i64) -> (Mpf, Mpf) {
    let at_end = |i: usize| &seq[seq.len() - i];
    let sign = |a: &Mpf, b: &Mpf| mlib::mpf_sign(&mlib::mpf_sub(a, b, prec, RND));
    let alternates = sign(at_end(1), at_end(2)) != sign(at_end(2), at_end(3));
    let seq: Vec<&Mpf> = seq.iter().step_by(if alternates { 2 } else { 1 }).collect();
    let n = seq.len() / 2 - 1;
    // The general weight is c[k] = (N+k)**N * (-1)**(k+N) / k! / (N-k)!
    let int = |i: usize| Int::from(i as i64);
    let power = |i: usize| {
        let base = mlib::from_int(&int(i), prec, RND);
        mpf(mlib::mpf_pow_int(&base, &int(n), prec, RND))
    };
    let mut top = int(n).pow(n as u64);
    if n % 2 == 1 {
        top = -top;
    }
    let factorial = mlib::from_int(&mlib::ifac(n as u64), prec, RND);
    let top = mlib::from_int(&top, 0, ROUND_FAST);
    let mut c = mpf(mlib::mpf_div(&top, &factorial, prec, RND));
    let mut maxc = FONE;
    let mut sum = FZERO;
    for k in 0..=n {
        let term = mlib::mpf_mul(&c, seq[n + k], prec, RND);
        sum = mlib::mpf_add(&sum, &term, prec, RND);
        let size = mlib::mpf_abs(&c, prec, RND);
        if mlib::mpf_gt(&size, &maxc) {
            maxc = size;
        }
        let up = Int::from(k as i64 - n as i64);
        let up = mlib::mpf_mul_int(&power(k + n + 1), &up, prec, RND);
        c = mlib::mpf_mul(&c, &up, prec, RND);
        let down = mlib::mpf_mul_int(&power(k + n), &int(k + 1), prec, RND);
        c = mpf(mlib::mpf_div(&c, &down, prec, RND));
    }
    (sum, maxc)
}

// ---------------------------------------------------------------------------
// The evaluators

/// `evalf_prod(expr, prec, options)`.
pub(super) fn evalf_prod(expr: &Expr, prec: i64, options: &mut Options) -> Res {
    let direct = expr.args()[1..].iter().all(|l| match l.args() {
        [_, a, b] => (a - b).is_Integer(),
        _ => raise(ErrorKind::IndexError, "Tuple index out of range"),
    });
    let e = if direct {
        products::doit(expr, &Hints::default())
    } else {
        expr.rewrite("Sum")
    };
    evalf_(&e, prec, options)
}

/// `evalf_sum(expr, prec, options)`.
pub(super) fn evalf_sum(expr: &Expr, prec: i64, options: &mut Options) -> Res {
    let mut expr = expr.clone();
    if options.subs.is_some() {
        expr = crate::basic::subs(&expr, options.subs_args(), false);
    }
    if !expr.is_a(Tag::ExprWithLimits) {
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'function'", expr.class_name()),
        );
    }
    let func = expr.arg(0);
    let [limit] = &expr.args()[1..] else {
        not_implemented()
    };
    let [n, a, b] = limit.args() else {
        not_implemented()
    };
    if func.is_zero() == Some(true) {
        return quad(None, None, Some(prec.into()), None);
    }
    let prec2 = prec + 10;
    let fast = catch_kind(ErrorKind::NotImplementedError, || {
        if !b.is_cls(C::Infinity) || a.is_cls(C::NegativeInfinity) {
            not_implemented();
        }
        let start = functions::core_mod::py_int(a)
            .unwrap_or_else(|| raise(ErrorKind::TypeError, "Cannot convert symbols to int"));
        if !py_eq(a, &Expr::integer(start.clone())) {
            not_implemented();
        }
        // Use fast hypergeometric summation if possible
        let mut v = hypsum(func, n, &start, prec2.into());
        let size = fastlog(Some(&v));
        let delta = Acc::from(prec) - size;
        if size < -10 {
            v = hypsum(func, n, &start, delta);
        }
        quad(Some(v), None, Some(Acc::from(prec).min(delta)), None)
    });
    if let Some(r) = fast {
        return r;
    }
    // Euler-Maclaurin summation for general series
    let eps = float_new(mlib::mpf_shift(&FONE, -prec), 53, true);
    let (mut sum, mut err) = (s::zero(), s::zero());
    for i in 1..5 {
        let m = (1 << i) * prec;
        (sum, err) = summations::euler_maclaurin(&expr, m, m, &eps, false);
        err = evalf(&err, 15);
        if err.is_cls(C::NaN) {
            not_implemented();
        }
        if ops::le(&err, &eps).truthy() {
            break;
        }
    }
    let err = fastlog(evalf_(&ops::abs(&err), 20, options).unpack().re.as_ref());
    let mut q = evalf_(&sum, prec2, options).unpack();
    q.re_acc = q.re_acc.or(Some(-err));
    q.im_acc = q.im_acc.or(Some(-err));
    Res::Quad(q)
}
