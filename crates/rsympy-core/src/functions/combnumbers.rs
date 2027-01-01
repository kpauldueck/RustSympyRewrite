//! `sympy.functions.combinatorial.numbers`: the number functions
//! (`fibonacci` to `motzkin`) and the number-theoretic ones
//! (`divisor_sigma`, `legendre_symbol`, `totient`, ...).
//!
//! Not ported: some rewrites to `Sum` and `Product`, and `divisor_sigma`
//! with a symbolic `k` (polys' `cancel`).

use rsympy_num::HashMap;
use std::cell::RefCell;

use rsympy_mpf::ctx as mp;
use rsympy_ntheory::{FactorOpts, factorint};
use rsympy_num::{Int, Rational};

use crate::add::add;
use crate::assume::fuzzy_not;
use crate::concrete::with_limits;
use crate::containers::tuple;
use crate::error::{ErrorKind, catch_kind, not_ported, raise};
use crate::expand::expand_mul;
use crate::expr::Expr;
use crate::facts::Fact;
use crate::functions::exponential::argument_index_error;
use crate::functions::factorials::{binomial, factorial, int, minus_one_to, no, small, sqrt, yes};
use crate::functions::gamma::{digamma_of, gamma, mpmath_arg, polygamma};
use crate::functions::named_polys::poly_expr;
use crate::functions::piecewise::piecewise;
use crate::functions::special::zetas::polylog;
use crate::functions::special::{evalfs, sum_over};
use crate::functions::zeta::{zeta, zeta1};
use crate::functions::{Head, Hints, call, cos, default_eval_is, eval_evalf_of, log, rewrite, sin};
use crate::generated::ClassId as C;
use crate::numbers::{float_from_f64, number_int, py_eq, s};
use crate::ops::{self, reflected};
use crate::polys::specialpolys::{Family, named_poly};
use crate::relational::{equality, is_gt, is_le, is_lt};
use crate::symbol::dummy;

/// A zero-sized head for each class of this module.
pub struct NumberHead(pub C);

/// `harmonic(n)`.
pub fn harmonic(n: &Expr) -> Expr {
    call(C::Harmonic, vec![n.clone()])
}

/// `harmonic(n, m)`.
pub fn harmonic_m(n: &Expr, m: &Expr) -> Expr {
    call(C::Harmonic, vec![n.clone(), m.clone()])
}

/// `bernoulli(n)` or `bernoulli(n, x)`.
pub fn bernoulli(n: &Expr, x: Option<&Expr>) -> Expr {
    call(C::Bernoulli, with_optional(n, x))
}

/// `genocchi(n)` or `genocchi(n, x)`.
fn genocchi(n: &Expr, x: Option<&Expr>) -> Expr {
    call(C::Genocchi, with_optional(n, x))
}

fn with_optional(n: &Expr, x: Option<&Expr>) -> Vec<Expr> {
    std::iter::once(n).chain(x).cloned().collect()
}

fn fibonacci(n: Int) -> Expr {
    call(C::Fibonacci, vec![int(n)])
}

/// `int(n)` for a Number.
fn number_to_int(n: &Expr) -> Int {
    number_int(n)
        .unwrap_or_else(|| raise(ErrorKind::TypeError, format!("Cannot convert {n:?} to int")))
}

/// The argument of a rewrite method that takes only `n`: a TypeError for a
/// polynomial's two.
fn only(args: &[Expr]) -> &Expr {
    if args.len() > 1 {
        raise(
            ErrorKind::TypeError,
            "takes 2 positional arguments but 3 were given",
        );
    }
    &args[0]
}

/// The symbol `x` the polynomial families are built in before `subs`.
fn sym() -> Expr {
    crate::symbol::symbol("x")
}

impl Head for NumberHead {
    fn class_id(&self) -> C {
        self.0
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let n = &args[0];
        let x = args.get(1);
        match self.0 {
            C::Fibonacci => fibonacci_eval(n, x),
            C::Lucas => {
                if n.is_cls(C::Infinity) {
                    Some(s::infinity())
                } else {
                    n.is_Integer()
                        .then(|| fibonacci(&n.p() + 1) + fibonacci(&n.p() - 1))
                }
            }
            C::Tribonacci => tribonacci_eval(n, x),
            C::Bernoulli => bernoulli_eval(n, x),
            C::Bell => bell_eval(n, x, args.get(2)),
            C::Harmonic => harmonic_eval(n, x),
            C::Euler => euler_eval(n, x),
            C::CatalanNumber => catalan_eval(n),
            C::Genocchi => genocchi_eval(n, x),
            C::Andre => andre_eval(n),
            C::Partition => partition_eval(n),
            C::Motzkin => motzkin_eval(n),
            C::DivisorSigma => divisor_sigma_eval(n, &x.cloned().unwrap_or_else(s::one)),
            C::UdivisorSigma => udivisor_sigma_eval(n, &x.cloned().unwrap_or_else(s::one)),
            C::LegendreSymbol | C::JacobiSymbol | C::KroneckerSymbol => {
                symbol_eval(self.0, n, &args[1])
            }
            C::Mobius => mobius_eval(n),
            C::Primenu | C::Primeomega => prime_count_eval(self.0, n),
            C::Totient | C::ReducedTotient => totient_eval(self.0, n),
            C::Primepi => primepi_eval(n),
            _ => unreachable!("NumberHead({:?})", self.0),
        }
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        match self.0 {
            C::CatalanNumber => catalan_eval_is(e, fact),
            C::Genocchi => genocchi_eval_is(e, fact),
            C::Andre => andre_eval_is(e, fact),
            C::Partition => match e.handler_owner(fact) {
                Some("partition._eval_is_positive") => {
                    yes(e.arg(0).is_nonnegative()).then_some(true)
                }
                _ => default_eval_is(e, fact),
            },
            _ => default_eval_is(e, fact),
        }
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        match self.0 {
            C::Harmonic => {
                if argindex != 1 {
                    argument_index_error(e, argindex);
                }
                let n = e.arg(0);
                let m = e.args().get(1).cloned().unwrap_or_else(s::one);
                &m * zeta(&(&m + 1), &(n + 1))
            }
            // (catalan ignores argindex)
            C::CatalanNumber => {
                let n = e.arg(0);
                call(C::CatalanNumber, vec![n.clone()])
                    * (digamma_of(&(n + s::half())) - digamma_of(&(n + 2)) + log(&int(4)))
            }
            _ => crate::functions::default_fdiff(self, e, argindex),
        }
    }

    fn eval_mod(&self, e: &Expr, q: &Expr) -> Option<Expr> {
        if self.0 == C::Partition {
            // Ramanujan's congruences
            for (p, rem) in [(5, 4), (7, 5), (11, 6)] {
                if py_eq(q, &int(p)) && py_eq(&ops::rem(e.arg(0), q), &int(rem)) {
                    return Some(s::zero());
                }
            }
        }
        None
    }

    fn eval_evalf(&self, e: &Expr, prec: i64) -> Option<Expr> {
        match self.0 {
            C::Bernoulli | C::Harmonic | C::Euler | C::CatalanNumber | C::Genocchi | C::Andre => {
                if !e.args().iter().all(Expr::is_number) {
                    return None;
                }
                own_evalf(self.0, e, prec)
            }
            _ => crate::functions::default_eval_evalf(self, e, prec),
        }
    }
}

/// The `_eval_evalf` methods of this module, for number arguments.
fn own_evalf(cls: C, e: &Expr, prec: i64) -> Option<Expr> {
    let value = |i: usize| e.args().get(i).map(|a| mpmath_arg(a, prec));
    let finish = |r: mp::CtxResult<mp::Value>| {
        let v = r.unwrap_or_else(|e| crate::error::raise_ctx(e));
        Some(crate::evalf::from_mpmath(&v, prec))
    };
    let is = |v: &mp::Value, n: i64| mp::eq(v, &mp::convert_int(&Int::from(n)));
    let nonneg_int =
        |v: &mp::Value| mp::isint(v, false) && matches!(v, mp::Value::Mpf(m) if m.sign == 0);
    match cls {
        C::Bernoulli => {
            let n = value(0).expect("n");
            let x = value(1).unwrap_or_else(mp::one);
            mp::workprec(prec, || {
                if is(&n, 0) {
                    finish(Ok(mp::one()))
                } else if is(&n, 1) {
                    let half = mp::mpf(&mp::Num::Float(0.5)).expect("a float");
                    finish(Ok(mp::sub(&x, &mp::Value::Mpf(half))))
                } else if nonneg_int(&n) && is(&x, 1) {
                    finish(rsympy_mpf::ctx_gamma::bernoulli(&n))
                } else {
                    Some(evalfs::bernoulli(e, prec))
                }
            })
        }
        C::Harmonic => {
            let n = value(0).expect("n");
            let m = value(1).unwrap_or_else(mp::one);
            if mp::isint(&n, false) && matches!(&n, mp::Value::Mpf(v) if v.sign == 1) {
                return Some(s::nan());
            }
            mp::workprec(prec, || {
                if is(&m, 1) {
                    finish(mp::harmonic(&n))
                } else {
                    Some(evalfs::harmonic(e, prec))
                }
            })
        }
        C::Euler => {
            let m = value(0).expect("m");
            let x = value(1);
            mp::workprec(prec, || {
                if nonneg_int(&m) && x.is_none() {
                    let i = rsympy_mpf::to_int(&m.real(), None).expect("an integer");
                    let v = euler_number(small(&i, "euler"));
                    let v = rsympy_mpf::from_int(&v, prec, rsympy_mpf::Rnd::Nearest);
                    finish(Ok(mp::Value::Mpf(v)))
                } else if let (true, Some(x)) = (is(&m, -1), &x) {
                    let half = mp::Value::Mpf(rsympy_mpf::FHALF);
                    let one = mp::one();
                    let psi = |v: &mp::Value| mp::digamma(&mp::mul(v, &half));
                    finish(psi(&mp::add(x, &one)).and_then(|a| Ok(mp::sub(&a, &psi(x)?))))
                } else if is(&m, -1) {
                    // mp.pi * 2**m
                    finish(mp::ldexp(&mp::CtxConstant::Pi.value(), -1))
                } else {
                    Some(evalfs::euler(e, prec))
                }
            })
        }
        C::CatalanNumber | C::Genocchi => {
            let rule = if cls == C::Genocchi {
                "bernoulli"
            } else {
                "gamma"
            };
            eval_evalf_of(&rewrite(e, rule, true, &Hints::default()), prec)
        }
        _ => Some(evalfs::andre(e, prec)),
    }
}

// ---------------------------------------------------------------------------
// Fibonacci, Lucas and tribonacci numbers

/// `fibonacci.eval(n, sym)`.
fn fibonacci_eval(n: &Expr, x: Option<&Expr>) -> Option<Expr> {
    if n.is_cls(C::Infinity) {
        return Some(s::infinity());
    }
    if !n.is_Integer() {
        return None;
    }
    let n = n.p();
    let Some(x) = x else {
        if n.is_negative() {
            return Some(minus_one_to(&int(&n + 1)) * fibonacci(-n));
        }
        return Some(int(rsympy_mpf::ifib(&n)));
    };
    if !n.is_positive() {
        raise(
            ErrorKind::ValueError,
            "Fibonacci polynomials are defined only for positive integer indices.",
        );
    }
    // prev[-2] + x*prev[-1]
    let p = recurrence(
        small(&n, "a Fibonacci polynomial") as usize - 1,
        vec![vec![1], vec![0, 1]],
        &[(1, 1), (2, 0)],
    );
    Some(poly_expr(&p, &sym()).subs(&sym(), x))
}

/// The `n`th polynomial of a linear recurrence: `p_n` is the sum over
/// `rule` of `x**shift * p_(n - back)`.
fn recurrence(n: usize, start: Vec<Vec<i64>>, rule: &[(usize, usize)]) -> Vec<Rational> {
    let q = |v: &Int| Rational::from_int(v.clone());
    let mut prev: Vec<Vec<Int>> = start
        .into_iter()
        .map(|p| p.into_iter().map(Int::from).collect())
        .collect();
    while prev.len() <= n {
        let mut next: Vec<Int> = Vec::new();
        for &(back, shift) in rule {
            for (i, c) in prev[prev.len() - back].iter().enumerate() {
                if next.len() <= i + shift {
                    next.resize(i + shift + 1, Int::ZERO);
                }
                next[i + shift] = &next[i + shift] + c;
            }
        }
        prev.push(next);
    }
    prev[n].iter().map(q).collect()
}

/// `tribonacci.eval(n, sym)`.
fn tribonacci_eval(n: &Expr, x: Option<&Expr>) -> Option<Expr> {
    if n.is_cls(C::Infinity) {
        return Some(s::infinity());
    }
    if !n.is_Integer() {
        return None;
    }
    if n.p().is_negative() {
        raise(
            ErrorKind::ValueError,
            "Tribonacci polynomials are defined only for non-negative integer indices.",
        );
    }
    let n = small(&n.p(), "tribonacci") as usize;
    if let Some(x) = x {
        let p = recurrence(
            n,
            vec![vec![0], vec![1], vec![0, 0, 1]],
            &[(3, 0), (2, 1), (1, 2)],
        );
        return Some(poly_expr(&p, &sym()).subs(&sym(), x));
    }
    let mut t = [Int::ZERO, Int::ONE, Int::ONE];
    for _ in 0..n {
        let next = &(&t[0] + &t[1]) + &t[2];
        t.rotate_left(1);
        t[2] = next;
    }
    Some(int(t[0].clone()))
}

/// `fibonacci._eval_rewrite_as_sqrt(n)`.
pub(crate) fn fibonacci_rewrite_sqrt(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let n = only(args);
    let r5 = sqrt(&int(5));
    let a = ops::pow(&(s::one() + &r5), n);
    let b = ops::pow(&(-&r5 + 1), n);
    Some(ops::pow(&int(2), &-n) * r5 * (a - b) / 5)
}

/// `fibonacci._eval_rewrite_as_GoldenRatio(n)`.
pub(crate) fn fibonacci_rewrite_golden_ratio(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let (n, g) = (only(args), s::golden_ratio());
    let num = ops::pow(&g, n) - s::one() / ops::pow(&-&g, n);
    Some(num / (int(2) * g - 1))
}

/// `fibonacci._eval_rewrite_as_tractable(n)`.
pub(crate) fn fibonacci_rewrite_tractable(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let gn = ops::pow(&s::golden_ratio(), only(args));
    Some((&gn - cos(&(s::pi() * only(args))) / &gn) / sqrt(&int(5)))
}

/// `lucas._eval_rewrite_as_sqrt(n)`.
pub(crate) fn lucas_rewrite_sqrt(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let n = &args[0];
    let r5 = sqrt(&int(5));
    let a = ops::pow(&(s::one() + &r5), n);
    let b = ops::pow(&(-&r5 + 1), n);
    Some(ops::pow(&int(2), &-n) * (a + b))
}

/// `cbrt(x)`.
fn cbrt(x: &Expr) -> Expr {
    ops::pow(x, &Expr::rational(1, 3))
}

/// `tribonacci._eval_rewrite_as_sqrt(n)`.
pub(crate) fn tribonacci_rewrite_sqrt(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let n1 = only(args) + 1;
    let two = int(2);
    let w = (s::imaginary_unit() * sqrt(&int(3)) + -1) / 2;
    let w2 = ops::pow(&w, &two);
    let r33 = sqrt(&int(33)) * 3;
    let (p, m) = (cbrt(&(&r33 + 19)), cbrt(&(int(19) - &r33)));
    let a = (s::one() + &p + &m) / 3;
    let b = (s::one() + &w * &p + &w2 * &m) / 3;
    let c = (s::one() + &w2 * &p + &w * &m) / 3;
    let t = |x: &Expr, y: &Expr, z: &Expr| ops::pow(x, &n1) / ((x - y) * (x - z));
    Some(t(&a, &b, &c) + t(&b, &a, &c) + t(&c, &a, &b))
}

/// `tribonacci._eval_rewrite_as_TribonacciConstant(n)`.
pub(crate) fn tribonacci_rewrite_constant(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let b = cbrt(&(int(102) * sqrt(&int(33)) + 586));
    let tn = int(3) * &b * ops::pow(&s::tribonacci_constant(), only(args))
        / (ops::pow(&b, &int(2)) - int(2) * &b + 4);
    Some(call(C::Floor, vec![tn + s::half()]))
}

// ---------------------------------------------------------------------------
// Bernoulli, Euler, Genocchi and Andre numbers

thread_local! {
    /// `bernoulli._cache` and `bernoulli._highest`, by `n mod 6`.
    static BERNOULLI: RefCell<(HashMap<i64, Rational>, HashMap<i64, i64>)> = RefCell::new({
        let r = |p: i64, q: i64| Rational::new(p.into(), q.into()).expect("q != 0");
        (
            HashMap::from_iter([(0, r(1, 1)), (1, r(1, 2)), (2, r(1, 6)), (4, r(-1, 30))]),
            HashMap::from_iter([(0, 0), (1, 1), (2, 2), (4, 4)]),
        )
    });
}

/// The Bernoulli number of `bernoulli.eval` for an int `n <= 500`
/// (`_calc_bernoulli` with its cache, wrong for the odd `n > 1` that only a
/// Float can bring here; `n % 6` of 3 or 5 is a `KeyError`).
fn bernoulli_number(n: i64) -> Rational {
    let q = |v: Int| Rational::from_int(v);
    if n > 1 && n % 2 == 1 && rsympy_num::fixes::on() {
        return q(Int::ZERO);
    }
    let case = n.rem_euclid(6);
    let highest = BERNOULLI.with(|b| b.borrow().1.get(&case).copied());
    let Some(highest) = highest else {
        raise(ErrorKind::KeyError, case.to_string());
    };
    let mut i = highest + 6;
    while i < n + 6 {
        // _calc_bernoulli(i)
        let mut sum = q(Int::ZERO);
        let mut a = binomial(&int(i + 3), &int(i - 6)).p();
        for j in 1..=i / 6 {
            let b = BERNOULLI.with(|b| b.borrow().0[&(i - 6 * j)].clone());
            sum = &sum + &(&q(a.clone()) * &b);
            // Avoid computing each binomial coefficient from scratch
            for k in i - 6 - 6 * j + 1..=i - 6 * j {
                a = &a * &Int::from(k);
            }
            let d = (6 * j + 4..=6 * j + 9).fold(Int::ONE, |d, k| &d * &Int::from(k));
            a = a.floor_div(&d).expect("d > 0");
        }
        let third = |d: i64| Rational::new(Int::from(i + 3), Int::from(d)).expect("d != 0");
        let v = if i % 6 == 4 {
            &-third(6) - &sum
        } else {
            &third(3) - &sum
        };
        let v = v
            .div(&q(binomial(&int(i + 3), &int(i)).p()))
            .expect("a binomial");
        BERNOULLI.with(|b| {
            let mut b = b.borrow_mut();
            b.0.insert(i, v);
            b.1.insert(case, i);
        });
        i += 6;
    }
    BERNOULLI.with(|b| b.borrow().0[&n].clone())
}

/// `bernoulli.eval(n, x)`.
fn bernoulli_eval(n: &Expr, x: Option<&Expr>) -> Option<Expr> {
    if x.is_some_and(|x| x.is_cls(C::One)) {
        return Some(bernoulli(n, None));
    } else if yes(n.is_zero()) {
        return Some(s::one());
    } else if no(n.is_integer()) || no(n.is_nonnegative()) {
        return x
            .is_some_and(|x| x.is_Integer() && !x.p().is_positive())
            .then(s::nan);
    }
    let Some(x) = x else {
        // Bernoulli numbers
        if n.is_cls(C::One) {
            return Some(s::half());
        } else if yes(n.is_odd()) && yes((n - 1).is_positive()) {
            return Some(s::zero());
        } else if n.is_Number() {
            let n = small(&number_to_int(n), "bernoulli");
            if n > 500 {
                // Use mpmath for enormous Bernoulli numbers
                let (p, q) = rsympy_mpf::bernfrac(n);
                return Some(Expr::rational(p, q));
            }
            return Some(Expr::from_rational(&bernoulli_number(n)));
        }
        return None;
    };
    // Bernoulli polynomials
    n.is_Number().then(|| {
        let n = small(&number_to_int(n), "a Bernoulli polynomial");
        named_poly(n, Family::Bernoulli, Some(x), &[]).as_expr()
    })
}

/// `bernoulli._eval_rewrite_as_zeta(n, x=1)`.
pub(crate) fn bernoulli_rewrite_zeta(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let n = &args[0];
    let x = args.get(1).cloned().unwrap_or_else(s::one);
    Some(piecewise(vec![
        (s::one(), equality(n, &s::zero())),
        (-n * zeta(&(s::one() - n), &x), s::true_()),
    ]))
}

/// The Euler number `E_n`: `mp.eulernum(n, exact=True)`.
fn euler_number(n: i64) -> Int {
    if n % 2 == 1 {
        return Int::ZERO;
    }
    // The Seidel triangle gives |E_n|: each row is the running sum of the
    // previous one, reversed.
    let mut row = vec![Int::ONE];
    for _ in 0..n {
        let mut next = vec![Int::ZERO];
        for v in row.iter().rev() {
            let sum = next.last().expect("not empty") + v;
            next.push(sum);
        }
        row = next;
    }
    let v = row.pop().expect("not empty");
    if n % 4 == 2 { -v } else { v }
}

/// `euler.eval(n, x)`.
fn euler_eval(n: &Expr, x: Option<&Expr>) -> Option<Expr> {
    if yes(n.is_zero()) {
        return Some(s::one());
    } else if n.is_cls(C::NegativeOne) {
        let Some(x) = x else {
            return Some(s::pi() / 2);
        };
        return Some(digamma_of(&((x + 1) / 2)) - digamma_of(&(x / 2)));
    } else if no(n.is_integer()) || no(n.is_nonnegative()) {
        return None;
    }
    let Some(x) = x else {
        // Euler numbers
        if yes(n.is_odd()) && yes(n.is_positive()) {
            return Some(s::zero());
        } else if n.is_Number() {
            if n.is_cls(C::NaN) {
                // (int() of an mpf here)
                raise(ErrorKind::ValueError, "cannot convert inf or nan to int");
            }
            return Some(int(euler_number(small(&number_to_int(n), "euler"))));
        }
        return None;
    };
    // Euler polynomials
    if !n.is_Number() {
        return None;
    }
    let n = small(&number_to_int(n), "an Euler polynomial");
    if let Some((re, im)) = crate::evalf::pure_complex(x, true) {
        let parts = [&re, &im];
        if parts.iter().all(|a| a.is_Float() || a.is_Integer())
            && parts.iter().any(|a| a.is_Float())
        {
            return Some(evalfs::euler_poly_at(n, &re, &im));
        }
    }
    Some(named_poly(n, Family::Euler, Some(x), &[]).as_expr())
}

/// `euler._eval_rewrite_as_genocchi(n, x)`.
pub(crate) fn euler_rewrite_genocchi(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let n = &args[0];
    let n1 = n + 1;
    let at = equality(n, &s::negative_one());
    Some(match args.get(1) {
        None => {
            let g = genocchi(&n1, Some(&s::half()));
            piecewise(vec![
                (s::pi() / 2, at),
                (-ops::pow(&int(2), n) * g / &n1, s::true_()),
            ])
        }
        Some(x) => piecewise(vec![
            (digamma_of(&((x + 1) / 2)) - digamma_of(&(x / 2)), at),
            (-genocchi(&n1, Some(x)) / &n1, s::true_()),
        ]),
    })
}

/// `2 * (1 - S(2)**n) * bernoulli(n)`.
fn genocchi_from_bernoulli(n: &Expr) -> Expr {
    int(2) * (s::one() - ops::pow(&int(2), n)) * bernoulli(n, None)
}

/// `genocchi.eval(n, x)`.
fn genocchi_eval(n: &Expr, x: Option<&Expr>) -> Option<Expr> {
    if x.is_some_and(|x| x.is_cls(C::One)) {
        return Some(genocchi(n, None));
    } else if no(n.is_integer()) || no(n.is_nonnegative()) {
        return None;
    }
    let Some(x) = x else {
        // Genocchi numbers
        if yes(n.is_odd()) && yes((n - 1).is_positive()) {
            return Some(s::zero());
        }
        return n.is_Number().then(|| genocchi_from_bernoulli(n));
    };
    // Genocchi polynomials
    n.is_Number().then(|| {
        let n = small(&number_to_int(n), "a Genocchi polynomial");
        named_poly(n, Family::Genocchi, Some(x), &[]).as_expr()
    })
}

/// `genocchi._eval_rewrite_as_dirichlet_eta(n, x)`.
pub(crate) fn genocchi_rewrite_eta(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let n = &args[0];
    let x = args.get(1).cloned().unwrap_or_else(s::one);
    Some(int(-2) * n * call(C::DirichletEta, vec![s::one() - n, x]))
}

/// `genocchi._eval_rewrite_as_bernoulli(n, x=1)`.
pub(crate) fn genocchi_rewrite_bernoulli(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let n = &args[0];
    let x = args.get(1).cloned().unwrap_or_else(s::one);
    if py_eq(&x, &s::one()) && yes(n.is_integer()) && yes(n.is_nonnegative()) {
        return Some(genocchi_from_bernoulli(n));
    }
    // (the default x is the int 1, so (x + 1)/2 is the float 1.0)
    let half = match args.get(1) {
        Some(x) => (x + 1) / 2,
        None => float_from_f64(1.0),
    };
    let b = bernoulli(n, Some(&half));
    Some(int(2) * (bernoulli(n, Some(&x)) - ops::pow(&int(2), n) * b))
}

/// The `_eval_is_*` methods of `genocchi`.
fn genocchi_eval_is(e: &Expr, fact: Fact) -> Option<bool> {
    let Some(owner) = e.handler_owner(fact).filter(|o| o.starts_with("genocchi.")) else {
        return default_eval_is(e, fact);
    };
    if e.args().len() > 1 && !py_eq(e.arg(1), &s::one()) {
        return None;
    }
    let n = e.arg(0);
    if owner == "genocchi._eval_is_prime" {
        // only G_6 = -3 and G_8 = 17 are prime,
        // but SymPy does not consider negatives as prime
        // so only n=8 is tested
        return (n - 8).is_zero();
    }
    if !(yes(n.is_integer()) && yes(n.is_nonnegative())) {
        return None;
    }
    let above_one = || (n - 1).is_positive();
    match owner {
        "genocchi._eval_is_integer" => Some(true),
        "genocchi._eval_is_negative" => {
            if yes(n.is_odd()) {
                fuzzy_not(above_one())
            } else {
                (n / 2).is_odd()
            }
        }
        "genocchi._eval_is_positive" => {
            if yes(n.is_zero()) || yes(n.is_odd()) {
                Some(false)
            } else {
                (n / 2).is_even()
            }
        }
        "genocchi._eval_is_even" => {
            if yes(n.is_even()) {
                n.is_zero()
            } else {
                above_one()
            }
        }
        "genocchi._eval_is_odd" => {
            if yes(n.is_even()) {
                fuzzy_not(n.is_zero())
            } else {
                fuzzy_not(above_one())
            }
        }
        o => not_ported(o),
    }
}

/// `andre.eval(n)`.
fn andre_eval(n: &Expr) -> Option<Expr> {
    if n.is_cls(C::NaN) || n.is_cls(C::Infinity) {
        return Some(n.clone());
    }
    if yes(n.is_zero()) {
        return Some(s::one());
    } else if py_eq(n, &s::negative_one()) {
        return Some(-log(&int(2)));
    } else if py_eq(n, &int(-2)) {
        return Some(int(-2) * s::catalan());
    } else if n.is_Integer() {
        if !n.p().is_negative() && n.p().is_even() {
            return Some(ops::abs(&call(C::Euler, vec![n.clone()])));
        } else if n.p().is_odd() {
            let m = -n - 1;
            let num = s::one() - ops::pow(&int(2), &m);
            let c = num / ops::pow(&int(4), &m);
            return Some(ops::pow(&s::imaginary_unit(), &m) * c * zeta1(&-n));
        }
    }
    None
}

/// `andre._eval_rewrite_as_polylog(s)`.
pub(crate) fn andre_rewrite_polylog(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let (n1, m) = (&args[0] + 1, -&args[0]);
    let i = s::imaginary_unit();
    Some(ops::pow(&-&i, &n1) * polylog(&m, &i) + ops::pow(&i, &n1) * polylog(&m, &-&i))
}

/// `andre._eval_rewrite_as_zeta(s)`.
pub(crate) fn andre_rewrite_zeta(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let s1 = &args[0] + 1;
    let head = int(2) * gamma(&s1) / ops::pow(&(int(2) * s::pi()), &s1);
    let z = |p: i64| zeta(&s1, &Expr::rational(p, 4));
    Some(head * (z(1) - cos(&(s::pi() * &args[0])) * z(3)))
}

/// The `_eval_is_*` methods of `andre`.
fn andre_eval_is(e: &Expr, fact: Fact) -> Option<bool> {
    let n = e.arg(0);
    match e.handler_owner(fact) {
        Some("andre._eval_is_integer") => {
            (yes(n.is_integer()) && yes(n.is_nonnegative())).then_some(true)
        }
        Some("andre._eval_is_positive") => yes(n.is_nonnegative()).then_some(true),
        _ => default_eval_is(e, fact),
    }
}

// ---------------------------------------------------------------------------
// Bell and Catalan numbers, partitions, Motzkin numbers

/// The Touchard polynomial of degree `n` (`bell._bell_poly(n)`), constant
/// term first: its coefficients are the Stirling numbers of the second kind.
fn stirling2_row(n: i64) -> Vec<Rational> {
    let mut row = vec![Int::ONE];
    for _ in 0..n {
        let mut next = vec![Int::ZERO; row.len() + 1];
        for (k, c) in row.iter().enumerate() {
            next[k] = &next[k] + &(c * &Int::from(k as i64));
            next[k + 1] = &next[k + 1] + c;
        }
        row = next;
    }
    row.into_iter().map(Rational::from_int).collect()
}

/// `bell._bell_incomplete_poly(n, k, symbols)`.
fn bell_incomplete(n: i64, k: i64, symbols: &[Expr]) -> Expr {
    if n < 0 || k < 0 {
        // (SymPy's recursion never reaches 0)
        raise(
            ErrorKind::RecursionError,
            "maximum recursion depth exceeded",
        );
    }
    if n == 0 && k == 0 {
        return s::one();
    } else if n == 0 || k == 0 {
        return s::zero();
    }
    let mut sum = s::zero();
    let mut a = s::one();
    for m in 1..n - k + 2 {
        let b = bell_incomplete(n - m, k - 1, symbols);
        let sym = symbols
            .get(m as usize - 1)
            .unwrap_or_else(|| raise(ErrorKind::IndexError, "tuple index out of range"));
        sum = sum + &a * b * sym;
        a = a * (n - m) / m;
    }
    expand_mul(&sum, true)
}

/// `bell.eval(n, k_sym, symbols)`.
fn bell_eval(n: &Expr, k_sym: Option<&Expr>, symbols: Option<&Expr>) -> Option<Expr> {
    if n.is_cls(C::Infinity) {
        if k_sym.is_none() {
            return Some(s::infinity());
        }
        raise(ErrorKind::ValueError, "Bell polynomial is not defined");
    }
    if yes(n.is_negative()) || no(n.is_integer()) {
        raise(ErrorKind::ValueError, "a non-negative integer expected");
    }
    if !n.is_Integer() {
        return None;
    }
    let n = small(&n.p(), "bell");
    let Some(k_sym) = k_sym else {
        let sum = stirling2_row(n)
            .iter()
            .fold(Int::ZERO, |a, c| &a + c.numer());
        return Some(int(sum));
    };
    let Some(symbols) = symbols else {
        return Some(poly_expr(&stirling2_row(n), &sym()).subs(&sym(), k_sym));
    };
    let Some(k) = crate::functions::core_mod::py_int(k_sym) else {
        raise(ErrorKind::TypeError, "Cannot convert symbols to int")
    };
    if !symbols.is_cls(C::Tuple) {
        not_ported("bell.eval: symbols that are not a Tuple");
    }
    Some(bell_incomplete(n, small(&k, "bell"), symbols.args()))
}

/// `4**n*gamma(n + S.Half)/(gamma(S.Half)*gamma(n + 2))`.
fn catalan_gamma(n: &Expr) -> Expr {
    let half = s::half();
    ops::pow(&int(4), n) * gamma(&(n + &half)) / (gamma(&half) * gamma(&(n + 2)))
}

/// `catalan._eval_rewrite_as_hyper(n)`.
pub(crate) fn catalan_rewrite_hyper(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let n = &args[0];
    Some(crate::functions::special::hyper::hyper(
        &[s::one() - n, -n],
        &[int(2)],
        &s::one(),
    ))
}

/// `catalan.eval(n)`.
fn catalan_eval(n: &Expr) -> Option<Expr> {
    if (n.is_Integer() && !n.p().is_negative()) || (yes(n.is_noninteger()) && yes(n.is_negative()))
    {
        return Some(catalan_gamma(n));
    }
    if yes(n.is_integer()) && yes(n.is_negative()) {
        let n1 = n + 1;
        if yes(n1.is_negative()) {
            return Some(s::zero());
        }
        if yes(n1.is_zero()) {
            return Some(Expr::rational(-1, 2));
        }
    }
    None
}

/// The `_eval_is_*` methods of `catalan`.
fn catalan_eval_is(e: &Expr, fact: Fact) -> Option<bool> {
    let n = e.arg(0);
    let v = match e.handler_owner(fact) {
        Some("catalan._eval_is_integer") => yes(n.is_integer()) && yes(n.is_nonnegative()),
        Some("catalan._eval_is_positive") => yes(n.is_nonnegative()),
        Some("catalan._eval_is_composite") => yes(n.is_integer()) && yes((n - 3).is_positive()),
        _ => return default_eval_is(e, fact),
    };
    v.then_some(true)
}

/// `catalan._eval_rewrite_as_binomial(n)`.
pub(crate) fn catalan_rewrite_binomial(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let n = &args[0];
    Some(binomial(&(int(2) * n), n) / (n + 1))
}

/// `catalan._eval_rewrite_as_factorial(n)`.
pub(crate) fn catalan_rewrite_factorial(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let n = &args[0];
    Some(factorial(&(int(2) * n)) / (factorial(&(n + 1)) * factorial(n)))
}

/// `catalan._eval_rewrite_as_Product(n)`.
pub(crate) fn catalan_rewrite_product(e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let n = &args[0];
    if !(yes(n.is_integer()) && yes(n.is_nonnegative())) {
        return Some(e.clone());
    }
    let k = dummy(Some("k"), &[(Fact::Integer, true), (Fact::Positive, true)]);
    let limit = tuple(vec![k.clone(), int(2), n.clone()]);
    Some(with_limits(C::Product, &((n + &k) / &k), &[limit]))
}

/// `bell._eval_rewrite_as_Sum(n, k_sym=None, symbols=None)`: Dobinski's
/// formula.
pub(crate) fn bell_rewrite_sum(e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let n = &args[0];
    if args.len() > 1 || !yes(n.is_nonnegative()) {
        return Some(e.clone());
    }
    let k = dummy(
        Some("k"),
        &[(Fact::Integer, true), (Fact::Nonnegative, true)],
    );
    let limit = tuple(vec![k.clone(), s::zero(), s::infinity()]);
    let sum = with_limits(C::Sum, &(ops::pow(&k, n) / factorial(&k)), &[limit]);
    Some(int(1) / s::exp1() * sum)
}

/// `euler._eval_rewrite_as_Sum(n, x=None)`.
pub(crate) fn euler_rewrite_sum(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let n = &args[0];
    let integer = |name| dummy(Some(name), &[(Fact::Integer, true)]);
    let Some(x) = args.get(1) else {
        if !yes(n.is_even()) {
            return None;
        }
        let (k, j) = (integer("k"), integer("j"));
        let i = s::imaginary_unit();
        let last = int(2) * (n / 2) + 1;
        let term = binomial(&k, &j) * (minus_one_to(&j) * ops::pow(&(&k - int(2) * &j), &last))
            / (ops::pow(&int(2), &k) * ops::pow(&i, &k) * &k);
        let inner = with_limits(C::Sum, &term, &[tuple(vec![j, s::zero(), k.clone()])]);
        let outer = with_limits(C::Sum, &inner, &[tuple(vec![k, s::one(), last])]);
        return Some(i * outer);
    };
    if !x.truthy() {
        return None;
    }
    let k = integer("k");
    let term = binomial(n, &k) * crate::functions::call(C::Euler, vec![k.clone()])
        / ops::pow(&int(2), &k)
        * ops::pow(&(x - s::half()), &(n - &k));
    let limit = tuple(vec![k, s::zero(), n.clone()]);
    Some(with_limits(C::Sum, &term, &[limit]))
}

/// `catalan._eval_rewrite_as_gamma(n)`.
pub(crate) fn catalan_rewrite_gamma(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    Some(catalan_gamma(&args[0]))
}

/// `partition.eval(n)`.
fn partition_eval(n: &Expr) -> Option<Expr> {
    if no(n.is_integer()) {
        raise(ErrorKind::TypeError, "n should be an integer");
    }
    if yes(n.is_negative()) {
        return Some(s::zero());
    }
    if yes(n.is_zero()) || n.is_cls(C::One) {
        return Some(s::one());
    }
    if !n.is_Integer() {
        return None;
    }
    Some(int(super::partitions::partition(&n.p())))
}

/// `motzkin.eval(n)`.
fn motzkin_eval(n: &Expr) -> Option<Expr> {
    if !n.is_Integer() || n.p().is_negative() {
        raise(
            ErrorKind::ValueError,
            "The provided number must be a positive integer",
        );
    }
    // (`_motzkin(-1)` is the last value cached so far: 1 in a new process)
    let n = small(&n.p(), "motzkin") - 1;
    let (mut a, mut b) = (Int::ONE, Int::ONE);
    for i in 2..=n {
        let t = &(&Int::from(2 * i + 1) * &b) + &(&Int::from(3 * i - 3) * &a);
        a = std::mem::replace(&mut b, t.floor_div(&Int::from(i + 2)).expect("i + 2 > 0"));
    }
    Some(int(b))
}

// ---------------------------------------------------------------------------
// harmonic numbers

/// `sum(1/k**m for k in range(lo, hi))` as an unreduced fraction.
fn power_sum(lo: i64, hi: i64, m: u64) -> (Int, Int) {
    if hi - lo <= 1 {
        return if hi > lo {
            (Int::ONE, Int::from(lo).pow(m))
        } else {
            (Int::ZERO, Int::ONE)
        };
    }
    let mid = lo + (hi - lo) / 2;
    let ((a, b), (c, d)) = (power_sum(lo, mid, m), power_sum(mid, hi, m));
    (&(&a * &d) + &(&c * &b), &b * &d)
}

/// `harmonic.eval(n, m)`.
fn harmonic_eval(n: &Expr, m: Option<&Expr>) -> Option<Expr> {
    if m.is_some_and(|m| m.is_cls(C::One)) {
        return Some(harmonic(n));
    }
    let m = m.cloned().unwrap_or_else(s::one);
    if yes(n.is_zero()) {
        return Some(s::zero());
    } else if yes(m.is_zero()) {
        return Some(n.clone());
    } else if n.is_cls(C::Infinity) {
        if yes(m.is_negative()) {
            return Some(s::nan());
        } else if yes(is_le(&m, &s::one())) {
            return Some(s::infinity());
        } else if yes(is_gt(&m, &s::one())) {
            return Some(zeta1(&m));
        }
    } else if m.is_Integer() && !m.p().is_positive() {
        let k = s::one() - &m;
        return Some((bernoulli(&k, Some(&(n + 1))) - bernoulli(&k, None)) / &k);
    } else if n.is_Integer() {
        if n.p().is_negative() && (no(m.is_integer()) || no(m.is_nonpositive())) {
            return Some(if m.is_cls(C::One) {
                s::complex_infinity()
            } else {
                s::nan()
            });
        }
        if !n.p().is_negative() {
            let n = small(&n.p(), "harmonic");
            if m.is_Integer() {
                let (p, q) = power_sum(1, n + 1, small(&m.p(), "harmonic") as u64);
                return Some(Expr::rational(p, q));
            }
            let minus_m = -&m;
            return Some(add((1..=n).map(|k| ops::pow(&int(k), &minus_m)).collect()));
        }
    }
    None
}

/// `harmonic._eval_rewrite_as_polygamma(n, m=S.One)`.
pub(crate) fn harmonic_rewrite_polygamma(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let n1 = &args[0] + 1;
    let m = args.get(1).cloned().unwrap_or_else(s::one);
    if !(yes(m.is_integer()) && yes(m.is_positive())) {
        return None;
    }
    let first = digamma_of(&n1) + s::euler_gamma();
    let m1 = &m - 1;
    let second = minus_one_to(&m) * (polygamma(&m1, &s::one()) - polygamma(&m1, &n1)) / gamma(&m);
    Some(piecewise(vec![
        (first, equality(&m, &s::one())),
        (second, s::true_()),
    ]))
}

/// `harmonic._eval_rewrite_as_digamma` and `_eval_rewrite_as_trigamma`:
/// `self.rewrite(polygamma)`.
pub(crate) fn harmonic_rewrite_via_polygamma(e: &Expr, _args: &[Expr], _h: &Hints) -> Option<Expr> {
    Some(rewrite(e, "polygamma", true, &Hints::default()))
}

/// `harmonic._eval_rewrite_as_tractable(n, m=1)`.
pub(crate) fn harmonic_rewrite_tractable(e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let tractable = |e: &Expr| Some(rewrite(e, "tractable", true, &Hints::default()));
    let pg = rewrite(e, "polygamma", true, &Hints::default());
    if !pg.is_cls(C::Harmonic) {
        return tractable(&pg);
    }
    let m = args.get(1).cloned().unwrap_or_else(s::one);
    if yes((&m - 1).is_nonzero()) {
        return tractable(&(zeta1(&m) - zeta(&m, &(&args[0] + 1))));
    }
    None
}

/// `harmonic._eval_rewrite_as_zeta(n, m=S.One)`.
pub(crate) fn harmonic_rewrite_zeta(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let n1 = &args[0] + 1;
    let m = args.get(1).cloned().unwrap_or_else(s::one);
    let first = digamma_of(&n1) + s::euler_gamma();
    let second = zeta1(&m) - zeta(&m, &n1);
    Some(piecewise(vec![
        (first, equality(&m, &s::one())),
        (second, s::true_()),
    ]))
}

/// `harmonic._eval_rewrite_as_Sum(n, m)`.
pub(crate) fn harmonic_rewrite_sum(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let k = dummy(Some("k"), &[(Fact::Integer, true)]);
    let m = args.get(1).cloned().unwrap_or_else(s::one);
    Some(sum_over(&ops::pow(&k, &-m), &k, &s::one(), &args[0]))
}

/// `harmonic._eval_expand_func()`.
pub(crate) fn harmonic_expand_func(e: &Expr, _h: &Hints) -> Expr {
    let n = e.arg(0);
    if e.args().len() == 2 && !py_eq(e.arg(1), &s::one()) {
        return e.clone();
    }
    if n.is_Add() {
        let off = n.arg(0);
        if off.is_Integer() {
            let nnew = n - off;
            let k = small(&off.p(), "harmonic._eval_expand_func");
            let mut result: Vec<Expr> = if k > 0 {
                (1..=k).rev().map(|i| s::one() / (&nnew + i)).collect()
            } else {
                (k + 1..=0)
                    .rev()
                    .map(|i| s::negative_one() / (&nnew + i))
                    .collect()
            };
            result.push(harmonic(&nnew));
            return add(result);
        }
    }
    if n.is_Rational() && !n.is_Integer() && n.p().is_positive() {
        // Expansions for harmonic numbers at general rational arguments (u + p/q)
        // Split n as u + p/q with p < q
        let (u, p) = n.p().div_mod(&n.q()).expect("q > 0");
        let (u, p, q) = (int(u), int(p), int(n.q()));
        let k = dummy(Some("k"), &[]);
        let pi = s::pi();
        let t1 = &q * sum_over(&(s::one() / (&q * &k + &p)), &k, &s::zero(), &u);
        let kern = cos(&(int(2) * &pi * &p * &k / &q)) * log(&sin(&(&pi * &k / &q)));
        let half = int((q.p() - Int::ONE).div_mod(&Int::from(2)).expect("2 > 0").0);
        let t2 = int(2) * sum_over(&kern, &k, &s::one(), &half);
        let cot = call(C::Cot, vec![&pi * &p / &q]);
        let t3 = &pi / 2 * cot + log(&(int(2) * &q));
        return t1 + t2 - t3;
    }
    e.clone()
}

// ---------------------------------------------------------------------------
// number theory

/// `factorint(n)` for an int, in the order SymPy finds the factors.
pub(crate) fn factors(n: &Int) -> Vec<(Int, u64)> {
    crate::ctx::with_nt(|nt| {
        factorint(nt, n, &FactorOpts::default())
            .iter()
            .map(|(p, e)| (p.clone(), e))
            .collect()
    })
}

/// `raise TypeError` unless `n` may be an integer, `raise ValueError`
/// unless it may be positive.
fn check_positive_integer(n: &Expr) {
    if no(n.is_integer()) {
        raise(ErrorKind::TypeError, "n should be an integer");
    }
    if no(n.is_positive()) {
        raise(ErrorKind::ValueError, "n should be a positive integer");
    }
}

/// The checks `divisor_sigma.eval` and `udivisor_sigma.eval` begin with.
fn check_sigma(n: &Expr, k: &Expr) {
    check_positive_integer(n);
    if no(k.is_integer()) {
        raise(ErrorKind::TypeError, "k should be an integer");
    }
    if no(k.is_nonnegative()) {
        raise(ErrorKind::ValueError, "k should be a nonnegative integer");
    }
}

/// `udivisor_sigma.eval(n, k)`.
fn udivisor_sigma_eval(n: &Expr, k: &Expr) -> Option<Expr> {
    check_sigma(n, k);
    if yes(n.is_prime()) {
        return Some(reflected::add(&s::one(), &ops::pow(n, k)));
    }
    n.is_Integer().then(|| {
        // Mul(*[1+p**(k*e) for p, e in factorint(n).items()])
        let factor = |(p, e): &(Int, u64)| {
            let e = ops::mul(k, &int(*e as i64));
            ops::add(&s::one(), &ops::pow(&int(p.clone()), &e))
        };
        crate::mul::mul(factors(&n.p()).iter().map(factor).collect())
    })
}

/// `divisor_sigma.eval(n, k)`.
fn divisor_sigma_eval(n: &Expr, k: &Expr) -> Option<Expr> {
    check_sigma(n, k);
    if yes(n.is_prime()) {
        return Some(reflected::add(&s::one(), &ops::pow(n, k)));
    }
    if n.is_cls(C::One) {
        return Some(s::one());
    }
    if n.is_Integer() {
        if yes(k.is_zero()) {
            let v = factors(&n.p())
                .iter()
                .fold(Int::ONE, |a, (_, e)| &a * &Int::from(*e as i64 + 1));
            return Some(int(v));
        }
        if k.is_Integer() {
            let k = small(&k.p(), "divisor_sigma") as u64;
            let v = factors(&n.p()).iter().fold(Int::ONE, |a, (p, e)| {
                let q = p.pow(k);
                &a * &(&q.pow(e + 1) - 1).div_exact(&(&q - 1))
            });
            return Some(int(v));
        }
        if no(k.is_zero()) {
            let found = factors(&n.p());
            let v = found.iter().map(|(p, e)| {
                let at = |k: &Expr| ops::sub(&ops::pow(&int(p.clone()), k), &s::one());
                let top = ops::mul(k, &Expr::integer(*e as i64 + 1));
                crate::polys::polytools::cancel(&ops::div(&at(&top), &at(k)))
            });
            return Some(crate::mul::mul(v.collect()));
        }
    }
    None
}

/// `kronecker(x, y)` (`sympy.external.ntheory`).
fn kronecker(x: &Int, y: &Int) -> i64 {
    if !x.gcd(y).is_one() {
        return 0;
    }
    if y.is_zero() {
        return 1;
    }
    let mut sign = if y.is_negative() && x.is_negative() {
        -1
    } else {
        1
    };
    let y = y.abs();
    let s2 = y.trailing_zeros().expect("y != 0");
    let y = &y >> s2;
    let x8 = x.py_mod(&Int::from(8)).expect("8 != 0");
    if s2 % 2 == 1 && (x8 == 3 || x8 == 5) {
        sign = -sign;
    }
    sign * jacobi(x, &y)
}

/// `jacobi(x, y)`.
fn jacobi(x: &Int, y: &Int) -> i64 {
    match rsympy_ntheory::jacobi(x, y) {
        Ok(v) => i64::from(v),
        Err(e) => raise(ErrorKind::ValueError, e.to_string()),
    }
}

/// `legendre_symbol.eval(a, p)`, `jacobi_symbol.eval(m, n)` and
/// `kronecker_symbol.eval(a, n)`.
fn symbol_eval(cls: C, a: &Expr, p: &Expr) -> Option<Expr> {
    if no(a.is_integer()) || no(p.is_integer()) {
        raise(ErrorKind::TypeError, "the arguments should be integers");
    }
    let one = |x: &Expr| x.is_cls(C::One);
    match cls {
        C::LegendreSymbol => {
            if no(p.is_prime()) || no(p.is_odd()) {
                raise(ErrorKind::ValueError, "p should be an odd prime integer");
            }
            if yes(ops::rem(a, p).is_zero()) {
                return Some(s::zero());
            }
            if one(a) {
                return Some(s::one());
            }
        }
        C::JacobiSymbol => {
            if no(p.is_positive()) || no(p.is_odd()) {
                raise(ErrorKind::ValueError, "n should be an odd positive integer");
            }
            if one(a) || one(p) {
                return Some(s::one());
            }
            if yes(ops::rem(a, p).is_zero()) {
                return Some(s::zero());
            }
        }
        _ => {
            if one(a) || one(p) {
                return Some(s::one());
            }
        }
    }
    (a.is_Integer() && p.is_Integer()).then(|| {
        int(if cls == C::KroneckerSymbol {
            kronecker(&a.p(), &p.p())
        } else {
            jacobi(&a.p(), &p.p())
        })
    })
}

/// `mobius.eval(n)`.
fn mobius_eval(n: &Expr) -> Option<Expr> {
    check_positive_integer(n);
    if yes(n.is_prime()) {
        return Some(s::negative_one());
    }
    if n.is_cls(C::One) {
        return Some(s::one());
    }
    let mut result: Option<i64> = None;
    for a in n.mul_args() {
        let (m, e) = a.as_base_exp();
        if !(yes(m.is_integer())
            && yes(m.is_positive())
            && yes(e.is_integer())
            && yes(e.is_positive()))
        {
            return None;
        }
        let lt = is_lt(&s::one(), &e); // 1 < e
        if yes(lt) {
            result = Some(0);
        } else if m.is_Integer() {
            let factors = factors(&m.p());
            if factors.iter().any(|(_, v)| *v > 1) {
                result = Some(0);
            } else if no(lt) {
                let s = if factors.len() % 2 == 1 { -1 } else { 1 };
                result = Some(result.unwrap_or(1) * s);
            }
        }
    }
    result.map(int)
}

/// `primenu.eval(n)` and `primeomega.eval(n)`.
fn prime_count_eval(cls: C, n: &Expr) -> Option<Expr> {
    check_positive_integer(n);
    if yes(n.is_prime()) {
        return Some(s::one());
    }
    if n.is_cls(C::One) {
        return Some(s::zero());
    }
    n.is_Integer().then(|| {
        let f = factors(&n.p());
        int(if cls == C::Primenu {
            f.len() as i64
        } else {
            f.iter().map(|(_, e)| *e as i64).sum()
        })
    })
}

/// `totient(n)` for a positive int.
pub(crate) fn totient_int(n: &Int) -> Int {
    factors(n)
        .iter()
        .fold(Int::ONE, |a, (p, k)| &(&a * &p.pow(k - 1)) * &(p - 1))
}

/// The two totients of a factorization `Dict({p: k, ...})`.
fn totient_of_dict(cls: C, n: &Expr) -> Expr {
    let items = crate::containers::dict_items(n);
    if cls == C::Totient {
        return items
            .iter()
            .fold(s::one(), |t, (p, k)| t * (ops::pow(p, &(k - 1)) * (p - 1)));
    }
    let entry = |x: &Expr| match x.as_int() {
        Some(i) => i.clone(),
        _ => not_ported("reduced_totient of a Dict that is not a factorization"),
    };
    let t = items.iter().fold(Int::ONE, |t, (p, k)| {
        let (p, k) = (entry(p), entry(k));
        if !k.is_positive() {
            not_ported("reduced_totient of a Dict that is not a factorization");
        }
        let k = k.as_i64().unwrap_or_else(|| not_ported("a huge exponent")) as u64;
        let factor = if p == Int::from(2) {
            if k > 2 {
                p.pow(k - 2)
            } else {
                Int::from(k as i64)
            }
        } else {
            &(&p - 1) * &p.pow(k - 1)
        };
        t.lcm(&factor)
    });
    int(t)
}

/// `totient.eval(n)` and `reduced_totient.eval(n)`.
fn totient_eval(cls: C, n: &Expr) -> Option<Expr> {
    check_positive_integer(n);
    if n.is_cls(C::One) {
        return Some(s::one());
    }
    if yes(n.is_prime()) {
        return Some(n - 1);
    }
    if n.is_cls(C::Dict) {
        return Some(totient_of_dict(cls, n));
    }
    if !n.is_Integer() {
        return None;
    }
    if cls == C::Totient {
        return Some(int(totient_int(&n.p())));
    }
    let n = n.p();
    let t = n.trailing_zeros().expect("n > 0");
    let odd = &n >> t;
    let t = match t {
        0 => Int::ONE,
        1 | 2 => Int::from(t as i64),
        _ => Int::from(2).pow(t - 2),
    };
    Some(int(factors(&odd)
        .iter()
        .fold(t, |a, (p, k)| a.lcm(&(&(p - 1) * &p.pow(k - 1))))))
}

/// `primepi.eval(n)`.
fn primepi_eval(n: &Expr) -> Option<Expr> {
    if n.is_cls(C::Infinity) {
        return Some(s::infinity());
    }
    if n.is_cls(C::NegativeInfinity) {
        return Some(s::zero());
    }
    if no(n.is_real()) {
        raise(ErrorKind::TypeError, "n should be a real");
    }
    if yes(is_lt(n, &int(2))) {
        return Some(s::zero());
    }
    // int(n), whose TypeError is caught
    let n = catch_kind(ErrorKind::TypeError, || {
        crate::functions::core_mod::py_int(n)
    })??;
    let n = small(&n, "primepi");
    Some(int(primepi_int(n)))
}

/// `_primepi(n)`: the number of primes up to `n` (Lucy Hedgehog's sums, as
/// in SymPy).
fn primepi_int(n: i64) -> i64 {
    if n < 2 {
        return 0;
    }
    let lim = Int::from(n)
        .isqrt()
        .and_then(|r| r.as_i64())
        .expect("n > 0");
    let l = lim as usize;
    let mut arr1: Vec<i64> = (0..=lim).map(|i| i - 1).collect();
    let mut arr2: Vec<i64> = (0..=lim).map(|i| n / i.max(1) - 1).collect();
    for i in 2..=l {
        // Presently, arr1[k]=phi(k,i - 1),
        // arr2[k] = phi(n // k,i - 1)
        if arr1[i] == arr1[i - 1] {
            continue;
        }
        let p = arr1[i - 1];
        let sq = i as i64 * i as i64;
        for j in 1..=l.min((n / sq) as usize) {
            let st = i as i64 * j as i64;
            arr2[j] -= if st <= lim {
                arr2[st as usize] - p
            } else {
                arr1[(n / st) as usize] - p
            };
        }
        for j in (sq.min(lim + 1) as usize..=l).rev() {
            arr1[j] -= arr1[j / i] - p;
        }
    }
    arr2[1]
}
