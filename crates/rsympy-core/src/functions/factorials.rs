//! `sympy.functions.combinatorial.factorials`: `factorial`, `subfactorial`,
//! `factorial2`, `RisingFactorial`, `FallingFactorial` and `binomial`.
//!
//! Not ported: `_eval_simplify` (`combsimp`), the
//! rewrites to `Product` and `Sum` (a Dummy index), and `Poly` arguments.
//! The rewrites that build a `Piecewise` call its constructor.

mod series;

use rsympy_num::Int;

use crate::assume::fuzzy_and;
use crate::containers::tuple;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::functions::exponential::argument_index_error;
use crate::functions::gamma::{digamma_of, gamma, lowergamma, uppergamma};
use crate::functions::piecewise::piecewise;
use crate::functions::{Head, HintValue, Hints, call, default_eval_is, exp, rewrite};
use crate::generated::ClassId as C;
use crate::numbers::{py_eq, s};
use crate::ops::{self, reflected};
use crate::polys::poly::Poly;
use crate::symbol::dummy;

/// Python's `if x.is_foo:`.
pub(crate) fn yes(v: Option<bool>) -> bool {
    v == Some(true)
}

/// Python's `if x.is_foo is False:`.
pub(crate) fn no(v: Option<bool>) -> bool {
    v == Some(false)
}

/// `Integer(n)`.
pub(crate) fn int(n: impl Into<Int>) -> Expr {
    Expr::integer(n)
}

/// `sqrt(x)`.
pub(crate) fn sqrt(x: &Expr) -> Expr {
    ops::pow(x, &s::half())
}

/// `S.NegativeOne**k`.
pub(crate) fn minus_one_to(k: &Expr) -> Expr {
    ops::pow(&s::negative_one(), k)
}

/// The keyword `piecewise=True` of the rewrites to `gamma`.
fn wants_piecewise(h: &Hints) -> bool {
    match h.get("piecewise") {
        None => true,
        Some(HintValue::Bool(b)) => *b,
        Some(_) => h.is_set("piecewise"),
    }
}

/// `factorial(n)`.
pub fn factorial(n: &Expr) -> Expr {
    call(C::Factorial, vec![n.clone()])
}

/// `binomial(n, k)`.
pub fn binomial(n: &Expr, k: &Expr) -> Expr {
    call(C::Binomial, vec![n.clone(), k.clone()])
}

/// `RisingFactorial(x, k)`.
pub fn rf(x: &Expr, k: &Expr) -> Expr {
    call(C::RisingFactorial, vec![x.clone(), k.clone()])
}

/// `FallingFactorial(x, k)`.
pub fn ff(x: &Expr, k: &Expr) -> Expr {
    call(C::FallingFactorial, vec![x.clone(), k.clone()])
}

/// A Python int used as a loop bound or an index. (SymPy would run out of
/// time or memory long before 2**32.)
pub(crate) fn small(n: &Int, what: &str) -> i64 {
    n.as_i64()
        .filter(|v| v.unsigned_abs() < 1 << 32)
        .unwrap_or_else(|| not_ported(format!("{what} of a huge integer")))
}

/// `math.factorial(k)`.
pub(crate) fn math_factorial(k: &Int) -> Int {
    if k.bit_length() > 32 {
        // (more than 16 GB; Python calculates until its memory is full)
        rsympy_num::limit::room(usize::MAX);
    }
    rsympy_mpf::ifac(small(k, "factorial") as u64)
}

// ---------------------------------------------------------------------------
// factorial

/// The head of `factorial`.
pub struct FactorialHead;

impl Head for FactorialHead {
    fn class_id(&self) -> C {
        C::Factorial
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let n = &args[0];
        if n.is_Number() {
            if yes(n.is_zero()) {
                return Some(s::one());
            } else if n.is_cls(C::Infinity) {
                return Some(s::infinity());
            } else if n.is_Integer() {
                return Some(if n.p().is_negative() {
                    s::complex_infinity()
                } else {
                    int(math_factorial(&n.p()))
                });
            }
        }
        None
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex != 1 {
            argument_index_error(e, argindex);
        }
        let n1 = e.arg(0) + 1;
        gamma(&n1) * digamma_of(&n1)
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        let x = e.arg(0);
        let natural = || yes(x.is_integer()) && yes(x.is_nonnegative());
        match e.handler_owner(fact) {
            Some("factorial._eval_is_integer" | "factorial._eval_is_positive") => {
                natural().then_some(true)
            }
            Some("factorial._eval_is_even") if natural() => (x - 2).is_nonnegative(),
            Some("factorial._eval_is_composite") if natural() => (x - 3).is_nonnegative(),
            Some("factorial._eval_is_real") => {
                (yes(x.is_nonnegative()) || yes(x.is_noninteger())).then_some(true)
            }
            Some(o) if o.starts_with("factorial.") => None,
            _ => default_eval_is(e, fact),
        }
    }

    fn eval_mod(&self, e: &Expr, q: &Expr) -> Option<Expr> {
        factorial_eval_mod(e.arg(0), q)
    }

    crate::series::hooks::series_hooks! {
        leading_term = |e, x, _, _| series::factorial_leading_term(e, x);
    }
}

/// `factorial._facmod(n, q)`: `n! mod q`.
fn facmod(n: &Int, q: &Int) -> Int {
    let rem = |a: &Int| a.py_mod(q).expect("q > 0");
    let nn = small(n, "factorial._facmod");
    let big = (nn as f64).sqrt() as i64;
    let mut res = Int::ONE;
    // Exponent of prime p in n! is e_p(n) = [n/p] + [n/p**2] + ...
    // for p > sqrt(n), e_p(n) < sqrt(n), the primes with [n/p] = m,
    // occur consecutively and are grouped together in pw[m] for
    // simultaneous exponentiation at a later stage
    let mut pw = vec![Int::ONE; big.max(0) as usize];
    let mut m = 2; // to initialize the if condition below
    for prime in rsympy_ntheory::primerange(&Int::from(2), &Int::from(nn + 1)) {
        let p = prime.as_i64().expect("p <= n");
        if m > 1 {
            m = 0;
            let mut y = nn / p;
            while y != 0 {
                m += y;
                y /= p;
            }
        }
        if m < big {
            pw[m as usize] = rem(&(&pw[m as usize] * &prime));
        } else {
            let t = prime.pow_mod(&Int::from(m), q).expect("q > 0");
            res = rem(&(&res * &t));
        }
    }
    for (ex, bs) in pw.iter().enumerate() {
        if ex == 0 || bs.is_one() {
            continue;
        }
        if bs.is_zero() {
            return Int::ZERO;
        }
        let t = bs.pow_mod(&Int::from(ex as i64), q).expect("q > 0");
        res = rem(&(&res * &t));
    }
    res
}

/// `factorial._eval_Mod(q)`.
fn factorial_eval_mod(n: &Expr, q: &Expr) -> Option<Expr> {
    if !(yes(n.is_integer()) && yes(n.is_nonnegative()) && yes(q.is_integer())) {
        return None;
    }
    let aq = ops::abs(q);
    let d = &aq - n;
    if yes(d.is_nonpositive()) {
        return Some(s::zero());
    }
    let isprime = aq.is_prime();
    if py_eq(&d, &s::one()) {
        // Apply Wilson's theorem (if a natural number n > 1
        // is a prime number, then (n-1)! = -1 mod n) and
        // its inverse (if n > 4 is a composite number, then
        // (n-1)! = 0 mod n)
        if yes(isprime) {
            return Some(reflected::rem(&s::negative_one(), q));
        } else if no(isprime) && yes((&aq - 6).is_nonnegative()) {
            return Some(s::zero());
        }
    } else if n.is_Integer() && q.is_Integer() {
        let (n, d, aq) = (n.p(), d.p(), aq.p());
        let fc = if yes(isprime) && &d - 1 < n {
            let fc = facmod(&(&d - 1), &aq);
            let fc = fc.pow_mod(&(&aq - 2), &aq).expect("aq > 0");
            if d.is_odd() { -fc } else { fc }
        } else {
            facmod(&n, &aq)
        };
        return Some(reflected::rem(&int(fc), q));
    }
    None
}

/// `factorial._eval_rewrite_as_Product(n)`.
pub(crate) fn factorial_rewrite_product(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let n = &args[0];
    if !(yes(n.is_nonnegative()) && yes(n.is_integer())) {
        return None;
    }
    let i = dummy(Some("i"), &[(Fact::Integer, true)]);
    let limit = tuple(vec![i.clone(), s::one(), n.clone()]);
    Some(crate::concrete::with_limits(C::Product, &i, &[limit]))
}

/// `factorial._eval_rewrite_as_gamma(n)`: `gamma(n + 1)`.
pub(crate) fn factorial_rewrite_gamma(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    Some(gamma(&(&args[0] + 1)))
}

// ---------------------------------------------------------------------------
// subfactorial

/// The head of `subfactorial`.
pub struct SubfactorialHead;

impl Head for SubfactorialHead {
    fn class_id(&self) -> C {
        C::Subfactorial
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let arg = &args[0];
        if arg.is_Number() {
            if arg.is_Integer() && !arg.p().is_negative() {
                let n = small(&arg.p(), "subfactorial");
                if n == 0 {
                    return Some(s::one());
                }
                let (mut z1, mut z2) = (Int::ONE, Int::ZERO);
                for i in 2..=n {
                    let next = &Int::from(i - 1) * &(&z2 + &z1);
                    z1 = std::mem::replace(&mut z2, next);
                }
                return Some(int(z2));
            } else if arg.is_cls(C::NaN) {
                return Some(s::nan());
            } else if arg.is_cls(C::Infinity) {
                return Some(s::infinity());
            }
        }
        None
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        let x = e.arg(0);
        let parity = match e.handler_owner(fact) {
            Some("subfactorial._eval_is_even") => x.is_odd(),
            Some("subfactorial._eval_is_odd") => x.is_even(),
            Some("subfactorial._eval_is_integer" | "subfactorial._eval_is_nonnegative") => {
                x.is_integer()
            }
            _ => return default_eval_is(e, fact),
        };
        (yes(parity) && yes(x.is_nonnegative())).then_some(true)
    }
}

/// `subfactorial._eval_rewrite_as_gamma(arg)`.
pub(crate) fn subfactorial_rewrite_gamma(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let a1 = &args[0] + 1;
    let minus_i_pi = &(-s::imaginary_unit()) * &s::pi();
    let t = minus_one_to(&a1) * exp(&(minus_i_pi * &args[0])) * lowergamma(&a1, &s::negative_one());
    Some((t + gamma(&a1)) * exp(&s::negative_one()))
}

/// `subfactorial._eval_rewrite_as_uppergamma(arg)`.
pub(crate) fn subfactorial_rewrite_uppergamma(
    _e: &Expr,
    args: &[Expr],
    _h: &Hints,
) -> Option<Expr> {
    Some(uppergamma(&(&args[0] + 1), &s::negative_one()) / s::exp1())
}

// ---------------------------------------------------------------------------
// factorial2

/// The head of `factorial2`.
pub struct Factorial2Head;

impl Head for Factorial2Head {
    fn class_id(&self) -> C {
        C::Factorial2
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let arg = &args[0];
        if !arg.is_Number() {
            return None;
        }
        let bad = || -> ! {
            raise(
                ErrorKind::ValueError,
                "argument must be nonnegative integer or negative odd integer",
            )
        };
        if !arg.is_Integer() {
            bad()
        }
        let factorial2 = |x: Expr| call(C::Factorial2, vec![x]);
        // This implementation is faster than the recursive one
        // It also avoids "maximum recursion depth exceeded" runtime error
        if !arg.p().is_negative() {
            if arg.p().is_even() {
                let k = arg / 2;
                return Some(ops::pow(&int(2), &k) * factorial(&k));
            }
            return Some(factorial(arg) / factorial2(arg - 1));
        }
        if arg.p().is_odd() {
            let e = (s::one() - arg) / 2;
            return Some(arg * minus_one_to(&e) / factorial2(-arg));
        }
        bad()
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        let n = e.arg(0);
        match e.handler_owner(fact) {
            // Double factorial is even for every positive even input
            Some("factorial2._eval_is_even") => {
                if yes(n.is_integer()) {
                    if yes(n.is_odd()) {
                        return Some(false);
                    }
                    if yes(n.is_even()) {
                        if yes(n.is_positive()) {
                            return Some(true);
                        }
                        if yes(n.is_zero()) {
                            return Some(false);
                        }
                    }
                }
                None
            }
            // Double factorial is an integer for every nonnegative input, and for
            // -1 and -3
            Some("factorial2._eval_is_integer") => {
                if yes(n.is_integer()) {
                    if yes((n + 1).is_nonnegative()) {
                        return Some(true);
                    }
                    if yes(n.is_odd()) {
                        return (n + 3).is_nonnegative();
                    }
                }
                None
            }
            // Double factorial is odd for every odd input not smaller than -3, and
            // for 0
            Some("factorial2._eval_is_odd") => {
                if yes(n.is_odd()) {
                    return (n + 3).is_nonnegative();
                }
                if yes(n.is_even()) {
                    if yes(n.is_positive()) {
                        return Some(false);
                    }
                    if yes(n.is_zero()) {
                        return Some(true);
                    }
                }
                None
            }
            // Double factorial is positive for every nonnegative input, and for
            // every odd negative input which is of the form -1-4k for an
            // nonnegative integer k
            Some("factorial2._eval_is_positive") => {
                if yes(n.is_integer()) {
                    if yes((n + 1).is_nonnegative()) {
                        return Some(true);
                    }
                    if yes(n.is_odd()) {
                        return ((n + 1) / 2).is_even();
                    }
                }
                None
            }
            _ => default_eval_is(e, fact),
        }
    }
}

/// `factorial2._eval_rewrite_as_gamma(n)`.
pub(crate) fn factorial2_rewrite_gamma(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let n = &args[0];
    let n2 = n / 2;
    let two = int(2);
    let parity = |r: Expr| crate::relational::equality(&crate::functions::mod_(n, &two), &r);
    let pw = piecewise(vec![
        (s::one(), parity(s::zero())),
        (sqrt(&(&two / &s::pi())), parity(s::one())),
    ]);
    Some(ops::pow(&two, &n2) * gamma(&(&n2 + 1)) * pw)
}

// ---------------------------------------------------------------------------
// RisingFactorial and FallingFactorial

/// The head of `RisingFactorial`.
pub struct RisingFactorialHead;

/// The head of `FallingFactorial`.
pub struct FallingFactorialHead;

/// `reduce(lambda r, i: r*(x + sign*i), range(start, stop), 1)`.
fn product(x: &Expr, sign: i64, start: i64, stop: i64) -> Expr {
    if let Some(p) = Poly::of(x) {
        if p.gens.len() != 1 {
            raise(
                ErrorKind::ValueError,
                "rf only defined for polynomials on one generator",
            );
        }
        let shift = |i: i64| p.per(p.rep.shift(&p.dom().from_i64(sign * i)));
        let mut r = shift(start);
        for i in start + 1..stop {
            r = r.mul(&shift(i));
        }
        return r.expr();
    }
    let mut r = s::one();
    for i in start..stop {
        let t = if sign > 0 { x + i } else { x - i };
        // (the first factor multiplies the int 1)
        r = if i == start {
            reflected::mul(&r, &t)
        } else {
            &r * &t
        };
    }
    r
}

/// The part of the two `eval`s for an Integer `k`: the product of `|k|`
/// factors `x + sign*i`, inverted (and going the other way) for `k < 0`.
fn eval_integer_k(x: &Expr, k: &Expr, sign: i64) -> Expr {
    let k = k.p();
    if k.is_zero() {
        s::one()
    } else if x.is_cls(C::Infinity) {
        s::infinity()
    } else if x.is_cls(C::NegativeInfinity) {
        if k.is_positive() && k.is_odd() {
            s::negative_infinity()
        } else {
            s::infinity()
        }
    } else if k.is_positive() {
        product(x, sign, 0, small(&k, "RisingFactorial"))
    } else {
        let p = product(x, -sign, 1, small(&k, "RisingFactorial").abs() + 1);
        let p = Poly::of(&p).map_or_else(|| p.clone(), Poly::as_expr);
        reflected::div(&s::one(), &p)
    }
}

/// `RisingFactorial._eval_is_integer` and `FallingFactorial._eval_is_integer`.
fn rf_ff_eval_is(e: &Expr, fact: Fact) -> Option<bool> {
    match e.handler_owner(fact) {
        Some("RisingFactorial._eval_is_integer" | "FallingFactorial._eval_is_integer") => {
            fuzzy_and([
                e.arg(0).is_integer(),
                e.arg(1).is_integer(),
                e.arg(1).is_nonnegative(),
            ])
        }
        _ => default_eval_is(e, fact),
    }
}

impl Head for RisingFactorialHead {
    fn class_id(&self) -> C {
        C::RisingFactorial
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let (x, k) = (&args[0], &args[1]);
        if x.is_cls(C::NaN) || k.is_cls(C::NaN) {
            return Some(s::nan());
        } else if x.is_cls(C::One) {
            return Some(factorial(k));
        } else if k.is_Integer() {
            return Some(eval_integer_k(x, k, 1));
        }
        if no(k.is_integer()) && yes(x.is_integer()) && yes(x.is_negative()) {
            return Some(s::zero());
        }
        None
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        rf_ff_eval_is(e, fact)
    }
}

impl Head for FallingFactorialHead {
    fn class_id(&self) -> C {
        C::FallingFactorial
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let (x, k) = (&args[0], &args[1]);
        if x.is_cls(C::NaN) || k.is_cls(C::NaN) {
            return Some(s::nan());
        } else if yes(k.is_integer()) && x == k {
            return Some(factorial(x));
        } else if k.is_Integer() {
            return Some(eval_integer_k(x, k, -1));
        }
        None
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        rf_ff_eval_is(e, fact)
    }
}

/// `(a OP b) == True`.
pub(crate) fn is_true(rel: &Expr) -> bool {
    rel.is_cls(C::BooleanTrue)
}

/// `RisingFactorial._eval_rewrite_as_gamma(x, k, piecewise)`.
pub(crate) fn rf_rewrite_gamma(_e: &Expr, args: &[Expr], h: &Hints) -> Option<Expr> {
    let (x, k) = (&args[0], &args[1]);
    let zero = s::zero();
    let plus = || gamma(&(x + k)) / gamma(x);
    let minus = || minus_one_to(k) * gamma(&(s::one() - x)) / gamma(&(-k - x + 1));
    if !wants_piecewise(h) {
        return Some(if is_true(&ops::le(x, &zero)) {
            minus()
        } else {
            plus()
        });
    }
    let first = (plus(), ops::gt(x, &zero));
    Some(piecewise(vec![first, (minus(), s::true_())]))
}

/// `RisingFactorial._eval_rewrite_as_FallingFactorial(x, k)`.
pub(crate) fn rf_rewrite_ff(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let (x, k) = (&args[0], &args[1]);
    Some(ff(&(x + k - 1), k))
}

/// `RisingFactorial._eval_rewrite_as_factorial(x, k)`.
pub(crate) fn rf_rewrite_factorial(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let (x, k) = (&args[0], &args[1]);
    if !(yes(x.is_integer()) && yes(k.is_integer())) {
        return None;
    }
    let first = (
        factorial(&(k + x - 1)) / factorial(&(x - 1)),
        ops::gt(x, &s::zero()),
    );
    let second = minus_one_to(k) * factorial(&-x) / factorial(&(-k - x));
    Some(piecewise(vec![first, (second, s::true_())]))
}

/// `RisingFactorial._eval_rewrite_as_binomial(x, k)`.
pub(crate) fn rf_rewrite_binomial(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let (x, k) = (&args[0], &args[1]);
    yes(k.is_integer()).then(|| factorial(k) * binomial(&(x + k - 1), k))
}

/// `FallingFactorial._eval_rewrite_as_gamma(x, k, piecewise)`.
pub(crate) fn ff_rewrite_gamma(_e: &Expr, args: &[Expr], h: &Hints) -> Option<Expr> {
    let (x, k) = (&args[0], &args[1]);
    let zero = s::zero();
    let plus = || gamma(&(x + 1)) / gamma(&(x - k + 1));
    let minus = || minus_one_to(k) * gamma(&(k - x)) / gamma(&-x);
    if !wants_piecewise(h) {
        return Some(if is_true(&ops::lt(x, &zero)) {
            minus()
        } else {
            plus()
        });
    }
    let first = (plus(), ops::ge(x, &zero));
    Some(piecewise(vec![first, (minus(), s::true_())]))
}

/// `FallingFactorial._eval_rewrite_as_RisingFactorial(x, k)`.
pub(crate) fn ff_rewrite_rf(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let (x, k) = (&args[0], &args[1]);
    Some(rf(&(x - k + 1), k))
}

/// `FallingFactorial._eval_rewrite_as_binomial(x, k)`.
pub(crate) fn ff_rewrite_binomial(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let (x, k) = (&args[0], &args[1]);
    yes(k.is_integer()).then(|| factorial(k) * binomial(x, k))
}

/// `FallingFactorial._eval_rewrite_as_factorial(x, k)`.
pub(crate) fn ff_rewrite_factorial(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let (x, k) = (&args[0], &args[1]);
    if !(yes(x.is_integer()) && yes(k.is_integer())) {
        return None;
    }
    let first = (factorial(x) / factorial(&(-k + x)), ops::ge(x, &s::zero()));
    let second = minus_one_to(k) * factorial(&(k - x - 1)) / factorial(&(-x - 1));
    Some(piecewise(vec![first, (second, s::true_())]))
}

// ---------------------------------------------------------------------------
// binomial

/// The head of `binomial`.
pub struct BinomialHead;

/// `result = 1; for i in range(1, k + 1): result *= term(i)`, then
/// `result / _factorial(k)`.
fn product_over_factorial(k: &Int, term: impl Fn(i64) -> Expr) -> Expr {
    let mut result = s::one();
    for i in 1..=small(k, "binomial") {
        let t = term(i);
        result = if i == 1 {
            reflected::mul(&result, &t)
        } else {
            &result * &t
        };
    }
    result / int(math_factorial(k))
}

/// `first*(first + 1)*...*(first + count - 1)`, multiplying numbers of about
/// the same size.
fn product_of_run(first: &Int, count: i64) -> Int {
    if count <= 16 {
        return (0..count).fold(Int::ONE, |a, i| &a * &(first + i));
    }
    let half = count / 2;
    &product_of_run(first, half) * &product_of_run(&(first + half), count - half)
}

/// `binomial._eval(n, k)`.
fn binomial_number(n: &Expr, k: &Expr) -> Option<Expr> {
    // n.is_Number and k.is_Integer and k != 1 and n != k
    if !k.is_Integer() {
        return None;
    }
    if n.is_Integer() && !n.p().is_negative() {
        let (n, mut k) = (n.p(), k.p());
        if k > n {
            return Some(s::zero());
        } else if k > n.floor_div(&Int::from(2)).expect("2 != 0") {
            k = &n - &k;
        }
        let mut d = &n - &k;
        if k > Int::from(256) {
            // the same number, without a product and a division of big
            // numbers at each step
            let count = small(&k, "binomial");
            let result = product_of_run(&(&d + 1), count);
            return Some(int(result.div_exact(&product_of_run(&Int::ONE, count))));
        }
        let mut result = Int::ONE;
        // result = result*d//i for each i; after any step it is a binomial
        // coefficient, so that some steps can be taken together
        let last = small(&k, "binomial");
        for first in (1..=last).step_by(64) {
            let (mut over, mut under) = (Int::ONE, Int::ONE);
            for i in first..=last.min(first + 63) {
                d = &d + 1;
                over = &over * &d;
                under = &under * &Int::from(i);
            }
            result = (&result * &over).floor_div(&under).expect("i > 0");
        }
        return Some(int(result));
    }
    // d += 1 each time, starting from n - k
    let d = std::cell::RefCell::new(n - k);
    Some(product_over_factorial(&k.p(), |_| {
        let next = &*d.borrow() + 1;
        d.replace(next.clone());
        next
    }))
}

impl Head for BinomialHead {
    fn class_id(&self) -> C {
        C::Binomial
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let (n, k) = (&args[0], &args[1]);
        let d = n - k;
        let (n_nonneg, n_isint) = (n.is_nonnegative(), n.is_integer());
        let plain = yes(n_nonneg) || no(n_isint);
        if yes(k.is_zero()) || (plain && yes(d.is_zero())) {
            return Some(s::one());
        }
        if yes((k - 1).is_zero()) || (plain && yes((&d - 1).is_zero())) {
            return Some(n.clone());
        }
        if yes(k.is_integer()) {
            if yes(k.is_negative()) || (yes(n_nonneg) && yes(n_isint) && yes(d.is_negative())) {
                return Some(s::zero());
            } else if n.is_number() {
                let res = binomial_number(n, k)?;
                return Some(if res.truthy() {
                    res.expand(true, &Hints::default())
                } else {
                    res
                });
            }
        } else if no(n_nonneg) && yes(n_isint) {
            // a special case when binomial evaluates to complex infinity
            return Some(s::complex_infinity());
        } else if k.is_number() {
            return Some(gamma(&(n + 1)) / (gamma(&(k + 1)) * gamma(&(n - k + 1))));
        }
        None
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        let (n, k) = (e.arg(0), e.arg(1));
        let nk = || digamma_of(&(n - k + 1));
        match argindex {
            // https://functions.wolfram.com/GammaBetaErf/Binomial/20/01/01/
            1 => binomial(n, k) * (digamma_of(&(n + 1)) - nk()),
            // https://functions.wolfram.com/GammaBetaErf/Binomial/20/01/02/
            2 => binomial(n, k) * (nk() - digamma_of(&(k + 1))),
            _ => argument_index_error(e, argindex),
        }
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        let (n, k) = (e.arg(0), e.arg(1));
        let integers = || yes(n.is_integer()) && yes(k.is_integer());
        match e.handler_owner(fact) {
            Some("binomial._eval_is_integer") => {
                if integers() {
                    Some(true)
                } else if no(k.is_integer()) {
                    Some(false)
                } else {
                    None
                }
            }
            Some("binomial._eval_is_nonnegative") => {
                if integers() {
                    if yes(n.is_nonnegative()) || yes(k.is_negative()) || yes(k.is_even()) {
                        return Some(true);
                    } else if no(k.is_even()) {
                        return Some(false);
                    }
                }
                None
            }
            _ => default_eval_is(e, fact),
        }
    }

    fn eval_mod(&self, e: &Expr, q: &Expr) -> Option<Expr> {
        binomial_eval_mod(e.arg(0), e.arg(1), q)
    }

    crate::series::hooks::series_hooks! {
        leading_term = series::binomial_leading_term;
    }
}

/// `start` times the numbers of `range`, modulo `m > 0`: in machine words
/// where `m` fits.
fn product_mod(start: &Int, range: std::ops::RangeInclusive<i64>, m: &Int) -> Int {
    let rem = |a: &Int| a.py_mod(m).expect("m > 0");
    let start = rem(start);
    match (start.as_u64(), m.as_u64()) {
        (Some(start), Some(word)) => Int::from(range.fold(start, |r, i| {
            let i = u128::from(i.unsigned_abs());
            (u128::from(r) * i % u128::from(word)) as u64
        })),
        _ => range.fold(start, |r, i| rem(&(&r * &Int::from(i)))),
    }
}

/// `binomial._eval_Mod(q)`.
fn binomial_eval_mod(n: &Expr, k: &Expr, q: &Expr) -> Option<Expr> {
    if [n, k, q].iter().any(|x| no(x.is_integer())) {
        raise(ErrorKind::ValueError, "Integers expected for binomial Mod");
    }
    if ![n, k, q].iter().all(|x| x.is_Integer()) {
        return None;
    }
    let (mut n, mut k, q) = (n.p(), k.p(), q.p());
    let aq = q.abs();
    let mut res = Int::ONE;
    // handle negative integers k or n
    if k.is_negative() {
        return Some(s::zero());
    }
    if n.is_negative() {
        n = &(&-&n + &k) - 1;
        res = Int::from(if k.is_odd() { -1 } else { 1 });
    }
    // non negative integers k and n
    if k > n {
        return Some(s::zero());
    }
    let rem = |a: &Int| a.py_mod(&aq).expect("q != 0");
    let sqrt_q = || {
        if q.is_negative() {
            raise(ErrorKind::ValueError, "math domain error");
        }
        q.to_f64()
            .unwrap_or_else(|| {
                raise(
                    ErrorKind::OverflowError,
                    "int too large to convert to float",
                )
            })
            .sqrt()
    };
    if rsympy_ntheory::isprime(&aq) {
        if aq < n {
            // use Lucas Theorem
            let (mut nn, mut kk) = (n, k);
            while !nn.is_zero() || !kk.is_zero() {
                let (n1, n0) = nn.div_mod(&aq).expect("q != 0");
                let (k1, k0) = kk.div_mod(&aq).expect("q != 0");
                res = rem(&(&res * &binomial(&int(n0), &int(k0)).p()));
                (nn, kk) = (n1, k1);
            }
        } else {
            // use Factorial Modulo
            let mut d = &n - &k;
            if k > d {
                std::mem::swap(&mut k, &mut d);
            }
            let (n, k, d) = (
                small(&n, "binomial._eval_Mod"),
                small(&k, "binomial._eval_Mod"),
                small(&d, "binomial._eval_Mod"),
            );
            let kf = product_mod(&Int::ONE, 2..=k, &aq);
            let df = product_mod(&kf, k + 1..=d, &aq);
            res = product_mod(&(&res * &df), d + 1..=n, &aq);
            let inverse = rem(&(&kf * &df)).pow_mod(&(&aq - 2), &aq).expect("q != 0");
            res = rem(&(&res * &inverse));
        }
    } else if int_lt_f64(&k, sqrt_q()) && !q.is_one() {
        res = crate::ctx::with_nt(|nt| rsympy_ntheory::binomial_mod(nt, &n, &k, &q))
            .unwrap_or_else(|e| {
                let kind = match e {
                    rsympy_ntheory::NtError::Value(_) => ErrorKind::ValueError,
                    rsympy_ntheory::NtError::ZeroDivision(_) => ErrorKind::ZeroDivisionError,
                };
                raise(kind, e.to_string())
            })
            .unwrap_or_else(|| not_ported("binomial_mod: a prime factor over 64 bits"));
    } else {
        // Binomial Factorization is performed by calculating the
        // exponents of primes <= n in `n! /(k! (n - k)!)`,
        // for non-negative integers n and k. As the exponent of
        // prime in n! is e_p(n) = [n/p] + [n/p**2] + ...
        // the exponent of prime in binomial(n, k) would be
        // e_p(n) - e_p(k) - e_p(n - k)
        let (n, k) = (
            small(&n, "binomial._eval_Mod"),
            small(&k, "binomial._eval_Mod"),
        );
        let m = (n as f64).sqrt() as i64;
        for prime in rsympy_ntheory::primerange(&Int::from(2), &Int::from(n + 1)) {
            let p = prime.as_i64().expect("p <= n");
            if p > n - k {
                res = rem(&(&res * &prime));
            } else if p > n / 2 {
                continue;
            } else if p > m {
                if n % p < k % p {
                    res = rem(&(&res * &prime));
                }
            } else {
                let (mut nn, mut kk) = (n, k);
                let (mut exp, mut a) = (0, 0);
                while nn > 0 {
                    a = i64::from(nn % p < kk % p + a);
                    (nn, kk) = (nn / p, kk / p);
                    exp += a;
                }
                if exp > 0 {
                    let t = prime.pow_mod(&Int::from(exp), &aq).expect("q != 0");
                    res = rem(&(&res * &t));
                }
            }
        }
    }
    Some(int(res.py_mod(&q).expect("q != 0")))
}

/// `x < k` for a Python float `x` and an int `k` (compared exactly).
fn int_lt_f64(k: &Int, x: f64) -> bool {
    let fl = Int::from_f64_trunc(x).expect("a finite float");
    // x >= 0 here: x < k iff floor(x) < k
    fl < *k
}

/// `binomial._eval_expand_func()`.
pub(crate) fn binomial_expand_func(e: &Expr, _h: &Hints) -> Expr {
    let (n, mut k) = (e.arg(0), e.arg(1).clone());
    if n.is_Number() {
        return binomial(n, &k);
    }
    let nk = n - &k;
    if nk.is_Integer() {
        k = nk;
    }
    if !k.is_Integer() {
        return binomial(n, e.arg(1));
    }
    if k.p().is_zero() {
        s::one()
    } else if k.p().is_negative() {
        s::zero()
    } else {
        product_over_factorial(&k.p(), |i| n - &k + i)
    }
}

/// `binomial._eval_rewrite_as_factorial(n, k)`.
pub(crate) fn binomial_rewrite_factorial(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let (n, k) = (&args[0], &args[1]);
    Some(factorial(n) / (factorial(k) * factorial(&(n - k))))
}

/// `binomial._eval_rewrite_as_gamma(n, k)`.
pub(crate) fn binomial_rewrite_gamma(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let (n, k) = (&args[0], &args[1]);
    Some(gamma(&(n + 1)) / (gamma(&(k + 1)) * gamma(&(n - k + 1))))
}

/// `binomial._eval_rewrite_as_FallingFactorial(n, k)`.
pub(crate) fn binomial_rewrite_ff(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let (n, k) = (&args[0], &args[1]);
    yes(k.is_integer()).then(|| ff(n, k) / factorial(k))
}

/// `_eval_rewrite_as_tractable(x, k, limitvar)` of `RisingFactorial` and
/// `FallingFactorial`.
pub(crate) fn via_gamma_rewrite_tractable(e: &Expr, args: &[Expr], h: &Hints) -> Option<Expr> {
    let tractable = |e: &Expr| rewrite(e, "tractable", true, &Hints::default());
    if let Some(HintValue::Expr(limitvar)) = h.get("limitvar") {
        let (x, k) = (&args[0], &args[1]);
        let k_lim = k.subs(limitvar, &s::infinity());
        let sign = || s::negative_one().pow(k);
        let rising = e.is_cls(C::RisingFactorial);
        if k_lim.is_cls(C::Infinity) {
            return Some(if rising {
                tractable(&gamma(&(x + k))) / gamma(x)
            } else {
                sign() * tractable(&gamma(&(k - x))) / gamma(&-x)
            });
        }
        if k_lim.is_cls(C::NegativeInfinity) {
            return Some(if rising {
                sign() * gamma(&(s::one() - x)) / tractable(&gamma(&(-k - x + 1)))
            } else {
                gamma(&(x + 1)) / tractable(&gamma(&(x - k + 1)))
            });
        }
    }
    Some(tractable(&rewrite(e, "gamma", true, &Hints::default())))
}

/// `binomial._eval_rewrite_as_tractable(n, k)`.
pub(crate) fn binomial_rewrite_tractable(e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let g = binomial_rewrite_gamma(e, args, &Hints::default())?;
    Some(rewrite(&g, "tractable", true, &Hints::default()))
}
