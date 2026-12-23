//! `sympy.functions.combinatorial.factorials`: `factorial`, `subfactorial`,
//! `factorial2`, `RisingFactorial`, `FallingFactorial` and `binomial`.
//!
//! Not ported: `_eval_simplify` (`combsimp`), the leading terms, the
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

/// The product, multiplying numbers of about the same size.
fn balanced_product(mut factors: Vec<Int>) -> Int {
    while factors.len() > 1 {
        factors = factors
            .chunks(2)
            .map(|c| c.iter().skip(1).fold(c[0].clone(), |a, b| &a * b))
            .collect();
    }
    factors.pop().unwrap_or(Int::ONE)
}

/// `binomial(n, k)` for `k <= n`: `(n - k + 1)*...*n`, from whose factors
/// the primes of `k!` are divided out before they are multiplied.
fn large_binomial(n: u64, k: u64) -> Int {
    let first = n - k + 1;
    let mut factors: Vec<u64> = (first..=n).collect();
    for p in rsympy_ntheory::primerange(&Int::from(2), &Int::from(k + 1)) {
        let p = p.as_u64().expect("p <= k");
        // the exponent of p in k!
        let (mut left, mut q) = (0, k / p);
        while q > 0 {
            left += q;
            q /= p;
        }
        let mut i = (p - first % p) % p;
        while left > 0 {
            let f = &mut factors[i as usize];
            while left > 0 && f.is_multiple_of(p) {
                *f /= p;
                left -= 1;
            }
            i += p;
        }
    }
    balanced_product(factors.into_iter().map(Int::from).collect())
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
        if let (Some(n), 64..) = (n.as_u64(), small(&k, "binomial")) {
            return Some(int(large_binomial(n, small(&k, "binomial") as u64)));
        }
        let mut d = &n - &k;
        let mut result = Int::ONE;
        for i in 1..=small(&k, "binomial") {
            d = &d + 1;
            result = (&result * &d).floor_div(&Int::from(i)).expect("i > 0");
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

/// `for i in factors: start = start*i % q`, for `q > 0`: in machine words
/// where they fit.
fn product_mod(start: Int, factors: std::ops::RangeInclusive<i64>, q: &Int) -> Int {
    let times = |acc: Int, i: i64| (&acc * &Int::from(i)).py_mod(q).expect("a nonzero modulus");
    let Some(m) = q.as_u64() else {
        return factors.fold(start, times);
    };
    let Some(first) = factors.clone().next() else {
        return start;
    };
    let acc = times(start, first).as_u64().expect("less than q");
    Int::from(factors.skip(1).fold(acc, |acc, i| {
        (u128::from(acc) * i.unsigned_abs() as u128 % u128::from(m)) as u64
    }))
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
            let kf = product_mod(Int::ONE, 2..=k, &aq);
            let df = product_mod(kf.clone(), k + 1..=d, &aq);
            res = product_mod(&res * &df, d + 1..=n, &aq);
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

/// `_eval_rewrite_as_tractable` of `RisingFactorial` and `FallingFactorial`
/// without a `limitvar`.
pub(crate) fn via_gamma_rewrite_tractable(e: &Expr, _args: &[Expr], h: &Hints) -> Option<Expr> {
    if h.is_set("limitvar") {
        not_ported("_eval_rewrite_as_tractable: limitvar");
    }
    let g = rewrite(e, "gamma", true, &Hints::default());
    Some(rewrite(&g, "tractable", true, &Hints::default()))
}

/// `binomial._eval_rewrite_as_tractable(n, k)`.
pub(crate) fn binomial_rewrite_tractable(e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let g = binomial_rewrite_gamma(e, args, &Hints::default())?;
    Some(rewrite(&g, "tractable", true, &Hints::default()))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn large_binomials_follow_pascals_rule() {
        for (n, k) in [(130, 64), (257, 100), (1000, 499), (4096, 81), (65537, 70)] {
            let sum = &large_binomial(n - 1, k) + &large_binomial(n - 1, k - 1);
            assert_eq!(large_binomial(n, k), sum, "binomial({n}, {k})");
        }
        assert_eq!(large_binomial(5, 2), Int::from(10));
        assert_eq!(large_binomial(5, 5), Int::ONE);
    }
}
