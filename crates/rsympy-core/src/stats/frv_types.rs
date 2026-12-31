//! `sympy.stats.frv_types`: the finite distributions.
//!
//! A distribution's methods (`pmf`, `set`, `dict`, `low`, ...) are functions
//! here that match on its class. The Python `set`s and dicts of ints are of
//! Integers here ([`python_int_keys`] says which they are).

use rsympy_num::InOrder;
use rsympy_num::Int;

use crate::construct::raw;
use crate::containers;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::{self, lambda, piecewise::piecewise};
use crate::generated::{ClassId as C, Tag};
use crate::logic::boolalg;
use crate::numbers::{self, s};
use crate::ops;
use crate::py::PyDict;
use crate::relational;
use crate::rounding;
use crate::sets;
use crate::symbol::{dummy, symbol};

use super::deps;
use super::rv::{self, Answer, fuzzy, is_random, param, value_check};
use super::rv_interface::py_bool;

fn int(i: i64) -> Expr {
    Expr::integer(i)
}

/// `1 - p`.
fn one_minus(p: &Expr) -> Expr {
    ops::reflected::sub(&s::one(), p)
}

/// `1/x`.
fn inverse(x: &Expr) -> Expr {
    ops::reflected::div(&s::one(), x)
}

fn log(x: &Expr) -> Expr {
    functions::call(C::Log, vec![x.clone()])
}

fn binomial(n: &Expr, k: &Expr) -> Expr {
    functions::call(C::Binomial, vec![n.clone(), k.clone()])
}

/// `range(start, n + 1)` for a SymPy `n`.
fn range_to(start: i64, n: &Expr) -> Vec<Expr> {
    let Some(n) = n.as_int() else {
        raise(
            ErrorKind::TypeError,
            format!(
                "'{}' object cannot be interpreted as an integer",
                n.class_name()
            ),
        )
    };
    range(start, n)
}

/// `range(start, stop + 1)`.
fn range(start: i64, stop: &Int) -> Vec<Expr> {
    match stop.as_i64() {
        Some(n) if n < 1 << 20 => (start..=n).map(int).collect(),
        None if stop.is_negative() => vec![],
        _ => not_ported("a finite distribution of this size"),
    }
}

/// Raises for what `pmf` takes no density of.
fn check_argument(x: &Expr) {
    if !(x.is_number() || x.is_Symbol() || is_random(x)) {
        raise(
            ErrorKind::ValueError,
            "'x' expected as an argument of type 'number', 'Symbol', or 'RandomSymbol'",
        );
    }
}

/// `Ge(x, low) & Le(x, high) & Contains(x, S.Integers)`.
fn integer_between(x: &Expr, low: &Expr, high: &Expr) -> Expr {
    let c = ops::bitand(&relational::ge(x, low), &relational::le(x, high));
    ops::bitand(&c, &sets::contains_new(x, &sets::integers(), None))
}

/// `cond & x.is_integer`: with a Python bool, or None.
fn and_integer(cond: &Expr, x: &Expr) -> Expr {
    match x.is_integer() {
        Some(true) => boolalg::and(vec![cond.clone(), s::true_()]),
        Some(false) => boolalg::and(vec![cond.clone(), s::false_()]),
        None => raise(
            ErrorKind::TypeError,
            "unsupported operand type(s) for &: 'NoneType'",
        ),
    }
}

/// `Rational(1, q)`.
fn one_over(q: &Expr) -> Expr {
    let Some(q) = q.as_int() else {
        // p*q.q, q.p of the Rational of q
        if q.is_Rational() {
            return ops::div(&s::one(), q);
        }
        if q.is_Float() {
            let q = crate::numbers::float_to_rational(q);
            if q.is_cls(C::Zero) {
                return s::complex_infinity();
            }
            return ops::div(&s::one(), &q);
        }
        raise(ErrorKind::TypeError, format!("invalid input: {q:?}"))
    };
    if q.is_zero() {
        return s::complex_infinity();
    }
    Expr::rational(1, q.clone())
}

// ---------------------------------------------------------------------------
// the methods

/// `dist.is_symbolic`.
pub(crate) fn is_symbolic(d: &Expr) -> bool {
    match d.cls() {
        C::DieDistribution => !d.arg(0).is_number(),
        C::BinomialDistribution | C::BetaBinomialDistribution => !d.arg(0).is_number(),
        C::HypergeometricDistribution | C::RobustSolitonDistribution => {
            !d.args().iter().all(Expr::is_number)
        }
        _ => false,
    }
}

/// `dist.low`.
pub(crate) fn low(d: &Expr) -> Expr {
    match d.cls() {
        C::DieDistribution | C::IdealSolitonDistribution | C::RobustSolitonDistribution => s::one(),
        C::BinomialDistribution | C::BetaBinomialDistribution => s::zero(),
        C::HypergeometricDistribution => {
            let (big_n, m, n) = (d.arg(0), d.arg(1), d.arg(2));
            let v = ops::sub(&ops::add(n, m), big_n);
            let c = relational::strict_greater_than(&s::zero(), &v) != s::false_();
            piecewise(vec![(s::zero(), sets::boolean(c)), (v, s::true_())])
        }
        _ => no_attribute(d, "low"),
    }
}

/// `dist.high`.
pub(crate) fn high(d: &Expr) -> Expr {
    match d.cls() {
        C::DieDistribution
        | C::BinomialDistribution
        | C::BetaBinomialDistribution
        | C::IdealSolitonDistribution
        | C::RobustSolitonDistribution => d.arg(0).clone(),
        C::HypergeometricDistribution => {
            let (m, n) = (d.arg(1), d.arg(2));
            let c = relational::strict_less_than(n, m) != s::false_();
            piecewise(vec![(n.clone(), sets::boolean(c)), (m.clone(), s::true_())])
        }
        _ => no_attribute(d, "high"),
    }
}

fn no_attribute(d: &Expr, name: &str) -> ! {
    raise(
        ErrorKind::AttributeError,
        format!("'{}' object has no attribute '{name}'", d.class_name()),
    )
}

/// Whether `dist.set` and the keys of `dist.dict` are Python ints.
pub(crate) fn python_int_keys(d: &Expr) -> bool {
    matches!(
        d.cls(),
        C::RademacherDistribution | C::HypergeometricDistribution
    )
}

/// `dist.set`: a Set, or the FiniteSet of the Python set it is.
pub(crate) fn set(d: &Expr) -> Expr {
    if is_symbolic(d) && !d.is_cls(C::RobustSolitonDistribution) {
        let (low, high) = match d.cls() {
            C::HypergeometricDistribution => (low(d), high(d)),
            _ => (s::zero(), high(d)),
        };
        return sets::intersection(vec![
            sets::naturals0(),
            sets::interval_with(&low, &high, false, false),
        ]);
    }
    sets::finite_set(set_items(d))
}

/// The items of the Python set `dist.set` of a distribution of known size.
pub(crate) fn set_items(d: &Expr) -> Vec<Expr> {
    match d.cls() {
        C::FiniteDistributionHandmade => containers::dict_keys(d.arg(0)),
        C::DiscreteUniformDistribution => sets::unique(d.args().iter().cloned()),
        C::DieDistribution | C::IdealSolitonDistribution | C::RobustSolitonDistribution => {
            range_to(1, d.arg(0))
        }
        C::BernoulliDistribution => {
            let mut v = sets::unique([d.arg(1).clone(), d.arg(2).clone()]);
            // (a Python set of two small ints has them by their last bits)
            let slot = |e: &Expr| e.as_int().and_then(Int::as_i64).filter(|i| *i >= 0);
            if v.iter().all(|e| slot(e).is_some()) {
                v.in_order_by_key(|e| slot(e).map(|i| i % 8));
            }
            v
        }
        C::BinomialDistribution => match dict(d) {
            Answer::Dict(v) => v.keys().cloned().collect(),
            _ => unreachable!("the size is known"),
        },
        C::BetaBinomialDistribution => range_to(0, d.arg(0)),
        C::HypergeometricDistribution => {
            let int = |i: usize| match d.arg(i).as_int() {
                Some(v) => v.clone(),
                None => not_ported("HypergeometricDistribution.set: no Integers"),
            };
            let (big_n, m, n) = (int(0), int(1), int(2));
            let start = (&(&n + &m) - &big_n).max(Int::from(0));
            let Some(start) = start.as_i64() else {
                not_ported("a finite distribution of this size")
            };
            range(start, &n.min(m))
        }
        C::RademacherDistribution => vec![int(1), int(-1)],
        _ => raise(ErrorKind::NotImplementedError, ""),
    }
}

/// `dist.dict`: a dict, or `Density(dist)` if the size is a symbol.
pub(crate) fn dict(d: &Expr) -> Answer {
    let density = || Answer::Expr(rv::density_node(d, None));
    match d.cls() {
        C::FiniteDistributionHandmade => return Answer::Expr(d.arg(0).clone()),
        C::DiscreteUniformDistribution => {
            let p = Expr::rational(1, d.args().len() as i64);
            return Answer::Dict(set_items(d).into_iter().map(|k| (k, p.clone())).collect());
        }
        C::BinomialDistribution => {
            if is_symbolic(d) {
                return density();
            }
            let (n, succ, fail) = (d.arg(0), d.arg(2), d.arg(3));
            let mut out: PyDict<Expr, Expr> = PyDict::new();
            for k in range_to(0, n) {
                // k*self.succ + (self.n - k)*self.fail
                let key = ops::add(
                    &ops::reflected::mul(&k, succ),
                    &ops::mul(&ops::sub(n, &k), fail),
                );
                out.insert(key, pmf(d, &k));
            }
            return Answer::Dict(out);
        }
        C::IdealSolitonDistribution => {
            let k = d.arg(0);
            if k.is_Symbol() {
                return density();
            }
            let mut out: PyDict<Expr, Expr> = PyDict::new();
            out.insert(s::one(), one_over(k));
            for i in range_to(2, k) {
                let v = one_over(&ops::mul(&i, &ops::sub(&i, &s::one())));
                out.insert(i, v);
            }
            return Answer::Dict(out);
        }
        _ => {}
    }
    if is_symbolic(d) {
        return density();
    }
    Answer::Dict(
        set_items(d)
            .into_iter()
            .map(|k| {
                let v = pmf(d, &k);
                (k, v)
            })
            .collect(),
    )
}

/// `dist.pmf(x)`.
pub(crate) fn pmf(d: &Expr, x: &Expr) -> Expr {
    let otherwise = || (s::zero(), s::true_());
    match d.cls() {
        C::FiniteDistributionHandmade => {
            // (whatever the argument is)
            let x = symbol("x");
            let mut pairs: Vec<(Expr, Expr)> = containers::dict_items(d.arg(0))
                .into_iter()
                .map(|(k, v)| (v, relational::equality(&k, &x)))
                .collect();
            pairs.push(otherwise());
            lambda::lambda(&x, &piecewise(pairs))
        }
        C::DiscreteUniformDistribution => {
            if d.args().contains(x) {
                Expr::rational(1, d.args().len() as i64)
            } else {
                s::zero()
            }
        }
        C::DieDistribution => {
            let sides = d.arg(0);
            check_argument(x);
            let cond = integer_between(x, &s::one(), sides);
            piecewise(vec![(ops::div(&s::one(), sides), cond), otherwise()])
        }
        C::BernoulliDistribution => {
            let (p, succ, fail) = (d.arg(0), d.arg(1), d.arg(2));
            let is = |v: &Expr| {
                if succ.is_a(Tag::Symbol) && fail.is_a(Tag::Symbol) {
                    sets::boolean(x == v)
                } else {
                    relational::equality(x, v)
                }
            };
            piecewise(vec![
                (p.clone(), is(succ)),
                (one_minus(p), is(fail)),
                otherwise(),
            ])
        }
        C::BinomialDistribution => {
            let (n, p) = (d.arg(0), d.arg(1));
            check_argument(x);
            let cond = integer_between(x, &s::zero(), n);
            let f = ops::mul(
                &ops::mul(&binomial(n, x), &ops::pow(p, x)),
                &ops::pow(&one_minus(p), &ops::sub(n, x)),
            );
            piecewise(vec![(f, cond), otherwise()])
        }
        C::BetaBinomialDistribution => {
            let (n, a, b) = (d.arg(0), d.arg(1), d.arg(2));
            let f = ops::mul(
                &binomial(n, x),
                &deps::beta(&ops::add(x, a), &ops::add(&ops::sub(n, x), b)),
            );
            ops::div(&f, &deps::beta(a, b))
        }
        C::HypergeometricDistribution => {
            let (big_n, m, n) = (d.arg(0), d.arg(1), d.arg(2));
            let f = ops::mul(
                &binomial(m, x),
                &binomial(&ops::sub(big_n, m), &ops::sub(n, x)),
            );
            ops::div(&f, &binomial(big_n, n))
        }
        C::RademacherDistribution => lambda::call(&rademacher_pmf(), std::slice::from_ref(x)),
        C::IdealSolitonDistribution => {
            let k = d.arg(0);
            check_argument(x);
            let (cond1, cond2) = soliton_conditions(k, x);
            piecewise(vec![
                (inverse(k), cond1),
                (inverse(&ops::mul(x, &ops::sub(x, &s::one()))), cond2),
                otherwise(),
            ])
        }
        C::RobustSolitonDistribution => robust_pmf(d, x),
        _ => raise(ErrorKind::NotImplementedError, ""),
    }
}

/// `RademacherDistribution.pmf`, a property that is a Lambda.
pub(crate) fn rademacher_pmf() -> Expr {
    let k = dummy(Some("k"), &[]);
    let cond = boolalg::or(vec![
        relational::equality(&k, &int(-1)),
        relational::equality(&k, &int(1)),
    ]);
    lambda::lambda(
        &k,
        &piecewise(vec![(s::half(), cond), (s::zero(), s::true_())]),
    )
}

/// `Eq(x, 1) & x.is_integer` and `Ge(x, 1) & Le(x, k) & x.is_integer`.
fn soliton_conditions(k: &Expr, x: &Expr) -> (Expr, Expr) {
    let cond1 = and_integer(&relational::equality(x, &s::one()), x);
    let c = ops::bitand(&relational::ge(x, &s::one()), &relational::le(x, k));
    (cond1, and_integer(&c, x))
}

/// `RobustSolitonDistribution.R`.
pub(crate) fn robust_r(d: &Expr) -> Expr {
    let (k, delta, c) = (d.arg(0), d.arg(1), d.arg(2));
    let half = numbers::float_from_f64(0.5);
    ops::mul(&ops::mul(c, &log(&ops::div(k, delta))), &ops::pow(k, &half))
}

/// `RobustSolitonDistribution.Z`.
pub(crate) fn robust_z(d: &Expr) -> Expr {
    let (k, delta) = (d.arg(0), d.arg(1));
    let r = robust_r(d);
    let top = rounding::round(&ops::div(k, &r), None);
    let Some(top) = top.as_int().and_then(Int::as_i64) else {
        not_ported("RobustSolitonDistribution.Z: Range of this size")
    };
    // z = 0; for i in Range(1, round(self.k/self.R)): z += (1/i)
    let mut z = s::zero();
    for i in 1..top {
        z = ops::add(&z, &Expr::rational(1, i));
    }
    let z = ops::add(&z, &log(&ops::div(&r, delta)));
    ops::reflected::add(&s::one(), &ops::div(&ops::mul(&z, &r), k))
}

/// `RobustSolitonDistribution.pmf(x)`.
fn robust_pmf(d: &Expr, x: &Expr) -> Expr {
    let (k, delta) = (d.arg(0), d.arg(1));
    check_argument(x);
    let (cond1, cond2) = soliton_conditions(k, x);
    let rho = piecewise(vec![
        (one_over(k), cond1),
        (one_over(&ops::mul(x, &ops::sub(x, &s::one()))), cond2),
        (s::zero(), s::true_()),
    ]);
    let r = robust_r(d);
    let spike = rounding::round(&ops::div(k, &r), None);
    let cond1 = ops::bitand(
        &relational::ge(x, &s::one()),
        &relational::le(x, &ops::sub(&spike, &s::one())),
    );
    let cond2 = relational::equality(x, &spike);
    let tau = piecewise(vec![
        (ops::div(&r, &ops::mul(k, x)), cond1),
        (
            ops::div(&ops::mul(&r, &log(&ops::div(&r, delta))), k),
            cond2,
        ),
        (s::zero(), s::true_()),
    ]);
    ops::div(&ops::add(&rho, &tau), &robust_z(d))
}

// ---------------------------------------------------------------------------
// check

/// `dist.check(*dist.args)`.
pub(crate) fn check(d: &Expr) {
    let zero = s::zero();
    let one = s::one();
    let probability = |p: &Expr, message: &str| {
        value_check(
            &[
                fuzzy(&relational::ge(p, &zero)),
                fuzzy(&relational::le(p, &one)),
            ],
            message,
        );
    };
    let count = |n: &Expr| {
        value_check(
            &[n.is_integer(), n.is_nonnegative()],
            "must be nonnegative integer.",
        );
    };
    // k.is_integer and k.is_positive
    let positive_integer = |k: &Expr| {
        let v = match k.is_integer() {
            Some(true) => k.is_positive(),
            v => v,
        };
        value_check(&[v], "'k' must be a positive integer.");
    };
    match d.cls() {
        C::FiniteDistributionHandmade => {
            let values = containers::dict_values(d.arg(0));
            for p in &values {
                probability(p, "Probability at a point must be between 0 and 1.");
            }
            let val = super::frv::py_sum(values);
            if relational::equality(&val, &one) == s::false_() {
                raise(ErrorKind::ValueError, "Total Probability must be 1.");
            }
        }
        C::DiscreteUniformDistribution => {
            if sets::unique(d.args().iter().cloned()).len() != d.args().len() {
                raise(
                    ErrorKind::ValueError,
                    "Repeated args detected but set expected.",
                );
            }
        }
        C::DieDistribution => {
            let sides = d.arg(0);
            value_check(
                &[sides.is_positive(), sides.is_integer()],
                "number of sides must be a positive integer.",
            );
        }
        C::BernoulliDistribution => {
            probability(d.arg(0), "p should be in range [0, 1].");
        }
        C::BinomialDistribution => {
            count(d.arg(0));
            let p = d.arg(1);
            value_check(
                &[
                    fuzzy(&relational::le(p, &one)),
                    fuzzy(&relational::ge(p, &zero)),
                ],
                "p should be in range [0, 1].",
            );
        }
        C::BetaBinomialDistribution => {
            count(d.arg(0));
            for v in &d.args()[1..] {
                value_check(&[fuzzy(&relational::gt(v, &zero))], "must be: > 0 .");
            }
        }
        C::HypergeometricDistribution => d.args().iter().for_each(count),
        C::IdealSolitonDistribution => positive_integer(d.arg(0)),
        C::RobustSolitonDistribution => {
            let (k, delta, c) = (d.arg(0), d.arg(1), d.arg(2));
            positive_integer(k);
            // Gt(delta, 0) and Le(delta, 1)
            let first = relational::strict_greater_than(delta, &zero);
            let v = if py_bool(&first) {
                relational::less_than(delta, &one)
            } else {
                first
            };
            value_check(
                &[fuzzy(&v)],
                "'delta' must be a real number in the interval (0,1)",
            );
            value_check(&[c.is_positive()], "'c' must be a positive real number.");
        }
        _ => {}
    }
}

/// `rv(name, cls, *args, check=check)`: `name` converted when its turn
/// comes.
pub(crate) fn rv(name: impl FnOnce() -> Expr, cls: C, args: Vec<Expr>, check_args: bool) -> Expr {
    let dist = raw(cls, args);
    if check_args {
        check(&dist);
    }
    rv::single_rv(C::SingleFinitePSpace, &name(), &dist)
}

/// The attribute `p` of a DiscreteUniformDistribution, or a named argument.
pub(crate) fn p(d: &Expr) -> Expr {
    if d.is_cls(C::DiscreteUniformDistribution) {
        return Expr::rational(1, d.args().len() as i64);
    }
    param(d, "p")
}
