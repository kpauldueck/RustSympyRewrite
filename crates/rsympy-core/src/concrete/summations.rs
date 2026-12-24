//! `sympy.concrete.summations`: `Sum.doit` and the functions behind it.

use crate::basic::{Pattern, SubsArgs, subs};
use crate::derivative::is_deep;
use crate::error::{ErrorKind, catch_kind, not_ported, raise};
use crate::expr::Expr;
use crate::exprtools::py_gt;
use crate::facts::Fact;
use crate::functions::combnumbers::{bernoulli, harmonic, harmonic_m};
use crate::functions::piecewise::piecewise;
use crate::functions::{Hints, exp, log};
use crate::generated::ClassId as C;
use crate::matching::replace_where;
use crate::numbers::{py_eq, s};
use crate::ops;
use crate::powsimp::{Combine, powsimp};
use crate::py::PyDict;
use crate::relational::equality;
use crate::symbol::{dummy, wild, wild_with};

use super::hooks::{self, PolynomialError};
use super::with_int_limits::{LimitRef, reversed_limits};
use super::{Limit, limit3, limits, with_limits};

mod convergence;
mod hyper;
mod residues;

pub use convergence::{euler_maclaurin, is_absolutely_convergent, is_convergent};
pub use hyper::eval_sum_hyper;
pub use residues::eval_sum_residue;

/// `Sum(f, (i, a, b))`.
fn sum3(f: &Expr, i: &Expr, a: &Expr, b: &Expr) -> Expr {
    super::sum(f, &[Limit::Expr(limit3(i, a, b))])
}

/// `range(count)` for a SymPy Integer.
pub(super) fn sum_range(count: &Expr) -> std::ops::Range<i64> {
    match count.as_int() {
        Some(n) => {
            0..n.as_i64()
                .unwrap_or(if n.is_negative() { 0 } else { i64::MAX })
        }
        None => raise(
            ErrorKind::TypeError,
            format!(
                "'{}' object cannot be interpreted as an integer",
                count.class_name()
            ),
        ),
    }
}

/// `summation(f, *symbols)`.
pub fn summation(f: &Expr, symbols: &[Limit]) -> Expr {
    super::sum(f, symbols).doit(&Hints::flags(&[("deep", false)]))
}

/// `a.is_comparable and b.is_comparable and a > b`.
fn reversed(a: &Expr, b: &Expr) -> bool {
    a.is_comparable() && b.is_comparable() && py_gt(a, b)
}

/// `(b + 1, a - 1)` when the limits are `reversed`, which the callers then
/// use instead, as if from the start: limits still reversed go back and
/// forth until Python gives up.
fn swapped(a: &Expr, b: &Expr) -> Option<(Expr, Expr)> {
    if !reversed(a, b) {
        return None;
    }
    let (a, b) = (b + 1, a - 1);
    if reversed(&a, &b) {
        raise(
            ErrorKind::RecursionError,
            "maximum recursion depth exceeded",
        );
    }
    Some((a, b))
}

/// `_dummy_with_inherited_properties_concrete(limits)`: a Dummy that has
/// the properties the limits imply and the variable does not have.
pub(crate) fn dummy_with_inherited_properties(limit: &Expr) -> Option<Expr> {
    const TO_CONSIDER: [Fact; 14] = [
        Fact::ExtendedNonnegative,
        Fact::Nonnegative,
        Fact::ExtendedNonpositive,
        Fact::Nonpositive,
        Fact::ExtendedPositive,
        Fact::Positive,
        Fact::ExtendedNegative,
        Fact::Negative,
        Fact::Integer,
        Fact::Rational,
        Fact::Finite,
        Fact::Zero,
        Fact::Real,
        Fact::ExtendedReal,
    ];
    let known = limit.arg(0).assumptions_kb();
    let (mut to_keep, mut to_add) = (Vec::new(), Vec::new());
    for fact in TO_CONSIDER {
        if known.get(fact) == Some(true) {
            to_keep.push((fact, true));
        } else if limit.args()[1..].iter().all(|i| i.is(fact) == Some(true)) {
            to_add.push((fact, true));
        }
    }
    if to_add.is_empty() {
        return None;
    }
    to_keep.extend(to_add);
    Some(dummy(Some("d"), &to_keep))
}

/// The start of `Sum.doit` and `Product.doit`: evaluates with variables
/// whose assumptions match the limits, if some do not have them.
pub(super) fn with_matching_dummies(e: &Expr, hints: &Hints) -> Option<Expr> {
    let mut reps: PyDict<Expr, Expr> = PyDict::new();
    for xab in limits(e) {
        if let Some(d) = dummy_with_inherited_properties(xab) {
            reps.insert(xab.arg(0).clone(), d);
        }
    }
    if reps.is_empty() {
        return None;
    }
    let undo = reps.iter().map(|(k, v)| (v.clone(), k.clone())).collect();
    let new = e.xreplace(&reps);
    if new.is_cls(C::Sum) && new.arg(0).is_Matrix() {
        return Some(matrix_doit(&new).map_or_else(|| e.clone(), |did| did.xreplace(&undo)));
    }
    Some(new.doit(hints).xreplace(&undo))
}

/// What `Sum.doit` does with a sum of matrices, `None` where it gives
/// `None`: the limits have no matching assumptions to add.
fn matrix_doit(e: &Expr) -> Option<Expr> {
    let expanded = e.expand(true, &Hints::default());
    if *e != expanded {
        return Some(expanded.doit(&Hints::default()));
    }
    // _eval_matrix_sum(self)
    for limit in limits(e) {
        let (i, a, b) = (limit.arg(0), limit.arg(1), limit.arg(2));
        let dif = b - a;
        if !dif.is_Integer() {
            continue;
        }
        let newf = if dif.p().is_negative() {
            eval_sum_direct(&-e.arg(0), &limit3(i, &(b + 1), &(a - 1)))
        } else {
            eval_sum_direct(e.arg(0), limit)
        };
        return Some(newf.doit(&Hints::default()));
    }
    None
}

/// `Sum.doit(**hints)`.
pub(crate) fn doit(e: &Expr, hints: &Hints) -> Expr {
    let function = e.arg(0);
    let mut f = if is_deep(hints) {
        function.doit(hints)
    } else {
        function.clone()
    };

    // first make sure any definite limits have summation
    // variables with matching assumptions
    if let Some(did) = with_matching_dummies(e, hints) {
        return did;
    }

    if function.is_Matrix() {
        return matrix_doit(e).unwrap_or_else(|| not_ported("Sum.doit() that gives None"));
    }

    for (n, limit) in limits(e).iter().enumerate() {
        let (i, mut a, mut b) = (limit.arg(0), limit.arg(1).clone(), limit.arg(2).clone());
        let dif = &b - &a;
        if py_eq(&dif, &s::negative_one()) {
            // Any summation over an empty set is zero
            return s::zero();
        }
        if dif.is_integer() == Some(true) && dif.is_negative() == Some(true) {
            (a, b) = (&b + 1, &a - 1);
            f = -f;
        }

        match eval_sum(&f, &limit3(i, &a, &b)) {
            Some(newf) => f = newf,
            None if f == *function => {
                return eval_zeta_function(e, &f, i, &a, &b).unwrap_or_else(|| e.clone());
            }
            None => return with_limits(C::Sum, &f, &limits(e)[n..]),
        }
    }

    // eval_sum could return partially unevaluated
    // result with Piecewise.  In this case we won't
    // doit() recursively.
    if is_deep(hints) && !f.is_cls(C::Piecewise) {
        if f == *e {
            // the hypergeometric series diverges, which leaves the sum as
            // the only piece, and SymPy asks it again until Python gives up
            raise(
                ErrorKind::RecursionError,
                "maximum recursion depth exceeded",
            );
        }
        return f.doit(hints);
    }
    f
}

/// `self.eval_zeta_function(f, (i, a, b))`.
pub fn eval_zeta_function(e: &Expr, f: &Expr, i: &Expr, a: &Expr, b: &Expr) -> Option<Expr> {
    if let Some((a, b)) = swapped(a, b) {
        return eval_zeta_function(e, f, i, &a, &b);
    }
    if !b.is_cls(C::Infinity) {
        return None;
    }
    let free_of_i = |name| wild_with(name, vec![Pattern::Expr(i.clone())], vec![], &[]);
    let (w, y, z) = (free_of_i("w"), free_of_i("y"), free_of_i("z"));
    let result = f.match_(&(&w * i + &y).pow(&-&z))?;
    if result.is_empty() {
        return None;
    }
    let get = |k: &Expr| result.get(k).expect("matched").clone();
    let (w, y, z) = (get(&w), get(&y), get(&z));
    let coeff = ops::reflected::div(&s::one(), &w.pow(&z));
    let q = y / w + a;
    let zeta = crate::functions::zeta::zeta(&z, &q);
    let excluded = crate::sets::contains_new(&-&q, &crate::sets::naturals0(), None);
    Some(piecewise(vec![
        (
            coeff * zeta,
            crate::logic::boolalg::and(vec![
                crate::logic::boolalg::not(&excluded),
                ops::gt(&crate::functions::re(&z), &s::one()),
            ]),
        ),
        (e.clone(), s::true_()),
    ]))
}

/// `Sum._eval_difference_delta(n, step)`.
pub fn eval_difference_delta(e: &Expr, n: &Expr, step: &Expr) -> Expr {
    let (last, inner) = limits(e).split_last().expect("a limit");
    let (k, upper) = (last.arg(0), last.arg(2));
    let new_upper = upper.subs(n, &(n + step));
    let f = if inner.is_empty() {
        e.arg(0).clone()
    } else {
        with_limits(C::Sum, e.arg(0), inner)
    };
    sum3(&f, k, &(upper + 1), &new_upper).doit(&Hints::default())
}

/// `Sum._eval_simplify(**kwargs)`.
pub fn eval_simplify(e: &Expr, hints: &Hints) -> Expr {
    let mut function = e.arg(0).clone();
    if is_deep(hints) {
        function = hooks::simplify_with(&function, hints);
    }

    // split the function into adds
    let (mut s_t, mut o_t) = (Vec::new(), Vec::new());
    for term in function.expand(true, &Hints::default()).add_args() {
        if term.has_cls(C::Sum) {
            // if there is an embedded sum here
            // it is of the form x * (Sum(whatever))
            // hence we make a Mul out of it, and simplify all interior sum terms
            let out_terms = term
                .expand(true, &Hints::default())
                .mul_args()
                .iter()
                .map(|t| {
                    if t.is_cls(C::Sum) {
                        eval_simplify(t, hints)
                    } else {
                        t.clone()
                    }
                })
                .collect();
            // turn it back into a Mul
            s_t.push(crate::mul::mul(out_terms));
        } else {
            o_t.push(term);
        }
    }

    // next try to combine any interior sums for further simplification
    let mut terms = vec![crate::simplify::sums::sum_combine(&s_t)];
    terms.extend(o_t);
    crate::simplify::sums::factor_sum(&crate::add::add(terms), limits(e))
}

/// `Sum.reverse_order(*indices)`.
pub fn reverse_order(e: &Expr, indices: &[LimitRef]) -> Expr {
    let (sign, limits) = reversed_limits(e, indices);
    with_limits(C::Sum, &(Expr::integer(sign) * e.arg(0)), &limits)
}

/// `Sum._eval_rewrite_as_Product(...)`.
pub(crate) fn rewrite_product(e: &Expr, _args: &[Expr], _h: &Hints) -> Option<Expr> {
    (e.arg(0).is_extended_real() == Some(true))
        .then(|| log(&with_limits(C::Product, &exp(e.arg(0)), limits(e))))
}

/// `telescopic_direct(L, R, n, (i, a, b))`: the direct summation of the
/// terms of a telescopic sum.
pub fn telescopic_direct(l: &Expr, r: &Expr, n: &Expr, limits: &Expr) -> Expr {
    let (i, a, b) = (limits.arg(0), limits.arg(1), limits.arg(2));
    crate::add::add(
        sum_range(n)
            .map(|m| l.subs(i, &(a + m)) + r.subs(i, &(b - m)))
            .collect(),
    )
}

/// `telescopic(L, R, (i, a, b))`: tries to perform the summation using the
/// telescopic property.
pub fn telescopic(l: &Expr, r: &Expr, limits: &Expr) -> Option<Expr> {
    let i = limits.arg(0);
    if l.is_Add() || r.is_Add() {
        return None;
    }

    // We want to solve(L.subs(i, i + m) + R, m)
    // First we try a simple match since this does things that
    // solve doesn't do, e.g. solve(cos(k+m)-cos(k), m) gives
    // a more complicated solution than m == 0.
    let k = wild("k", &[]);
    let sol = (-r).match_(&l.subs(i, &(i + &k)));
    let s_ = sol
        .and_then(|sol| sol.get(&k).cloned())
        // (else: invalid match or match didn't work)
        .filter(|s_| s_.is_Integer() && py_eq(&(l.subs(i, &(i + s_)) + r), &s::zero()));

    // But there are things that match doesn't do that solve
    // can do, e.g. determine that 1/(x + m) = 1/(1 - x) when m = 1
    let s_ = match s_ {
        Some(s_) => s_,
        None => hooks::telescopic_shift(l, r, i)?,
    };
    match s_.p().signum() {
        -1 => Some(telescopic_direct(r, l, &ops::abs(&s_), limits)),
        1 => Some(telescopic_direct(l, r, &s_, limits)),
        _ => None,
    }
}

/// `eval_sum(f, limits)`.
pub fn eval_sum(f: &Expr, limits: &Expr) -> Option<Expr> {
    let (i, a, b) = (limits.arg(0), limits.arg(1), limits.arg(2));
    if f.is_zero() == Some(true) {
        return Some(s::zero());
    }
    if !f.free_symbols().contains(i) {
        return Some(f * (b - a + 1));
    }
    if a == b {
        return Some(f.subs(i, a));
    }
    if let Some((a, b)) = swapped(a, b) {
        return eval_sum(f, &limit3(i, &a, &b));
    }
    if f.is_cls(C::Piecewise)
        && !f
            .args()
            .iter()
            .any(|arg| arg.arg(1).free_symbols().contains(i))
    {
        // Piecewise conditions do not depend on the dummy summation variable,
        // therefore we can fold:     Sum(Piecewise((e, c), ...), limits)
        //                        --> Piecewise((Sum(e, limits), c), ...)
        let mut newargs = Vec::new();
        for arg in f.args() {
            newargs.push((eval_sum(arg.arg(0), limits)?, arg.arg(1).clone()));
        }
        return Some(piecewise(newargs));
    }
    let mut f = f.clone();
    if f.has_cls(C::KroneckerDelta) {
        f = replace_where(&f, &|x| x.is_cls(C::Sum), &hooks::factor);
        if super::delta::has_simple_delta(&f, i) {
            return Some(super::delta::deltasummation(&f, limits, false));
        }
    }

    let dif = b - a;
    let definite = dif.is_Integer();
    // Doing it directly may be faster if there are very few terms.
    if definite
        && dif
            .as_int()
            .is_some_and(|d| *d < rsympy_num::Int::from(100))
    {
        return Some(eval_sum_direct(&f, limits));
    }
    if f.is_cls(C::Piecewise) {
        return None;
    }
    // Try to do it symbolically. Even when the number of terms is
    // known, this can save time when b-a is big.
    if let Some(value) = eval_sum_symbolic(&f.expand(true, &Hints::default()), limits) {
        return Some(value);
    }
    // Do it directly
    definite.then(|| eval_sum_direct(&f, limits))
}

fn as_two_terms(e: &Expr) -> (Expr, Expr) {
    if e.is_Mul() {
        return crate::mul::as_two_terms(e);
    }
    let tail = crate::add::new_rawargs(e, e.args()[1..].to_vec());
    (e.arg(0).clone(), tail)
}

fn not_nan(r: Expr) -> Option<Expr> {
    (!r.is_cls(C::NaN)).then_some(r)
}

/// What `eval_sum_direct` and `eval_sum_symbolic` do first with a Mul:
/// takes out what is free of `i`, through the sum `f` of the rest.
fn factored_out(expr: &Expr, i: &Expr, sum: &dyn Fn(&Expr) -> Option<Expr>) -> Option<Expr> {
    // Try factor out everything not including i
    let (without_i, with_i) = expr.as_independent(&[Pattern::Expr(i.clone())], None);
    if !py_eq(&without_i, &s::one()) {
        let s_ = sum(&with_i).filter(Expr::truthy)?;
        return not_nan(without_i * s_);
    }
    // Try term by term
    let (l, r) = as_two_terms(expr);
    if !l.has(i)
        && let Some(sr) = sum(&r).filter(Expr::truthy)
    {
        return Some(l * sr);
    }
    if !r.has(i)
        && let Some(sl) = sum(&l).filter(Expr::truthy)
    {
        return Some(sl * r);
    }
    None
}

/// `eval_sum_direct(expr, limits)`: evaluate expression directly, but
/// perform some simple checks first to possibly result in a smaller
/// expression and faster execution.
pub fn eval_sum_direct(expr: &Expr, limits: &Expr) -> Expr {
    let (i, a, b) = (limits.arg(0), limits.arg(1), limits.arg(2));
    let dif = b - a;
    let direct = |e: &Expr| Some(eval_sum_direct(e, limits));

    // Linearity
    if expr.is_Mul()
        && let Some(r) = factored_out(expr, i, &direct)
    {
        return r;
    }
    // do this whether its an Add or Mul
    // e.g. apart(1/(25*i**2 + 45*i + 14)) and
    // apart(1/((5*i + 2)*(5*i + 7))) ->
    // -1/(5*(5*i + 7)) + 1/(5*(5*i + 2))
    let expr = match hooks::apart(expr, i) {
        Ok(e) => e, // see if it becomes an Add
        Err(PolynomialError) => expr.clone(),
    };
    if expr.is_Add() {
        // Try factor out everything not including i
        let (without_i, with_i) = expr.as_independent(&[Pattern::Expr(i.clone())], None);
        let r = if !py_eq(&without_i, &s::zero()) {
            let s_ = eval_sum_direct(&with_i, limits);
            s_.truthy().then(|| without_i * (&dif + 1) + s_)
        } else {
            // Try term by term
            let (l, r) = as_two_terms(&expr);
            Some(eval_sum_direct(&l, limits) + eval_sum_direct(&r, limits))
        };
        if let Some(r) = r.and_then(not_nan) {
            return r;
        }
    }

    crate::add::add(
        sum_range(&(dif + 1))
            .map(|j| expr.subs(i, &(a + j)))
            .collect(),
    )
}

/// `eval_sum_symbolic(f, limits)`.
pub fn eval_sum_symbolic(f: &Expr, limits: &Expr) -> Option<Expr> {
    let f_orig = f;
    let (i, a, b) = (limits.arg(0), limits.arg(1), limits.arg(2));
    if !f.has(i) {
        return Some(f * (b - a + 1));
    }
    let symbolic = |e: &Expr| eval_sum_symbolic(e, limits);

    // Linearity
    if f.is_Mul()
        && let Some(r) = factored_out(f, i, &symbolic)
    {
        return Some(r);
    }

    // do this whether its an Add or Mul
    // e.g. apart(1/(25*i**2 + 45*i + 14)) and
    // apart(1/((5*i + 2)*(5*i + 7))) ->
    // -1/(5*(5*i + 7)) + 1/(5*(5*i + 2))
    let f = &match hooks::apart(f, i) {
        Ok(f) => f,
        Err(PolynomialError) => f.clone(),
    };

    if f.is_Add() {
        let (l, r) = as_two_terms(f);
        if let Some(lrsum) = telescopic(&l, &r, limits).filter(Expr::truthy) {
            return Some(lrsum);
        }

        // Try factor out everything not including i
        let (without_i, with_i) = f.as_independent(&[Pattern::Expr(i.clone())], None);
        let r = if !py_eq(&without_i, &s::zero()) {
            symbolic(&with_i)
                .filter(Expr::truthy)
                .map(|s_| without_i * (b - a + 1) + s_)
        } else {
            // Try term by term
            let (lsum, rsum) = (symbolic(&l), symbolic(&r));
            lsum.zip(rsum).map(|(l, r)| l + r)
        };
        if let Some(r) = r.and_then(not_nan) {
            return Some(r);
        }
    }

    // Polynomial terms with Faulhaber's formula
    let n = wild("n", &[]);
    if let Some(result) = f.match_(&i.pow(&n)) {
        let n = result.get(&n).expect("matched");
        if let Some(p) = n.as_int() {
            if !p.is_negative() {
                let (up, down) = (b.is_cls(C::Infinity), a.is_cls(C::NegativeInfinity));
                if up != down {
                    return Some(s::infinity());
                }
                let m = n + 1;
                return Some(
                    ((bernoulli(&m, Some(&(b + 1))) - bernoulli(&m, Some(a))) / &m)
                        .expand(true, &Hints::default()),
                );
            } else if a.as_int().is_some_and(|a| a.is_positive()) {
                if n.is_cls(C::NegativeOne) {
                    return Some(harmonic(b) - harmonic(&(a - 1)));
                }
                let m = ops::abs(n);
                return Some(harmonic_m(b, &m) - harmonic_m(&(a - 1), &m));
            }
        }
    }

    let infinite = |e: &Expr| e.has_cls(C::Infinity) || e.has_cls(C::NegativeInfinity);
    if !(infinite(a) || infinite(b)) {
        // Geometric terms
        if let Some(r) = geometric(f, i, a, b) {
            return Some(r);
        }

        if let Some(r) = super::gosper::gosper_sum(f, limits) {
            if r.is_Mul() || r.is_Add() {
                return Some(gosper_pieces(&r, f_orig, limits));
            }
            if !r.is_cls(C::NaN) {
                return Some(r);
            }
        }
    }

    if let Some(h) = eval_sum_hyper(f_orig, limits) {
        return Some(h);
    }
    if let Some(r) = eval_sum_residue(f_orig, limits) {
        return Some(r);
    }

    let factored = hooks::factor(f_orig);
    if factored != *f_orig {
        return symbolic(&factored);
    }
    None
}

/// The geometric terms of `eval_sum_symbolic`.
fn geometric(f: &Expr, i: &Expr, a: &Expr, b: &Expr) -> Option<Expr> {
    let free_of_i = |name| wild_with(name, vec![Pattern::Expr(i.clone())], vec![], &[]);
    let (c1, c2, c3) = (free_of_i("c1"), free_of_i("c2"), free_of_i("c3"));
    let wexp = wild("wexp", &[]);

    // Here we first attempt powsimp on f for easier matching with the
    // exponential pattern, and attempt expansion on the exponent for easier
    // matching with the linear pattern.
    let mut e = powsimp(f, Combine::All).match_(&c1.pow(&wexp))?;
    let e_exp = e
        .remove(&wexp)
        .expect("matched")
        .expand(true, &Hints::default())
        .match_(&(&c2 * i + &c3))?;
    for (k, v) in e_exp {
        e.insert(k, v);
    }
    let pairs: Vec<(Expr, Expr)> = e.into_iter().collect();
    let at = |x: Expr| subs(&x, SubsArgs::Unordered(pairs.clone()), false);

    let p = at(c1.pow(&c3));
    let q = at(c1.pow(&c2));

    let r = &p * (q.pow(a) - q.pow(&(b + 1))) / (s::one() - &q);
    let l = p * (b - a + 1);
    Some(piecewise(vec![
        (l, equality(&q, &s::one())),
        (r, s::true_()),
    ]))
}

/// The pieces of `eval_sum_symbolic` for the answer `r` of `gosper_sum`:
/// the values of the parameters where its denominator is zero apart.
fn gosper_pieces(r: &Expr, f_orig: &Expr, limits: &Expr) -> Expr {
    let bounds: Vec<Expr> = limits.args()[1..]
        .iter()
        .flat_map(Expr::free_symbols)
        .collect();
    let den = crate::exprtools::denom(&hooks::together(r));
    let den_free = den.free_symbols();
    let den_sym: Vec<Expr> = r
        .free_symbols()
        .into_iter()
        .filter(|v| !bounds.contains(v) && den_free.contains(v))
        .collect();
    let mut args = Vec::new();
    for v in crate::compare::ordered(den_sym) {
        let piece = catch_kind(ErrorKind::NotImplementedError, || {
            let m = match hooks::solve(&den, &v).first() {
                Some(s0) => equality(&v, s0),
                None => s::false_(),
            };
            (m != s::false_()).then(|| {
                let sum = super::sum(
                    &f_orig.subs(m.arg(0), m.arg(1)),
                    &[Limit::Expr(limits.clone())],
                );
                (sum.doit(&Hints::default()), m)
            })
        });
        if let Some(piece) = piece {
            args.extend(piece);
            break;
        }
    }
    args.push((r.clone(), s::true_()));
    piecewise(args)
}
