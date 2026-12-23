//! Functions that have a formula of their own kind: shifted sums,
//! polynomials, Lerch transcendents, the classical sums at 1 and -1; and the
//! basis that works for every other function.

use crate::compare::py_sort_by;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expand::expand_func;
use crate::expr::Expr;
use crate::functions::complexes::unpolarify;
use crate::functions::cos;
use crate::functions::factorials::{factorial, rf};
use crate::functions::gamma::gamma;
use crate::mul::mul;
use crate::numbers::s;
use crate::ops;
use crate::py::PyDict;
use crate::symbol::dummy;

use super::deps::{self, Poly, apart, lerchphi, simplify};
use super::formula::Formula;
use super::functions::{
    HyperFunction, bucket, is_at_most_zero, is_lt, is_zero, range_len, sift_mod1, sort_by_value,
};
use super::matrix::Mat;
use super::operators::{Operator, product, x};

/// `l.remove(x)`.
fn removed(l: &[Expr], x: &Expr) -> Vec<Expr> {
    let mut l = l.to_vec();
    let i = l.iter().position(|y| y == x).expect("x is in the list");
    l.remove(i);
    l
}

/// `try_shifted_sum(func, z)`: recognises a hypergeometric sum that starts
/// from k > 0. The function, the operators and what is to be added.
pub fn try_shifted_sum(
    func: &HyperFunction,
    z: &Expr,
) -> Option<(HyperFunction, Vec<Operator>, Expr)> {
    let zero = s::zero();
    let (abuckets, bbuckets) = (sift_mod1(&func.ap), sift_mod1(&func.bq));
    let [r] = bucket(&abuckets, &zero) else {
        return None;
    };
    if is_at_most_zero(r) {
        return None;
    }
    let mut l = bucket(&bbuckets, &zero).to_vec();
    if l.is_empty() {
        return None;
    }
    sort_by_value(&mut l);
    let k = &l[0];
    if is_at_most_zero(k) {
        return None;
    }

    let nap = removed(&func.ap, r);
    let nbq = removed(&func.bq, k);
    let k = &(k - 1);
    let nap: Vec<Expr> = nap.iter().map(|x| x - k).collect();
    let nbq: Vec<Expr> = nbq.iter().map(|x| x - k).collect();

    let mut ops: Vec<Operator> = (0..range_len(&(r - 1)))
        .map(|n| Operator::shift_a(&Expr::integer(n + 1)))
        .collect();
    ops.reverse();

    let mut fac = factorial(k) / z.pow(k);
    fac = fac * product(&nbq, |b| rf(b, k));
    fac = fac / product(&nap, |a| rf(a, k));

    ops.push(Operator::mult(&fac));

    let mut p = s::zero();
    for n in 0..range_len(k) {
        let n = &Expr::integer(n);
        let mut m = z.pow(n) / factorial(n);
        m = m * product(&nap, |a| rf(a, n));
        m = m / product(&nbq, |b| rf(b, n));
        p = p + m;
    }

    Some((HyperFunction::new(&nap, &nbq), ops, -p))
}

/// `try_polynomial(func, z)`: recognises polynomial cases; the order must be
/// fully reduced.
pub fn try_polynomial(func: &HyperFunction, z: &Expr) -> Option<Expr> {
    let zero = s::zero();
    let not_above = |params: &[Expr]| {
        let mut l = bucket(&sift_mod1(params), &zero).to_vec();
        sort_by_value(&mut l);
        l.retain(is_at_most_zero);
        l
    };
    let al0 = not_above(&func.ap);
    let bl0 = not_above(&func.bq);

    if let Some(last) = bl0.last()
        && al0.iter().all(|a| is_lt(a, last))
    {
        return Some(s::infinity());
    }
    let a = al0.last()?;
    let mut fac = s::one();
    let mut res = s::one();
    for n in 0..range_len(&-a) {
        fac = fac * z;
        fac = fac / (n + 1);
        fac = fac * product(&func.ap, |a| a + n);
        fac = fac / product(&func.bq, |b| b + n);
        res = res + &fac;
    }
    Some(res)
}

/// `terms[a]`: a term `c/(t - a)**k` of a partial fraction decomposition as
/// the pair `(c, k)`.
type Terms = PyDict<Expr, Vec<(Expr, i64)>>;

/// An exponent as `range` and `sort` use it.
fn exponent(n: &Expr) -> i64 {
    match n.as_int().and_then(|i| i.as_i64()) {
        Some(n) if n < 1 << 20 => n,
        _ => not_ported("try_lerchphi: an exponent that is no small integer"),
    }
}

/// The summation coefficient of `func` as a rational function of `t`:
/// numerator and denominator. `None` if it is not one.
pub fn lerchphi_coefficient(func: &HyperFunction, t: &Expr) -> Option<(Expr, Expr)> {
    let zero = s::zero();
    let (abuckets, bbuckets) = (sift_mod1(&func.ap), sift_mod1(&func.bq));

    for key in abuckets.keys() {
        if *key != zero && !bbuckets.contains_key(key) {
            return None;
        }
    }
    if bbuckets.keys().any(|k| !abuckets.contains_key(k)) {
        return None;
    }
    if !abuckets.contains_key(&zero) {
        return None;
    }

    let mut numer = s::one();
    let mut denom = s::one();
    for (key, avalue) in abuckets.iter() {
        let mut bvalue = bucket(&bbuckets, key).to_vec();
        if *key == zero {
            // Account for the additional n! in denominator
            bvalue.push(s::one());
        }
        if avalue.len() != bvalue.len() {
            return None;
        }
        // Note that since order has been reduced fully, all the b are
        // bigger than all the a they differ from by an integer. In particular
        // if there are any negative b left, this function is not well-defined.
        for (a, b) in avalue.iter().zip(&bvalue) {
            if (a - b).is_positive() == Some(true) {
                let k = &(a - b);
                numer = numer * rf(&(b + t), k);
                denom = denom * rf(b, k);
            } else {
                let k = &(b - a);
                numer = numer * rf(a, k);
                denom = denom * rf(&(a + t), k);
            }
        }
    }
    Some((numer, denom))
}

/// `try_lerchphi(func)`: an expression in terms of Lerch transcendents.
pub fn try_lerchphi(func: &HyperFunction) -> Option<Formula> {
    // This is described in Roach's paper, section 18. The reduction to
    // polylog is handled by expand_func.
    let t = &dummy(Some("t"), &[]);
    let (numer, denom) = lerchphi_coefficient(func, t)?;

    // Now do a partial fraction decomposition.
    // We assemble two structures: a list monomials of pairs (a, b)
    // representing a*t**b (b a non-negative integer), and a dict terms, where
    // terms[a] = [(b, c)] means that there is a term b/(t-a)**c.
    let part = apart(&(numer / denom), t);
    let mut monomials: Vec<(Expr, i64)> = Vec::new();
    let mut terms: Terms = PyDict::new();
    for arg in part.add_args() {
        let (numer, denom) = arg.as_numer_denom();
        if !denom.has(t) {
            let p = Poly::new(&numer, t);
            if !p.is_monomial() {
                raise(ErrorKind::TypeError, "p should be monomial");
            }
            let (b, a) = p.leading_term();
            monomials.push((a / &denom, b));
            continue;
        }
        if numer.has(t) {
            raise(
                ErrorKind::NotImplementedError,
                "Need partial fraction decomposition with linear denominators",
            );
        }
        let (indep, term) = pole(&denom, t);
        let (a, n) = term;
        terms
            .setdefault_with(a, Vec::new)
            .push((numer / indep, n));
    }
    Some(lerchphi_formula(func, monomials, terms))
}

/// Reads `denom` as `indep*(t + a)**n`.
fn pole(denom: &Expr, t: &Expr) -> (Expr, (Expr, i64)) {
    use crate::basic::Pattern;
    let deps = [Pattern::Expr(t.clone())];
    let (mut indep, dep) = denom.as_coeff_mul_deps(&deps);
    let [dep] = dep.as_slice() else {
        raise(ErrorKind::ValueError, "too many values to unpack");
    };
    let mut dep = dep.clone();
    let mut n = s::one();
    if dep.is_Pow() {
        n = dep.arg(1).clone();
        dep = dep.arg(0).clone();
    }
    let a = if dep == *t {
        s::zero()
    } else if dep.is_Add() {
        let (a, tmp) = dep.as_independent(&deps, None);
        let mut b = s::one();
        if tmp != *t {
            b = tmp.as_independent(&deps, None).0;
        }
        if dep != &b * t + &a {
            raise(
                ErrorKind::NotImplementedError,
                format!("unrecognised form {dep}"),
            );
        }
        indep = indep * b.pow(&n);
        a / b
    } else {
        raise(
            ErrorKind::NotImplementedError,
            "unrecognised form of partial fraction",
        );
    };
    (indep, (a, exponent(&n)))
}

/// The second half of `try_lerchphi`: the monomials yield rational functions
/// and go into one basis element; the `terms[a]` are related by
/// differentiation.
fn lerchphi_formula(
    func: &HyperFunction,
    mut monomials: Vec<(Expr, i64)>,
    terms: Terms,
) -> Formula {
    let one = s::one();
    // deriv maps a basis element to its derivative, expressed as a
    // C(z)-linear combination of other basis elements.
    let mut deriv: PyDict<Expr, Vec<(Expr, Expr)>> = PyDict::new();
    let mut coeffs: PyDict<Expr, Vec<Expr>> = PyDict::new();
    let z = &dummy(Some("z"), &[]);
    let phi = |k: i64, a: &Expr| lerchphi(z, &Expr::integer(k), a);
    py_sort_by(&mut monomials, |a, b| a.1 < b.1);
    let mut mon = vec![&one / (&one - z)];
    if let Some((_, last)) = monomials.last() {
        for k in 0..*last as usize {
            mon.push(z * mon[k].diff(z));
        }
    }
    for (a, n) in monomials {
        coeffs
            .setdefault_with(one.clone(), Vec::new)
            .push(a * &mon[n as usize]);
    }
    for (a, mut l) in terms {
        for (c, k) in &l {
            coeffs
                .setdefault_with(phi(*k, &a), Vec::new)
                .push(c.clone());
        }
        py_sort_by(&mut l, |a, b| a.1 < b.1);
        for k in 2..=l[l.len() - 1].1 {
            deriv.insert(
                phi(k, &a),
                vec![(-&a, phi(k, &a)), (one.clone(), phi(k - 1, &a))],
            );
        }
        deriv.insert(
            phi(1, &a),
            vec![(-&a, phi(1, &a)), (&one / (&one - z), one.clone())],
        );
    }
    let mut trans: PyDict<Expr, usize> = PyDict::new();
    for (n, b) in [&one].into_iter().chain(deriv.keys()).enumerate() {
        trans.insert(b.clone(), n);
    }
    let at = |b: &Expr| {
        *trans
            .get(b)
            .unwrap_or_else(|| raise(ErrorKind::KeyError, b.to_string()))
    };
    let basis: Vec<Expr> = trans.keys().map(|b| expand_func(b, true)).collect();
    let n = basis.len();
    let mut c = Mat::row(vec![s::zero(); n]);
    for (b, terms) in coeffs {
        c.set_sum(at(&b), terms);
    }
    let mut m = Mat::zeros(n);
    for (b, l) in deriv.iter() {
        for (c, b2) in l {
            m.set(at(b), at(b2), c.clone());
        }
    }
    Formula::with_basis(func.clone(), z.clone(), Mat::column(basis), c, m)
}

/// `build_hypergeometric_formula(func)`: a formula for `func` in terms of
/// hypergeometric functions.
pub fn build_hypergeometric_formula(func: &HyperFunction) -> Formula {
    // We know that no `ap` are negative integers, otherwise "detect poly"
    // would have kicked in. However, `ap` could be empty. In this case we can
    // use a different basis.
    let z = &dummy(Some("z"), &[]);
    let (ap, bq) = (&func.ap, &func.bq);
    if ap.is_empty() {
        // Since there are no `ap`, none of the `bq` can be non-positive
        // integers.
        let mut basis = Vec::new();
        let mut shifted = bq.clone();
        for i in 0..bq.len() {
            basis.push(deps::hyper(&[], &shifted, z));
            shifted[i] = &shifted[i] + 1;
        }
        basis.push(deps::hyper(&[], &shifted, z));
        let n = basis.len();
        let mut m = Mat::zeros(n);
        m.set(0, n - 1, z / mul(bq.clone()));
        for k in 1..n {
            m.set(k, k - 1, bq[k - 1].clone());
            m.set(k, k, -&bq[k - 1]);
        }
        return Formula::with_basis(
            func.clone(),
            z.clone(),
            Mat::column(basis),
            Mat::first_unit_row(n),
            m,
        );
    }

    let x = &x();
    let afactors = product(ap, |a| x + a);
    let bfactors = product(bq, |b| x + b - 1);
    let poly = Poly::new(&(x * bfactors - z * afactors), x);
    let n = poly.degree();
    let mut basis = Vec::new();
    let mut m = Mat::zeros(n);
    for k in 0..n {
        let a = &ap[0] + k as i64;
        let mut upper = ap.clone();
        upper[0] = a.clone();
        basis.push(deps::hyper(&upper, bq, z));
        if k < n - 1 {
            m.set(k, k, -&a);
            m.set(k, k + 1, a);
        }
    }
    let c = Mat::first_unit_row(n);
    let mut derivs = vec![Mat::eye(n)];
    for k in 0..n {
        derivs.push(m.times(&derivs[k]));
    }
    let mut l = poly.all_coeffs();
    let lead = l[0].clone();
    l.reverse();
    let mut res = vec![s::zero(); n];
    for (k, coeff) in l.iter().enumerate() {
        for (r, d) in res.iter_mut().zip(&c.times(&derivs[k]).entries) {
            *r = &*r + coeff * d;
        }
    }
    let last = derivs[n - 1].at(0, n - 1).clone();
    for (k, r) in res.iter().enumerate() {
        m.set(n - 1, k, -r / &last / &lead);
    }
    Formula::with_basis(func.clone(), z.clone(), Mat::column(basis), c, m)
}

/// `hyperexpand_special(ap, bq, z)`: a closed form of `hyper(ap, bq, z)` at
/// a special value `z`, by the classical summation formulae.
pub fn hyperexpand_special(ap: &[Expr], bq: &[Expr], z: &Expr) -> Expr {
    let z_ = z;
    let z = &unpolarify(z, false);
    if is_zero(z) {
        return s::one();
    }
    if let ([a, b], [c]) = (ap, bq) {
        // 2F1
        let one = s::one();
        if *z == one {
            // Gauss
            return gamma(&(c - a - b)) * gamma(c) / gamma(&(c - a)) / gamma(&(c - b));
        }
        let minus = *z == s::negative_one();
        let (mut a, mut b) = (a, b);
        if minus && simplify(&(b - a + c)) == one {
            (b, a) = (a, b);
        }
        if minus && simplify(&(a - b + c)) == one {
            // Kummer
            let half = &(b / 2);
            if b.is_integer() == Some(true) && b.is_negative() == Some(true) {
                let top = Expr::integer(2)
                    * cos(&(s::pi() * b / 2))
                    * gamma(&-b)
                    * gamma(&(b - a + 1));
                return top / gamma(&(-b / 2)) / gamma(&(half - a + 1));
            }
            return gamma(&(half + 1)) * gamma(&(b - a + 1))
                / gamma(&(b + 1))
                / gamma(&(half - a + 1));
        }
    }
    deps::hyper(ap, bq, z_)
}

/// `S.NegativeOne**e`.
pub(super) fn sign_power(e: &Expr) -> Expr {
    ops::pow(&s::negative_one(), e)
}
