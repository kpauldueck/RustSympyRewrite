//! The calls of `sympy.concrete` into packages that are not in this crate
//! yet: polys, solvers, series, `simplify`, `hyperexpand`. Each is one
//! function with SymPy's name, so connecting the real one changes one place.
//!
//! Until then some of them answer the inputs for which SymPy's answer is
//! known without the machinery behind it (a polynomial with plain
//! coefficients, a linear equation), and raise `NotPortedYet` for the rest.
//! `oracle/gen_diff_concrete.py` holds each of those shortcuts to SymPy.

use rsympy_num::{Int, Rational};

use crate::assume::fuzzy_and;
use crate::basic::{Pattern, has_free};
use crate::error::{ErrorKind, catch_any, not_ported};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::functions::{Hints, piecewise::piecewise_fold};
use crate::generated::{ClassId as C, Tag};
use crate::numbers::{py_eq, s};
use crate::polys::poly::Poly;
use crate::py::PyDict;

/// An expression as a polynomial in one symbol.
pub(crate) enum InPoly {
    /// `Poly(e, x)` raises `PolynomialError` (and `e.as_poly(x)` is `None`).
    Error,
    /// The coefficients, constant term first, without zeros at the end.
    Coeffs(Vec<Expr>),
    /// It takes the polys to know.
    Unknown,
}

fn posint(e: &Expr) -> Option<usize> {
    e.as_int().filter(|n| n.is_positive())?.as_usize()
}

/// `Poly(e, x)`, for coefficients that are polynomials with rational
/// coefficients in symbols.
pub(crate) fn poly(e: &Expr, x: &Expr) -> InPoly {
    if !e.is_a(Tag::Expr) || !x.is_Symbol() {
        return InPoly::Unknown;
    }
    if e.is_commutative() == Some(false) {
        return InPoly::Error;
    }
    let mut out: Vec<Vec<Expr>> = Vec::new();
    let mut unknown = false;
    for term in e.expand(true, &Hints::default()).add_args() {
        let mut degree = 0;
        let mut coeff = Vec::new();
        for f in term.mul_args() {
            let (base, n) = match f.args() {
                [b, n] if f.is_Pow() => (b.clone(), posint(n)),
                _ => (f.clone(), Some(1)),
            };
            if let Some(n) = n.filter(|_| base == *x) {
                degree += n;
            } else if has_free(&f, &[Pattern::Expr(x.clone())]) {
                return InPoly::Error;
            } else {
                let plain = f.is_Rational()
                    || base.is_Symbol() && n.is_some() && base.is_commutative() == Some(true);
                unknown |= !plain;
                coeff.push(f);
            }
        }
        if degree > 10_000 {
            return InPoly::Unknown;
        }
        if out.len() <= degree {
            out.resize(degree + 1, vec![]);
        }
        out[degree].push(crate::mul::mul(coeff));
    }
    if unknown {
        return InPoly::Unknown;
    }
    let mut out: Vec<Expr> = out.into_iter().map(crate::add::add).collect();
    while out.last().is_some_and(|c| c.is_cls(C::Zero)) {
        out.pop();
    }
    InPoly::Coeffs(out)
}

/// `e.as_poly(x)`: its coefficients, or `None`.
pub(crate) fn as_poly(e: &Expr, x: &Expr) -> Option<Vec<Expr>> {
    match poly(e, x) {
        InPoly::Error => None,
        InPoly::Coeffs(c) => Some(c),
        InPoly::Unknown => {
            let errors = [ErrorKind::PolynomialError, ErrorKind::GeneratorsNeeded];
            let p = catch_any(&errors, || Poly::with_gens(e, std::slice::from_ref(x))).ok()?;
            let mut c = p.all_coeffs();
            c.reverse();
            while c.last().is_some_and(|c| c.is_cls(C::Zero)) {
                c.pop();
            }
            Some(c)
        }
    }
}

/// [`as_poly`] for rational coefficients.
pub(crate) fn as_rational_poly(e: &Expr, x: &Expr) -> Option<Vec<Rational>> {
    let c = as_poly(e, x)?;
    Some(
        c.iter()
            .map(|c| {
                c.as_rational()
                    .unwrap_or_else(|| not_ported("Poly over this domain (sympy.polys)"))
            })
            .collect(),
    )
}

/// `poly.as_expr()`.
pub(crate) fn poly_expr(coeffs: &[Expr], x: &Expr) -> Expr {
    crate::add::add(
        coeffs
            .iter()
            .enumerate()
            .rev()
            .map(|(n, c)| c * &x.powi(n as i64))
            .collect(),
    )
}

/// `apart` raised `PolynomialError`.
pub(crate) struct PolynomialError;

/// `apart(f, x)`, with the quick answers for polynomials and monomials in
/// `1/x` first.
pub(crate) fn apart(f: &Expr, x: &Expr) -> Result<Expr, PolynomialError> {
    if f.is_Atom() {
        return Ok(f.clone());
    }
    let (p, q) = f.as_numer_denom();
    let (p, q) = match (poly(&p, x), poly(&q, x)) {
        (InPoly::Error, _) | (_, InPoly::Error) => {
            if f.is_commutative() == Some(true) {
                return Err(PolynomialError);
            }
            return apart_nc(f, x);
        }
        (InPoly::Coeffs(p), InPoly::Coeffs(q)) => (p, q),
        _ => return apart_by_polys(f, x),
    };
    let rational = |c: &[Expr]| c.iter().all(Expr::is_Rational);
    let monomial = |c: &[Expr]| c.iter().filter(|c| !c.is_cls(C::Zero)).count() == 1;
    if let [q0] = q.as_slice() {
        if rational(&p) && q0.is_Rational() || q0.is_cls(C::One) && !p.iter().any(Expr::is_Add) {
            let p: Vec<Expr> = p.iter().map(|c| c / q0).collect();
            return Ok(poly_expr(&p, x));
        }
    } else if rational(&p) && p.len() == 1 && rational(&q) && monomial(&q) {
        return Ok(f.clone());
    }
    apart_by_polys(f, x)
}

fn apart_by_polys(f: &Expr, x: &Expr) -> Result<Expr, PolynomialError> {
    let apart = || crate::polys::partfrac::apart(f, x);
    crate::error::catch_kind(ErrorKind::PolynomialError, apart).ok_or(PolynomialError)
}

/// `apart`'s branch for a non-commutative `f`.
fn apart_nc(f: &Expr, x: &Expr) -> Result<Expr, PolynomialError> {
    use crate::error::{ErrorKind, catch_kind};
    if f.is_Mul() {
        let (c, nc) = f.args_cnc(false);
        let nc = crate::mul::mul(nc);
        if c.is_empty() {
            return Ok(nc);
        }
        return Ok(apart(&crate::mul::from_args(c, None), x)? * nc);
    }
    if f.is_Add() {
        let (mut c, mut nc) = (Vec::new(), Vec::new());
        for i in f.args() {
            if i.is_commutative() == Some(true) {
                c.push(i.clone());
            } else {
                match catch_kind(ErrorKind::NotImplementedError, || apart(i, x)) {
                    Some(r) => nc.push(r?),
                    None => nc.push(i.clone()),
                }
            }
        }
        return Ok(apart(&crate::add::add(c), x)? + crate::add::add(nc));
    }
    // (the args, and below those that raise NotImplementedError)
    fn walk(e: &Expr, x: &Expr, reps: &mut PyDict<Expr, Expr>) -> Result<(), PolynomialError> {
        for a in e.args() {
            match catch_kind(ErrorKind::NotImplementedError, || apart(a, x)) {
                Some(r) => {
                    reps.insert(a.clone(), r?);
                }
                None => walk(a, x, reps)?,
            }
        }
        Ok(())
    }
    let mut reps = PyDict::new();
    walk(f, x, &mut reps)?;
    Ok(f.xreplace(&reps))
}

/// `factor(e)`, which is also `e.factor()`.
pub fn factor(e: &Expr) -> Expr {
    // _symbolic_factor: hasattr(expr, '_eval_factor')
    if matches!(e.cls(), C::Sum | C::Integral) {
        return super::eval_factor(e);
    }
    if e.is_Atom() {
        return e.clone();
    }
    if e.is_commutative() == Some(false) {
        // except PolynomialError
        return crate::exprtools::factor_nc(e);
    }
    // one factor that is a generator of its own, or a product of such powers
    let gen_power = |f: &Expr| match f.args() {
        [b, n] if f.is_Pow() => b.is_Symbol() && n.is_Integer(),
        _ => f.is_Symbol() || f.is_Rational() || f.is_a(Tag::AppliedUndef),
    };
    if e.mul_args().iter().all(gen_power) {
        return e.clone();
    }
    crate::polys::polytools::factor(e)
}

/// `together(e)`.
pub(crate) fn together(e: &Expr) -> Expr {
    crate::polys::rationaltools::together(e, false, true)
}

/// `check_assumptions(e, **like.assumptions0)`.
fn check_assumptions(e: &Expr, like: &Expr) -> Option<bool> {
    let mut known = Some(true);
    let Some(like) = like.symbol_data() else {
        if matches!(like.cls(), C::Indexed | C::IndexedBase) {
            not_ported("assumptions0 of an Indexed");
        }
        // Basic.assumptions0 (of an Idx) is empty
        return known;
    };
    let wanted = &like.assumptions0;
    for (fact, v) in wanted.items(false) {
        let Some(v) = v else { continue };
        match e.is(fact) {
            None => known = None,
            Some(is) if is != v => return Some(false),
            Some(_) => {}
        }
    }
    known
}

/// A linear equation `sum(c*symbol) + constant = 0` with rational
/// coefficients: the coefficients of `symbols`, then the constant.
fn linear_row(eq: &Expr, symbols: &[Expr]) -> Option<Vec<Rational>> {
    let mut row = vec![Rational::from(0); symbols.len() + 1];
    for t in eq.expand(true, &Hints::default()).add_args() {
        let (c, rest) = t.as_coeff_Mul(false);
        let c = c.as_rational()?;
        let i = if rest.is_cls(C::One) {
            symbols.len()
        } else {
            symbols.iter().position(|v| *v == rest)?
        };
        row[i] = &row[i] + &c;
    }
    Some(row)
}

fn linear_expr(row: &[Rational], symbols: &[Expr]) -> Expr {
    crate::add::add(
        row.iter()
            .zip(symbols.iter().cloned().chain([s::one()]))
            .map(|(c, v)| Expr::from_rational(c) * v)
            .collect(),
    )
}

fn sorted_symbols(eqs: &[Expr]) -> Vec<Expr> {
    let mut symbols: Vec<Expr> = Vec::new();
    for v in eqs.iter().flat_map(Expr::free_symbols) {
        if !symbols.contains(&v) {
            symbols.push(v);
        }
    }
    crate::compare::sorted_default(&mut symbols);
    symbols
}

/// `solve(eq, x)` for one Symbol `x`: ported for linear equations with
/// rational coefficients.
pub(crate) fn solve(eq: &Expr, x: &Expr) -> Vec<Expr> {
    let symbols = sorted_symbols(std::slice::from_ref(eq));
    let i = symbols.iter().position(|v| v == x);
    let (Some(i), Some(mut row)) = (i, linear_row(eq, &symbols)) else {
        not_ported("solve (sympy.solvers)");
    };
    let lead = std::mem::replace(&mut row[i], Rational::from(0));
    if lead.is_zero() {
        not_ported("solve (sympy.solvers)");
    }
    for c in &mut row {
        *c = -&c.div(&lead).expect("nonzero");
    }
    let v = linear_expr(&row, &symbols);
    match check_assumptions(&v, x) {
        Some(false) => vec![],
        _ => vec![v],
    }
}

/// `solve(eqs, dict=True)`: ported for linear equations with rational
/// coefficients.
pub(crate) fn solve_dict(eqs: &[Expr]) -> Vec<PyDict<Expr, Expr>> {
    let symbols = sorted_symbols(eqs);
    let n = symbols.len();
    let rows: Option<Vec<_>> = eqs.iter().map(|e| linear_row(e, &symbols)).collect();
    let Some(mut m) = rows.filter(|r| {
        // each equation has a symbol
        r.iter().all(|r| r[..n].iter().any(|c| !c.is_zero()))
    }) else {
        not_ported("solve (sympy.solvers)");
    };
    // the reduced row echelon form, which is unique
    let mut pivots = Vec::new();
    for col in 0..=n {
        let top = pivots.len();
        let Some(r) = (top..m.len()).find(|&r| !m[r][col].is_zero()) else {
            continue;
        };
        if col == n {
            return vec![]; // inconsistent
        }
        m.swap(top, r);
        let lead = m[top][col].clone();
        for c in &mut m[top] {
            *c = c.div(&lead).expect("nonzero");
        }
        let pivot = m[top].clone();
        for (r, row) in m.iter_mut().enumerate() {
            if r != top && !row[col].is_zero() {
                let k = row[col].clone();
                for (c, p) in row.iter_mut().zip(&pivot) {
                    *c = &*c - &(&k * p);
                }
            }
        }
        pivots.push(col);
    }
    let sol: Vec<(Expr, Expr)> = pivots
        .iter()
        .zip(&m)
        .map(|(&col, row)| {
            let mut row: Vec<Rational> = row.iter().map(|c| -c).collect();
            row[col] = Rational::from(0);
            (symbols[col].clone(), linear_expr(&row, &symbols))
        })
        .collect();
    if fuzzy_and(sol.iter().map(|(x, v)| check_assumptions(v, x))) == Some(false) {
        return vec![];
    }
    vec![sol.into_iter().collect()]
}

/// The one integer `s` among `solve(L.subs(i, i + m) + R, m)` for which
/// `L.subs(i, i + s) + R` is zero, if there is just one. Known without
/// `solve`: that there is none, when `L(i + s) = -R(i)` cannot hold.
pub(crate) fn telescopic_shift(l: &Expr, r: &Expr, i: &Expr) -> Option<Expr> {
    let unknown = || -> ! { not_ported("telescopic: solve (sympy.solvers)") };
    if l.is_commutative() != Some(true) || r.is_commutative() != Some(true) {
        unknown();
    }
    match (poly(l, i), poly(r, i)) {
        (InPoly::Coeffs(l), InPoly::Coeffs(r)) => {
            if l.len() != r.len() {
                return None;
            }
            let (Some(a), Some(b)) = (l.last(), r.last()) else {
                unknown()
            };
            if !(a + b).expand(true, &Hints::default()).is_cls(C::Zero) {
                return None;
            }
            // L(i + s) = a*i**n + (l1 + n*a*s)*i**(n - 1) + ..., so s is
            // (-r1 - l1)/(n*a)
            let n = l.len() - 1;
            if n > 0 {
                let num = -(&l[n - 1] + &r[n - 1]);
                let den = a * n as i64;
                if let (Some(num), Some(den)) = (num.as_rational(), den.as_rational())
                    && !num.div(&den).expect("nonzero").is_integer()
                {
                    return None;
                }
            }
            unknown()
        }
        (InPoly::Coeffs(_), InPoly::Error) | (InPoly::Error, InPoly::Coeffs(_)) => None,
        _ => unknown(),
    }
}

/// `hypersimp(f, k)`: ported for terms that are not hypergeometric.
pub(crate) fn hypersimp(f: &Expr, k: &Expr) -> Option<Expr> {
    let g = hypersimp_ratio(f, k)?;
    if py_eq(&g, &s::one()) || g.is_Rational() {
        return Some(g);
    }
    Some(simplify_ratio_inf(&g))
}

/// The rational function `f(k + 1)/f(k)` that `hypersimp` simplifies;
/// `None` when it is not rational.
pub(crate) fn hypersimp_ratio(f: &Expr, k: &Expr) -> Option<Expr> {
    let mut g = f.subs(k, &(k + 1)) / f;
    g = g.rewrite("gamma");
    if g.has_cls(C::Piecewise) {
        g = piecewise_fold(&g, Some(true));
        g = g.args().last().expect("a piece").arg(0).clone();
    }
    g = crate::expand::expand_func(&g, true);
    g = crate::powsimp::powsimp_deep_exp(&g);
    (g.is_rational_function(std::slice::from_ref(k)) == Some(true)).then_some(g)
}

/// `e.is_hypergeometric(k)`.
pub(crate) fn is_hypergeometric(e: &Expr, k: &Expr) -> Option<bool> {
    if e.has_cls(C::Piecewise) {
        return None;
    }
    Some(hypersimp_ratio(e, k).is_some())
}

/// `simplify(e, ratio=S.Infinity)`.
fn simplify_ratio_inf(_e: &Expr) -> Expr {
    not_ported("simplify (sympy.simplify)")
}

/// `simplify(e)`.
pub(crate) fn simplify(e: &Expr) -> Expr {
    if e.is_Atom() {
        return e.clone();
    }
    crate::polyhooks::simplify(e)
}

/// `simplify(e) == 0`.
pub(crate) fn simplifies_to_zero(e: &Expr) -> bool {
    match e.is_zero() {
        Some(true) => true,
        Some(false) => false,
        None => simplify(e).is_cls(C::Zero),
    }
}

/// `nsimplify(e)`.
pub(crate) fn nsimplify(e: &Expr) -> Expr {
    crate::nsimplify::nsimplify(e, &crate::nsimplify::NsimplifyOptions::default())
}

/// `combsimp(e)`.
pub(crate) fn combsimp(_e: &Expr) -> Expr {
    not_ported("combsimp (sympy.simplify)")
}

/// `hyper(ap, bq, x)`, as `(hyperexpand(h), h.convergence_statement)`.
pub(crate) fn hyper_sum(_ap: &[Expr], _bq: &[Expr], _x: &Expr) -> (Expr, Expr) {
    not_ported("hyper, hyperexpand and hyper.convergence_statement")
}

/// `sum_combine(terms)`.
pub(crate) fn sum_combine(_terms: &[Expr]) -> Expr {
    not_ported("sum_combine (sympy.simplify)")
}

/// `factor_sum(e, limits=limits)`.
pub(crate) fn factor_sum(_e: &Expr, _limits: &[Expr]) -> Expr {
    not_ported("factor_sum (sympy.simplify)")
}

/// `product_simplify(e, **hints)`.
pub(crate) fn product_simplify(_e: &Expr, _hints: &Hints) -> Expr {
    not_ported("product_simplify (sympy.simplify)")
}

/// `limit_seq(e, n)`.
pub(crate) fn limit_seq(_e: &Expr, _n: &Expr) -> Option<Expr> {
    not_ported("limit_seq (sympy.series)")
}

/// `is_decreasing(e, interval)`.
pub(crate) fn is_decreasing(_e: &Expr, _interval: &Expr) -> Option<bool> {
    not_ported("is_decreasing (sympy.calculus)")
}

/// `solveset(e, x, domain)`.
pub(crate) fn solveset(e: &Expr, x: &Expr, domain: &Expr) -> Expr {
    crate::polyhooks::solveset(e, Some(x), domain)
}

/// `residue(e, x, x0)`.
pub(crate) fn residue(_e: &Expr, _x: &Expr, _x0: &Expr) -> Expr {
    not_ported("residue (sympy.series)")
}

/// `poly.sqf_part().all_roots()`.
pub(crate) fn all_roots_of_sqf_part(_p: &[Rational]) -> Vec<Expr> {
    not_ported("Poly.all_roots (sympy.polys)")
}

/// `roots(poly)`: ported for rational coefficients when every root is
/// rational. (The order is not SymPy's.)
pub(crate) fn roots(p: &[Expr]) -> Vec<(Expr, u64)> {
    let unknown = || -> ! { not_ported("roots (sympy.polys)") };
    if let [b, a] = p
        && a.is_Rational()
        && !b.is_Add()
    {
        return vec![(-b / a, 1)];
    }
    let c: Option<Vec<Rational>> = p.iter().map(Expr::as_rational).collect();
    let Some(mut c) = c else { unknown() };
    let mut out: Vec<(Expr, u64)> = Vec::new();
    let zeros = c.iter().take_while(|v| v.is_zero()).count();
    if zeros > 0 {
        out.push((s::zero(), zeros as u64));
        c.drain(..zeros);
    }
    while c.len() > 1 {
        // over the integers: q divides the leading coefficient, p the last
        let den = c.iter().fold(Int::ONE, |d, v| Int::lcm(&d, v.denom()));
        let ints: Vec<Int> = c
            .iter()
            .map(|v| (&Rational::from_int(den.clone()) * v).numer().clone())
            .collect();
        let bound = |v: &Int| v.abs().as_i64().filter(|v| *v <= 10_000);
        let (Some(last), Some(lead)) = (bound(&ints[0]), bound(ints.last().expect("nonempty")))
        else {
            unknown()
        };
        let divisors = |n: i64| (1..=n).filter(move |d| n % d == 0);
        let value = |x: &Rational| {
            c.iter()
                .rev()
                .fold(Rational::from(0), |acc, v| &(&acc * x) + v)
        };
        let found = divisors(lead)
            .flat_map(|q| divisors(last).flat_map(move |p| [(p, q), (-p, q)]))
            .map(|(p, q)| Rational::new(Int::from(p), Int::from(q)).expect("nonzero"))
            .find(|x| value(x).is_zero());
        let Some(root) = found else { unknown() };
        // divide by x - root
        let mut quotient = vec![Rational::from(0); c.len() - 1];
        let mut carry = Rational::from(0);
        for n in (0..quotient.len()).rev() {
            carry = &(&carry * &root) + &c[n + 1];
            quotient[n] = carry.clone();
        }
        c = quotient;
        let root = Expr::from_rational(&root);
        match out.iter_mut().find(|(r, _)| *r == root) {
            Some((_, m)) => *m += 1,
            None => out.push((root, 1)),
        }
    }
    out
}

/// `e.limit(x, x0)`.
pub(crate) fn limit(e: &Expr, x: &Expr, x0: &Expr) -> Expr {
    crate::limit::limit(e, x, x0, "+").doit(&Hints::flags(&[("deep", false)]))
}

/// The assumptions `integer=True, positive=True`.
pub(crate) const POSITIVE_INTEGER: [(Fact, bool); 2] =
    [(Fact::Integer, true), (Fact::Positive, true)];
