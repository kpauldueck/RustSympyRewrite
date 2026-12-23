//! The calls of `sympy.concrete` into polys, and those into packages that
//! are not in this crate yet: solvers, series, `simplify`. Each is one
//! function with SymPy's name, so connecting the real one changes one place.
//!
//! Until then `solve` and `telescopic_shift` answer the inputs for which
//! SymPy's answer is known without the machinery behind it, and raise
//! `NotPortedYet` for the rest. `oracle/gen_diff_concrete.py` holds each of
//! those shortcuts to SymPy.

use rsympy_num::Rational;

use crate::assume::fuzzy_and;
use crate::error::{ErrorKind, catch_any, not_ported};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::functions::{Hints, piecewise::piecewise_fold};
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::parsing::Obj;
use crate::polys::partfrac::Apart;
use crate::polys::poly::Poly;
use crate::polys::polyroots::RootsOptions;
use crate::py::PyDict;

/// `e.as_poly(x)`.
pub(crate) fn as_poly(e: &Expr, x: &Expr) -> Option<Poly> {
    if !e.is_a(Tag::Expr) {
        not_ported(format!("{}.as_poly", e.class_name()));
    }
    let kinds = [ErrorKind::PolynomialError, ErrorKind::GeneratorsNeeded];
    catch_any(&kinds, || Poly::with_gens(e, std::slice::from_ref(x))).ok()
}

/// The coefficients of `p`, constant term first.
pub(crate) fn ascending(p: &Poly) -> Vec<Expr> {
    let mut c = p.all_coeffs();
    c.reverse();
    c
}

/// The coefficients of `e.as_poly(x)`, constant term first, if they are
/// rational.
pub(crate) fn as_rational_poly(e: &Expr, x: &Expr) -> Option<Vec<Rational>> {
    ascending(&as_poly(e, x)?)
        .iter()
        .map(Expr::as_rational)
        .collect()
}

/// `apart` raised `PolynomialError`.
pub(crate) struct PolynomialError;

/// `apart(f, x)`.
pub(crate) fn apart(f: &Expr, x: &Expr) -> Result<Expr, PolynomialError> {
    let apart = Apart {
        x: Some(Obj::Expr(x.clone())),
        full: false,
        options: vec![],
    };
    // @xthreaded
    catch_any(&[ErrorKind::PolynomialError], || match f.as_mat() {
        Some(m) => m.applyfunc(&mut |e| apart.apart(e)).to_expr(),
        None => apart.apart(f),
    })
    .map_err(|_| PolynomialError)
}

pub use crate::polys::polytools::factor;

/// `together(e)`.
pub(crate) fn together(e: &Expr) -> Expr {
    crate::polys::rationaltools::together(e, false, true)
}

/// `check_assumptions(e, **like.assumptions0)`.
fn check_assumptions(e: &Expr, like: &Expr) -> Option<bool> {
    let mut known = Some(true);
    // (an Idx has the assumptions0 of Basic, which are empty)
    let Some(data) = like.symbol_data() else {
        return known;
    };
    let wanted = &data.assumptions0;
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
/// `solve` for rational functions, whose integer solutions are roots of
/// linear factors, and where `L(i + s) = -R(i)` cannot hold.
pub(crate) fn telescopic_shift(l: &Expr, r: &Expr, i: &Expr) -> Option<Expr> {
    let unknown = || -> ! { not_ported("telescopic: solve (sympy.solvers)") };
    if l.is_commutative() != Some(true) || r.is_commutative() != Some(true) {
        unknown();
    }
    let symbols: Vec<Expr> = (l + r).free_symbols();
    let rational = |e: &Expr| {
        e.is_rational_function(&symbols) == Some(true)
            && e.preorder()
                .iter()
                .all(|a| !a.is_Atom() || a.is_Symbol() || a.is_Rational())
    };
    if !rational(l) || !rational(r) {
        if as_poly(l, i).is_some() != as_poly(r, i).is_some() {
            return None;
        }
        unknown();
    }
    let m = crate::symbol::dummy(Some("m"), &[]);
    let (n, _) = together(&(l.subs(i, &(i + &m)) + r)).as_numer_denom();
    let n = as_poly(&n, &m)?;
    if n.rep.is_zero() {
        unknown();
    }
    let factors = n.factor_list().1;
    let degree = |p: &Poly| p.degree(0).unwrap_or(0);
    let found: Vec<Expr> = factors
        .iter()
        .filter(|(p, _)| degree(p) == 1)
        .map(|(p, _)| crate::polys::polytools::cancel(&(-p.nth(&[0]) / p.nth(&[1]))))
        .filter(|s_| {
            s_.is_Integer()
                && (l.subs(i, &(i + s_)) + r)
                    .expand(true, &Hints::default())
                    .is_zero()
                    == Some(true)
        })
        .collect();
    let [s_] = &found[..] else {
        return None;
    };
    // (with a factor that has no roots in radicals solve gives up)
    if factors.iter().any(|(p, _)| degree(p) > 4) {
        unknown();
    }
    Some(s_.clone())
}

/// `factor(hypersimp(f, k))`. `simplify` leaves a quotient of polynomials
/// with the same irreducible factors, and those are what `factor` gives.
pub(crate) fn factored_hypersimp(f: &Expr, k: &Expr) -> Option<Expr> {
    let g = hypersimp_ratio(f, k)?;
    if g.is_Rational() || (&g / s::imaginary_unit()).is_Rational() {
        return Some(g);
    }
    let g = crate::polys::polytools::cancel(&g);
    let plain = |a: &Expr| !a.is_Atom() || a.is_Symbol() || a.is_Rational();
    if g.preorder().iter().all(plain) && g.is_rational_function(&g.free_symbols()) == Some(true) {
        return Some(factor(&g));
    }
    let mut hs = simplify_ratio_inf(&g);
    if hs.is_Float() {
        hs = nsimplify(&hs);
    }
    Some(factor(&hs))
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
pub(crate) fn simplify_ratio_inf(_e: &Expr) -> Expr {
    not_ported("simplify (sympy.simplify)")
}

/// `simplify(e)`.
pub(crate) fn simplify(e: &Expr) -> Expr {
    if e.is_Atom() {
        return e.clone();
    }
    not_ported("simplify (sympy.simplify)")
}

/// `e.simplify(**hints)`.
pub(crate) fn simplify_with(e: &Expr, _hints: &Hints) -> Expr {
    simplify(e)
}

/// `simplify(e) == 0`.
pub(crate) fn simplifies_to_zero(e: &Expr) -> bool {
    match e.is_zero() {
        Some(true) => true,
        Some(false) => false,
        None if is_somewhere_nonzero(e) => false,
        None => simplify(e).is_cls(C::Zero),
    }
}

/// Whether `e` has a value that is not zero where its symbols are small
/// numbers.
fn is_somewhere_nonzero(e: &Expr) -> bool {
    let mut values = PyDict::new();
    for (i, v) in e.free_symbols().iter().enumerate() {
        let n = Expr::integer(i as i64 + 2);
        let q = Expr::rational(2 * i as i64 + 3, 7);
        let positive = if v.is_integer() == Some(true) { n } else { q };
        let value = if v.is_extended_positive() == Some(false) {
            -positive
        } else {
            positive
        };
        if check_assumptions(&value, v) != Some(true) {
            return false;
        }
        values.insert(v.clone(), value);
    }
    let value = crate::evalf::evalf(&e.xreplace(&values), 15);
    value.is_Float()
        && crate::ops::gt(&crate::ops::abs(&value), &Expr::rational(1, 1_000_000)) == s::true_()
}

/// `nsimplify(e)`.
pub(crate) fn nsimplify(_e: &Expr) -> Expr {
    not_ported("nsimplify (sympy.simplify)")
}

pub(crate) use crate::simplify::combsimp::combsimp;

/// `hyper(ap, bq, x)`, as `(hyperexpand(h), h.convergence_statement)`.
pub(crate) fn hyper_sum(ap: &[Expr], bq: &[Expr], x: &Expr) -> (Expr, Expr) {
    let h = crate::functions::special::hyper::hyper(ap, bq, x);
    let value = crate::simplify::hyperexpand::hyperexpand(&h, false, Some("default"), None);
    (
        value,
        crate::functions::special::hyper::convergence_statement(&h),
    )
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
pub(crate) fn solveset(_e: &Expr, _x: &Expr, _domain: &Expr) -> Expr {
    not_ported("solveset (sympy.solvers)")
}

/// `residue(e, x, x0)`.
pub(crate) fn residue(_e: &Expr, _x: &Expr, _x0: &Expr) -> Expr {
    not_ported("residue (sympy.series)")
}

/// `poly.sqf_part().all_roots()`.
pub(crate) fn all_roots_of_sqf_part(_p: &Poly) -> Vec<Expr> {
    not_ported("Poly.all_roots (sympy.polys)")
}

/// `roots(poly)`.
pub(crate) fn roots(p: &Poly) -> PyDict<Expr, i64> {
    crate::polys::polyroots::roots(&p.expr(), &[], &RootsOptions::default())
}

/// `e.limit(x, x0)`.
pub(crate) fn limit(e: &Expr, x: &Expr, x0: &Expr) -> Expr {
    crate::limit::limit(e, x, x0, "+").doit(&Hints::flags(&[("deep", false)]))
}

/// The assumptions `integer=True, positive=True`.
pub(crate) const POSITIVE_INTEGER: [(Fact, bool); 2] =
    [(Fact::Integer, true), (Fact::Positive, true)];
