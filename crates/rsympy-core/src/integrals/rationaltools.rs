//! `sympy.integrals.rationaltools`: the integrals of rational functions.
//!
//! A `RootSum` over a factor of degree 3 or more raises `NotPortedYet`. The number of
//! real roots that `_get_real_roots` compares with is counted for rational
//! coefficients ([`crate::univariate`]); for the domains where
//! `Poly.count_roots` raises `DomainError` that error is taken as read.

use rsympy_poly::{Dom, El};

use crate::add::add;
use crate::basic::{Pattern, SubsArgs, atoms, has_free, has_xfree, subs};
use crate::compare::ordered;
use crate::error::{ErrorKind, catch_any, not_ported, raise};
use crate::evalf::{Chop, EvalfOptions, evalf_with};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::functions::{Hints, call, log};
use crate::generated::ClassId as C;
use crate::numbers::{py_eq, s};
use crate::ops;
use crate::polys::domains::{self, from_sympy, poly_as_expr, poly_ring, to_sympy, unwrap};
use crate::polys::options::{Extension, Options};
use crate::polys::polyroots::{RootsOptions, roots};
use crate::polys::polytools::{cancel_with, pair_from_expr, sring};
use crate::polys::solvers::{Value, solve_lin_sys};
use crate::polys::{Poly, PolyOr};
use crate::py::PyDict;
use crate::simptools::collect_dict;
use crate::symbol::dummy;
use crate::univariate;

/// The integrand of `ratint`: an expression, or the tuple `(p, q)`.
pub enum Quotient {
    Expr(Expr),
    Pair(Expr, Expr),
}

fn poly_in(e: &Expr, x: &Expr) -> Poly {
    Poly::with_gens(e, std::slice::from_ref(x))
}

/// `Poly(e, x, composite=False, field=field)`.
fn poly_simple(e: &Expr, x: &Expr, field: bool) -> Poly {
    let opt = Options {
        composite: Some(false),
        field: field.then_some(true),
        ..Options::with_gens(std::slice::from_ref(x))
    };
    Poly::from_basic(e, &opt.done())
}

/// `ratint(f, x, **flags)`; `real` is the flag of that name.
pub fn ratint(f: &Expr, x: &Expr, real: Option<bool>) -> Expr {
    ratint_with(&Quotient::Expr(f.clone()), x, real)
}

/// `ratint(f, x, **flags)`. (The flag `symbol` names the variable of a
/// `RootSum` and changes nothing else.)
pub fn ratint_with(f: &Quotient, x: &Expr, real: Option<bool>) -> Expr {
    let (p, q) = match f {
        Quotient::Expr(f) => f.as_numer_denom(),
        Quotient::Pair(p, q) => (p.clone(), q.clone()),
    };
    let p = poly_simple(&p, x, true);
    let q = poly_simple(&q, x, true);
    let (coeff, p, q) = p.cancel(&q);
    let (poly, p) = p.div(&q, true);
    let mut result = poly.integrate(&[], true).as_expr();
    if p.rep.is_zero() {
        return ops::mul(&coeff, &result);
    }

    let (g, h) = ratint_ratpart(&p.expr(), &q.expr(), x);
    let (p, q) = h.as_numer_denom();
    let p = poly_in(&p, x);
    let big_q = poly_in(&q, x);
    let (q, r) = p.div(&big_q, true);
    result = ops::add(&result, &ops::add(&g, &q.integrate(&[], true).as_expr()));

    if !r.rep.is_zero() {
        let t = dummy(Some("t"), &[]);
        let parts = ratint_logpart(&r.expr(), &big_q.expr(), x, Some(&t));
        let real = real.unwrap_or_else(|| {
            let mut leaves = match f {
                Quotient::Expr(f) => atoms(f, &[]),
                Quotient::Pair(p, q) => {
                    let mut a = atoms(p, &[]);
                    a.extend(atoms(q, &[]));
                    a
                }
            };
            leaves.retain(|e| e != x);
            leaves.iter().all(|e| e.is_extended_real() == Some(true))
        });
        let mut eps = s::zero();
        for (h, q) in &parts {
            let (_, h) = h.primitive();
            let known = if real {
                log_to_real(&h, q, x, &t)
            } else {
                None
            };
            let term = known.unwrap_or_else(|| {
                let func = ops::mul(&t, &log(&h.as_expr()));
                super::risch::rootsum::root_sum_with(q, &t, &func, true)
            });
            eps = ops::add(&eps, &term);
        }
        result = ops::add(&result, &eps);
    }
    ops::mul(&coeff, &result)
}

/// `ratint_ratpart(f, g, x)`: the Horowitz-Ostrogradsky algorithm.
pub fn ratint_ratpart(f: &Expr, g: &Expr, x: &Expr) -> (Expr, Expr) {
    let f = poly_in(f, x);
    let g = poly_in(g, x);
    let (u, v, _) = g.cofactors(&g.diff(&[]));
    let n = u.degree(0).unwrap_or(0);
    let m = v.degree(0).unwrap_or(0);
    let names = |c: char, n: i64| -> Vec<Expr> {
        (0..n)
            .map(|i| dummy(Some(&format!("{c}{}", n - i)), &[]))
            .collect()
    };
    let a_coeffs = names('a', n);
    let b_coeffs = names('b', m);
    let c_coeffs = [a_coeffs.clone(), b_coeffs.clone()].concat();
    if c_coeffs.is_empty() {
        not_ported("ratint_ratpart with a constant denominator");
    }

    let ring = poly_ring(&rsympy_poly::Dom::ZZ, &c_coeffs);
    let of = |v: &[Expr]| -> Poly {
        let v: Vec<El> = v.iter().map(|c| from_sympy(&ring, c)).collect();
        let opt = Options {
            domain: Some(ring.clone()),
            ..Options::with_gens(std::slice::from_ref(x))
        };
        Poly::from_list(v, &ring, &opt.done())
    };
    let a = of(&a_coeffs);
    let b = of(&b_coeffs);
    let h = f
        .sub(&a.diff(&[]).mul(&v))
        .add(&a.mul(&u.diff(&[]).mul(&v).quo(&u, true)))
        .sub(&b.mul(&u));

    let eqs = h.coeffs(None);
    let result = is_simple(&eqs, &c_coeffs)
        .then(|| solve_linear_system(&eqs, &c_coeffs))
        .flatten()
        .filter(|r| r.len() == c_coeffs.len());
    let pairs: Vec<(Expr, Expr)> = match result {
        Some(r) => r.into_iter().collect(),
        None => crate::solver_calls::solve_pairs(&eqs, &c_coeffs),
    };
    let known = |p: &Poly| subs(&p.as_expr(), SubsArgs::Unordered(pairs.clone()), false);
    let opt = Options::with_gens(std::slice::from_ref(x));
    let over = |a: Expr, u: &Poly| cancel_with(&ops::div(&a, &u.as_expr()), &opt, true);
    (over(known(&a), &u), over(known(&b), &v))
}

/// The coefficient's part of `_invert(eq, *symbols)` for an equation that is
/// linear in `symbols`: `d - i`.
fn inverted(eq: &Expr, symbols: &[Expr]) -> Expr {
    let deps: Vec<Pattern> = symbols.iter().cloned().map(Pattern::Expr).collect();
    let eq = if eq.args().is_empty() {
        eq.clone()
    } else {
        eq.func(eq.args().to_vec())
    };
    let (mut lhs, mut rhs) = (eq, s::zero());
    loop {
        let was = lhs.clone();
        loop {
            let (indep, dep) = lhs.as_independent(&deps, None);
            if lhs.is_Add() {
                if indep.is_zero() == Some(true) {
                    break;
                }
                lhs = dep;
                rhs = ops::sub(&rhs, &indep);
            } else {
                if indep.is_cls(C::One) {
                    break;
                }
                lhs = dep;
                rhs = ops::div(&rhs, &indep);
            }
        }
        // collect like-terms in symbols
        if lhs.is_Add() {
            let mut terms: PyDict<Expr, Vec<Expr>> = PyDict::new();
            for a in lhs.args() {
                let (i, d) = a.as_independent(&deps, None);
                terms.setdefault_with(d, Vec::new).push(i);
            }
            if terms.iter().any(|(_, v)| v.len() > 1) {
                lhs = add(terms
                    .into_iter()
                    .map(|(d, i)| ops::mul(&add(i), &d))
                    .collect());
            }
        }
        if lhs == was {
            return ops::sub(&lhs, &rhs);
        }
    }
}

/// Whether [`solve_linear_system`] is what `solve(eqs, symbols)` comes to.
fn is_simple(eqs: &[Expr], symbols: &[Expr]) -> bool {
    eqs.iter().all(|eq| {
        ![C::Float, C::Arg, C::Piecewise]
            .iter()
            .any(|c| eq.has_cls(*c))
            && has_xfree(eq, symbols)
    })
}

/// `solve(eqs, symbols)` for equations that are linear in the Symbols
/// `symbols`, as `_solve_system` and `solve_linear_system` do it: `None` if
/// there is no solution. With Floats, which `solve` makes rational before
/// and Floats after, it is `solve` itself. Raises `NotPortedYet` where
/// `solve` would do more than that.
pub(super) fn solve_linear_system(eqs: &[Expr], symbols: &[Expr]) -> Option<PyDict<Expr, Expr>> {
    let refuse = |what: &str| -> ! { not_ported(format!("solve: {what}")) };
    if eqs.iter().any(|eq| eq.has_cls(C::Float)) {
        let found = crate::solver_calls::solve_dicts(eqs, symbols);
        return found.into_iter().next().map(|d| d.into_iter().collect());
    }
    let mut parts: Vec<(Vec<Expr>, Vec<Expr>)> = Vec::new();
    for eq in eqs {
        for c in [C::Arg, C::Piecewise] {
            if eq.has_cls(c) {
                refuse("coefficients with arg or Piecewise");
            }
        }
        let mut syms: Vec<Expr> = symbols
            .iter()
            .filter(|v| has_xfree(eq, std::slice::from_ref(v)))
            .cloned()
            .collect();
        if syms.is_empty() {
            refuse("an equation without unknowns");
        }
        // the connected components
        let mut of = vec![eq.clone()];
        let (mut joined, rest): (Vec<_>, Vec<_>) = parts
            .into_iter()
            .partition(|(_, v)| v.iter().any(|x| syms.contains(x)));
        parts = rest;
        if !joined.is_empty() {
            let mut first = joined.remove(0);
            for (e, v) in joined {
                first.0.extend(e);
                first.1.extend(v);
            }
            first.0.append(&mut of);
            first.1.append(&mut syms);
            (of, syms) = first;
        }
        parts.push((of, syms));
    }
    let mut found: PyDict<Expr, Expr> = PyDict::new();
    for (eqs, used) in parts {
        let syms: Vec<Expr> = symbols
            .iter()
            .filter(|v| used.contains(v))
            .cloned()
            .collect();
        for (k, v) in solve_component(&eqs, &syms)? {
            if k != v {
                found.insert(k, v);
            }
        }
    }
    let mut out = PyDict::new();
    for k in ordered(found.keys().cloned().collect()) {
        let v = found.get(&k).expect("a key").clone();
        // check_assumptions(v, **k.assumptions0)
        let wanted = k.symbol_data().expect("a Symbol").assumptions0();
        let conflict = wanted
            .items(false)
            .into_iter()
            .any(|(fact, w)| w.is_some() && v.is(fact).is_some() && v.is(fact) != w);
        if conflict {
            return None;
        }
        out.insert(k, v);
    }
    Some(out)
}

/// `_solve_system(exprs, symbols)` for one component of linear equations.
fn solve_component(eqs: &[Expr], symbols: &[Expr]) -> Option<Vec<(Expr, Expr)>> {
    let extended = Options {
        extension: Some(Extension::True),
        ..Options::with_gens(symbols)
    }
    .done();
    let mut system = Vec::new();
    for g in eqs {
        let g = inverted(g, symbols).as_numer_denom().0;
        // g.as_poly(*symbols, extension=True)
        let poly = catch_any(&[ErrorKind::PolynomialError], || {
            Poly::from_basic(&g, &extended)
        })
        .unwrap_or_else(|_| not_ported("solve: an equation that is no polynomial"));
        let mut row = Vec::new();
        for (m, c) in poly.terms(None) {
            match (m.iter().sum::<i64>(), m.iter().position(|e| *e == 1)) {
                (0, _) => row.push(c),
                (1, Some(j)) => row.push(ops::mul(&c, &symbols[j])),
                _ => not_ported("solve: a system that is not linear"),
            }
        }
        system.push(add(row));
    }
    // sympy_eqs_to_ring(eqs, symbols)
    let ring_opt = Options {
        field: Some(true),
        ..extended
    };
    let (ring, eqs, _) = catch_any(&[ErrorKind::NotInvertible], || sring(&system, &ring_opt))
        .unwrap_or_else(|_| {
            let opt = Options {
                domain: Some(domains::ex_domain()),
                ..Options::with_gens(symbols)
            };
            sring(&system, &opt.done())
        });
    let found = solve_lin_sys(&eqs, &ring)?;
    Some(
        found
            .into_iter()
            .map(|(i, v)| {
                let v = match v {
                    Value::Ground(c) => to_sympy(&ring.domain, &c),
                    Value::Poly(p) => poly_as_expr(&p, None),
                };
                (unwrap(&ring.symbols[i]), v)
            })
            .collect(),
    )
}

/// `_include_sign(c, sqf)`.
fn include_sign(c: &Expr, sqf: &mut [(Poly, i64)]) {
    let negative = c.is_extended_real() == Some(true)
        && crate::relational::lt(c, &s::zero()).is_cls(C::BooleanTrue);
    if negative {
        let Some((h, _)) = sqf.first_mut() else {
            raise(ErrorKind::IndexError, "list index out of range")
        };
        *h = h.mul(&Poly::with_gens(c, &h.gens));
    }
}

/// `ratint_logpart(f, g, x, t)`: the Lazard-Rioboo-Trager algorithm.
pub fn ratint_logpart(f: &Expr, g: &Expr, x: &Expr, t: Option<&Expr>) -> Vec<(Poly, Poly)> {
    let f = poly_in(f, x);
    let g = poly_in(g, x);
    let made;
    let t = match t {
        Some(t) => t,
        None => {
            made = dummy(Some("t"), &[]);
            &made
        }
    };
    let a = &g;
    let b = f.sub(&g.diff(&[]).mul(&poly_in(t, x)));
    let (res, prs) = a.resultant_prs(&b);
    let res = poly_simple(&res.node(), t, false);
    if res.rep.is_zero() {
        raise(
            ErrorKind::AssertionError,
            "BUG: resultant(a, b) cannot be zero",
        );
    }

    let mut r_map: PyDict<i64, Poly> = PyDict::new();
    for r in prs {
        r_map.insert(r.degree(0).unwrap_or(i64::MIN), r);
    }
    let (c, mut res_sqf) = res.sqf_list(false);
    include_sign(&c, &mut res_sqf);

    let mut out = Vec::new();
    for (q, i) in res_sqf {
        let (_, q) = q.primitive();
        if g.degree(0) == Some(i) {
            out.push((g.clone(), q));
            continue;
        }
        let Some(h) = r_map.get(&i) else {
            raise(ErrorKind::KeyError, i.to_string())
        };
        let mut h = h.clone();
        let lc_opt = Options {
            field: Some(true),
            ..Options::with_gens(std::slice::from_ref(t))
        };
        let h_lc = Poly::from_basic(&h.lc(), &lc_opt.done());
        let (c, mut h_lc_sqf) = h_lc.sqf_list(true);
        include_sign(&c, &mut h_lc_sqf);
        for (a, j) in &h_lc_sqf {
            h = h.quo(&poly_in(&a.gcd(&q).pow(*j).expr(), x), true);
        }
        let inv = h_lc.invert(&q, true);
        let mut coeffs = vec![s::one()];
        for coeff in &h.coeffs(None)[1..] {
            let coeff = catch_any(&[ErrorKind::PolynomialError], || {
                Poly::with_gens(coeff, &inv.gens)
            })
            .unwrap_or_else(|_| {
                raise(
                    ErrorKind::TypeError,
                    "unsupported operand type(s) for *: 'Poly' and 'NoneType'",
                )
            });
            coeffs.push(inv.mul(&coeff).rem(&q, true).as_expr());
        }
        let rep = h.monoms(None).into_iter().zip(coeffs).collect();
        let h = Poly::from_rep(&rep, &Options::with_gens(std::slice::from_ref(x)));
        out.push((h, q));
    }
    out
}

fn atan(e: &Expr) -> Expr {
    call(C::Atan, vec![e.clone()])
}

fn two() -> Expr {
    Expr::integer(2)
}

/// `log_to_atan(f, g)`: complex logarithms as real arctangents.
pub fn log_to_atan(f: &Poly, g: &Poly) -> Expr {
    let (f, g) = if f.degree(0) < g.degree(0) {
        (g.neg(), f.clone())
    } else {
        (f.clone(), g.clone())
    };
    let f = f.to_field();
    let g = g.to_field();
    let (p, q) = f.div(&g, true);
    if q.rep.is_zero() {
        return ops::mul(&two(), &atan(&p.as_expr()));
    }
    let (s, t, h) = g.gcdex(&f.neg(), true);
    let u = f.mul(&s).add(&g.mul(&t)).quo(&h, true);
    let a = ops::mul(&two(), &atan(&u.as_expr()));
    ops::add(&a, &log_to_atan(&s, &t))
}

/// `f.count_roots()`; `None` for a `DomainError`.
fn count_roots(f: &Poly) -> Option<usize> {
    if f.degree(0).unwrap_or(-1) <= 0 {
        return Some(0);
    }
    let dom = f.dom();
    if dom.is_zz() || dom.is_qq() {
        let mut coeffs: univariate::Coeffs = f
            .all_coeffs()
            .iter()
            .map(|c| c.as_rational().expect("a rational coefficient").clone())
            .collect();
        coeffs.reverse();
        return Some(univariate::count_real_roots(&coeffs));
    }
    // dup_sign_variations knows the signs in these
    let known = match dom {
        Dom::RR(_) => true,
        Dom::Alg(_) => domains::symbols(dom)[0].is_comparable(),
        Dom::Poly(r) | Dom::Frac(r) => match domains::symbols(dom).as_slice() {
            [g] => {
                (r.domain.is_zz() || r.domain.is_qq())
                    && g.is_transcendental() == Some(true)
                    && g.is_comparable()
            }
            _ => false,
        },
        _ => false,
    };
    if !known {
        return None;
    }
    // dup_sturm
    let f = f.to_field().sqf_part();
    let mut chain = vec![f.clone(), f.diff(&[])];
    while let [.., a, b] = &chain[..]
        && !b.rep.is_zero()
    {
        let r = a.rem(b, true).neg();
        chain.push(r);
    }
    chain.pop();
    let variations = |minus: bool| {
        let negative = |p: &Poly| {
            let odd = minus && p.degree(0).is_some_and(|d| d % 2 != 0);
            let c = ops::lt(&p.lc(), &s::zero());
            match c.cls() {
                C::BooleanTrue => !odd,
                C::BooleanFalse => odd,
                _ => not_ported("Poly.count_roots: the sign of a coefficient"),
            }
        };
        let signs: Vec<bool> = chain.iter().map(negative).collect();
        signs.windows(2).filter(|w| w[0] != w[1]).count()
    };
    Some(variations(true).abs_diff(variations(false)))
}

/// `_get_real_roots(f, x)`: the real roots of f, if `roots` finds all.
pub fn get_real_roots(f: &Poly) -> Option<PyDict<Expr, i64>> {
    let o = RootsOptions {
        filter: Some("R".to_string()),
        ..RootsOptions::default()
    };
    let rs = roots(&f.expr(), &[], &o);
    match count_roots(f) {
        Some(n) if n != rs.len() => None,
        _ => Some(rs),
    }
}

/// `collect(e, I, evaluate=False)`.
pub(super) fn collect_i(e: &Expr) -> PyDict<Expr, Expr> {
    let i = s::imaginary_unit();
    // Dummy(**assumptions(I))
    let d = dummy(None, &[(Fact::Imaginary, true), (Fact::Algebraic, true)]);
    let e = e.subs(&i, &d);
    let deps = [Pattern::Expr(d.clone())];
    for term in e.add_args() {
        if term == d || !has_free(&term, &deps) {
            continue;
        }
        let (_, g) = term.as_coeff_mul_deps(&deps);
        if g != [d.clone()] {
            not_ported("collect(e, I) with other generators than I");
        }
    }
    let mut back = PyDict::new();
    back.insert(d.clone(), i);
    collect_dict(&e, &[d], true)
        .into_iter()
        .map(|(k, v)| (k.xreplace(&back), v.xreplace(&back)))
        .collect()
}

/// `resultant(f, g, v)`.
fn resultant(f: &Expr, g: &Expr, v: &Expr) -> Expr {
    let opt = Options::with_gens(std::slice::from_ref(v));
    match pair_from_expr(f, g, &opt) {
        Ok((f, g, _)) => match f.resultant(&g) {
            PolyOr::Poly(p) => p.as_expr(),
            PolyOr::Expr(e) => e,
        },
        Err(e) => e.computation_failed("resultant"),
    }
}

fn rule(pairs: &[(&Expr, &Expr)]) -> PyDict<Expr, Expr> {
    pairs
        .iter()
        .map(|(k, v)| ((*k).clone(), (*v).clone()))
        .collect()
}

/// `log_to_real(h, q, x, t)`: complex logarithms as real functions, `None`
/// where the roots are not known.
pub fn log_to_real(h: &Poly, q: &Poly, x: &Expr, t: &Expr) -> Option<Expr> {
    let u = dummy(Some("u"), &[]);
    let v = dummy(Some("v"), &[]);
    let i = s::imaginary_unit();
    let split = rule(&[(t, &ops::add(&u, &ops::mul(&i, &v)))]);
    let parts = |p: &Poly| {
        let e = p.as_expr().xreplace(&split).expand(true, &Hints::default());
        let map = collect_i(&e);
        let get = |k: &Expr| map.get(k).cloned().unwrap_or_else(s::zero);
        (get(&s::one()), get(&i))
    };
    let (a, b) = parts(h);
    let (c, mut d) = parts(q);

    let r = poly_in(&resultant(&c, &d, &v), &u);
    let r_u = get_real_roots(&r)?;
    let mut result = s::zero();

    for r_u in r_u.keys() {
        let at = rule(&[(&u, r_u)]);
        let mut big_c = poly_in(&c.xreplace(&at), &v);
        if big_c.rep.is_zero() {
            // t was split into real and imaginary parts and denom Q(u, v) =
            // c + I*d. We just found that c(r_u) is 0 so the roots are in d
            big_c = poly_in(&d.xreplace(&at), &v);
            // we were going to reject roots from C that did not set d to
            // zero, but since we are now using C = d and c is already 0,
            // there is nothing to check
            d = s::zero();
        }
        let r_v = get_real_roots(&big_c)?;
        let mut paired: Vec<Expr> = Vec::new(); // one of each conjugate pair
        for r_v in r_v.keys() {
            let minus = ops::neg(r_v);
            if !paired.contains(r_v) && !paired.contains(&minus) {
                if r_v.is_negative() == Some(true) || r_v.could_extract_minus_sign() {
                    paired.push(minus);
                } else if r_v.is_zero() != Some(true) {
                    paired.push(r_v.clone());
                }
            }
        }
        for r_v in &paired {
            let at = rule(&[(&u, r_u), (&v, r_v)]);
            let chopped = evalf_with(
                &d.xreplace(&at),
                15,
                &EvalfOptions {
                    chop: Chop::Yes,
                    ..EvalfOptions::default()
                },
            );
            if !py_eq(&chopped, &s::zero()) {
                continue;
            }
            let a = poly_in(&a.xreplace(&at), x);
            let b = poly_in(&b.xreplace(&at), x);
            let ab = a.pow(2).add(&b.pow(2)).as_expr();
            let more = ops::add(
                &ops::mul(r_u, &log(&ab)),
                &ops::mul(r_v, &log_to_atan(&a, &b)),
            );
            result = ops::add(&result, &more);
        }
    }

    let r_q = get_real_roots(q)?;
    for r in r_q.keys() {
        let h = h.as_expr().subs(t, r);
        result = ops::add(&result, &ops::mul(r, &log(&h)));
    }
    Some(result)
}
