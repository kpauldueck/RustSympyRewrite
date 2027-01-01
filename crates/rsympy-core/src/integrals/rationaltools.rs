//! `sympy.integrals.rationaltools`: the integrals of rational functions.
//!
//! A `RootSum` over a factor of degree 3 or more raises `NotPortedYet`. The number of
//! real roots that `_get_real_roots` compares with is counted for rational
//! coefficients ([`crate::univariate`]); for the domains where
//! `Poly.count_roots` raises `DomainError` that error is taken as read.

use rsympy_poly::El;

use crate::basic::{Pattern, SubsArgs, atoms, has_free, subs};
use crate::error::{ErrorKind, catch_any, not_ported, raise};
use crate::evalf::{Chop, EvalfOptions, evalf_with};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::functions::{Hints, call, log};
use crate::generated::ClassId as C;
use crate::numbers::{py_eq, s};
use crate::ops;
use crate::polys::domains::{from_sympy, poly_ring};
use crate::polys::options::Options;
use crate::polys::polyroots::{RootsOptions, roots};
use crate::polys::polytools::{cancel_with, pair_from_expr};
use crate::polys::{Poly, PolyOr};
use crate::py::PyDict;
use crate::simptools::collect_dict;
use crate::symbol::dummy;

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
                super::risch::reduce::root_sum(q, &t, &func, true)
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

    let pairs = crate::solver_calls::solve_linear(&h.coeffs(None), &c_coeffs);
    let known = |p: &Poly| subs(&p.as_expr(), SubsArgs::Unordered(pairs.clone()), false);
    let opt = Options::with_gens(std::slice::from_ref(x));
    let over = |a: Expr, u: &Poly| cancel_with(&ops::div(&a, &u.as_expr()), &opt, true);
    (over(known(&a), &u), over(known(&b), &v))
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
            h = h.quo(&poly_in(&a.gcd(&q).pow(*j).into_expr(), x), true);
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
fn count_roots(f: &Poly) -> Option<i64> {
    let count = || f.count_roots(None, None);
    catch_any(&[ErrorKind::DomainError], count).ok()
}

/// `_get_real_roots(f, x)`: the real roots of f, if `roots` finds all.
pub fn get_real_roots(f: &Poly) -> Option<PyDict<Expr, i64>> {
    let o = RootsOptions {
        filter: Some("R".to_string()),
        ..RootsOptions::default()
    };
    let rs = roots(&f.expr(), &[], &o);
    match count_roots(f) {
        Some(n) if n != rs.len() as i64 => None,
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
    let mut found = 0; // the roots of q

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
            found += 2;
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
    found += r_q.len() as i64;
    if rsympy_num::fixes::on()
        && q.as_expr().free_symbols().iter().all(|x| x == t)
        && q.degree(0) != Some(found)
    {
        // `chopped` above was not quite 0 for a root, or 0 for none, and the
        // logarithm of that root is missing: the sum over all roots is right
        return None;
    }
    for r in r_q.keys() {
        let h = h.as_expr().subs(t, r);
        result = ops::add(&result, &ops::mul(r, &log(&h)));
    }
    Some(result)
}
