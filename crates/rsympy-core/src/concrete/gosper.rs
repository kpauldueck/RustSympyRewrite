//! `sympy.concrete.gosper`: Gosper's algorithm for hypergeometric summation.

use rsympy_num::Int;
use rsympy_poly::{Dom, PolyRing};

use crate::error::{ErrorKind, catch_kind, not_ported};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::numbers::{py_eq, s};
use crate::polys::domains::{symbols, wrap_all};
use crate::polys::options::{Extension, Options};
use crate::polys::poly::{Poly, PolyOr};
use crate::polys::polytools::parallel_poly_from_expr;
use crate::polys::solvers::{Value, solve_lin_sys};
use crate::symbol::dummy;

use super::hooks;

/// `gosper_normal(f, g, n)`: the polynomials `(Z*A, B, C)`.
pub fn gosper_normal_polys(f: &Expr, g: &Expr, n: &Expr) -> (Poly, Poly, Poly) {
    let opt = Options {
        field: Some(true),
        extension: Some(Extension::True),
        ..Options::with_gens(std::slice::from_ref(n))
    }
    .done();
    let (polys, opt) = match parallel_poly_from_expr(&[f.clone(), g.clone()], &opt) {
        Ok(v) => v,
        Err(e) => e.raise(),
    };
    normal(&polys[0], &polys[1], n, opt.dom())
}

fn normal(p: &Poly, q: &Poly, n: &Expr, dom: &Dom) -> (Poly, Poly, Poly) {
    if p.rep.is_zero() || q.rep.is_zero() {
        not_ported("gosper_normal of 0");
    }
    let (a, mut big_a) = (p.lc(), p.monic(true));
    let (b, mut big_b) = (q.lc(), q.monic(true));
    let mut big_c = big_a.one();
    let z = a / b;

    let h = dummy(Some("h"), &[]);
    let d = Poly::with_domain(&(n + &h), &[n.clone(), h], dom);
    let PolyOr::Poly(r) = big_a.resultant(&big_b.compose(&d)) else {
        unreachable!("it has the generator h")
    };
    let mut roots: Vec<Int> = r
        .ground_roots()
        .iter()
        .filter_map(|(r, _)| r.as_int().filter(|r| !r.is_negative()).cloned())
        .collect();
    roots.sort();
    for i in roots {
        let i = i
            .as_i64()
            .unwrap_or_else(|| not_ported("gosper_normal: a shift this large"));
        let d = big_a.gcd(&big_b.shift(&Expr::integer(i)));
        big_a = big_a.quo(&d, true);
        big_b = big_b.quo(&d.shift(&Expr::integer(-i)), true);
        for j in 1..=i {
            big_c = big_c.mul(&d.shift(&Expr::integer(-j)));
        }
    }
    (big_a.mul_ground_expr(&z), big_b, big_c)
}

/// `gosper_normal(f, g, n, polys=False)`.
pub fn gosper_normal(f: &Expr, g: &Expr, n: &Expr) -> (Expr, Expr, Expr) {
    let (a, b, c) = gosper_normal_polys(f, g, n);
    (a.as_expr(), b.as_expr(), c.as_expr())
}

/// Whether an expression over `k` is written in one way only, so that what
/// `simplify` does to a quotient of polynomials first does not show.
fn is_canonical(k: &Dom) -> bool {
    match k {
        Dom::QQ | Dom::QQI => true,
        Dom::Alg(a) => a.orig_ext.len() == 1,
        Dom::Frac(r) => {
            let gens = symbols(k);
            let powers = gens.iter().filter(|g| !g.is_Symbol()).count();
            let plain = |g: &Expr| {
                g.is_Symbol()
                    || g.is_Pow() && g.args().iter().all(|a| a.is_Symbol() || a.is_Integer())
            };
            is_canonical(&r.domain) && powers <= 1 && gens.iter().all(plain)
        }
        _ => false,
    }
}

/// The polynomial `x` of degree at most `d` with
/// `a(n)*x(n + 1) - b(n)*x(n) = c(n)`, as `solve` finds it: coefficients it
/// expresses others by become 0. `None` when it is 0 or there is none.
fn solve_recurrence(a: &Poly, b: &Poly, c: &Poly, n: &Expr, d: i64) -> Option<Expr> {
    let k = a.dom();
    let count = usize::try_from(d + 1).expect("not negative");
    let coeffs: Vec<Expr> = (0..count)
        .map(|i| dummy(Some(&format!("c{i}")), &[]))
        .collect();
    let ring = PolyRing::new(wrap_all(&coeffs), k.clone(), rsympy_poly::Order::Lex);
    // H = A*x.shift(1) - B*x - C, by the terms of x
    let one = Expr::integer(1);
    let columns: Vec<Poly> = (0..count)
        .map(|i| {
            let power = Poly::with_domain(&n.powi(d - i as i64), std::slice::from_ref(n), k);
            a.mul(&power.shift(&one)).sub(&b.mul(&power))
        })
        .collect();
    let height = columns
        .iter()
        .chain([c])
        .filter_map(|p| p.degree(0))
        .max()?;
    let mut eqs = Vec::new();
    for i in 0..=height {
        let row = columns.iter().enumerate().map(|(j, p)| {
            let mut monom = vec![0; count];
            monom[j] = 1;
            (monom, p.rep.nth(&[i]))
        });
        let row: Vec<_> = row.filter(|(_, v)| v.truthy()).collect();
        let constant = c.rep.nth(&[i]);
        if row.is_empty() {
            if constant.truthy() && c.nth(&[i]).is_number() {
                return None;
            }
            // (solve leaves out an equation without any of the coefficients,
            // also when it says that something that is not 0 is)
            continue;
        }
        let constant = (vec![0; count], k.neg(&constant));
        eqs.push(ring.from_terms(row.into_iter().chain([constant])));
    }
    let solution = solve_lin_sys(&eqs, &ring)?;
    let mut x = Vec::new();
    for (i, v) in &solution {
        let v = match v {
            Value::Ground(v) => v.clone(),
            // the terms with other coefficients vanish
            Value::Poly(p) => p.constant(),
        };
        let v = crate::polys::domains::to_sympy(k, &v);
        x.push(v * n.powi(d - *i as i64));
    }
    let x = crate::add::add(x);
    (x.is_zero() != Some(true)).then_some(x)
}

/// `gosper_term(f, n)`: the rational function `g` with
/// `f(n) = g(n + 1)*f(n + 1) - g(n)*f(n)`; `None` when there is none.
pub fn gosper_term(f: &Expr, n: &Expr) -> Option<Expr> {
    // (None: 'f' is *not* a hypergeometric term)
    let ratio = hooks::hypersimp_ratio(f, n)?;
    let normal_form = |r: &Expr| {
        let (p, q) = r.as_numer_denom();
        gosper_normal_polys(&p, &q, n)
    };
    let mut form = normal_form(&ratio);
    if !is_canonical(form.0.dom()) {
        form = normal_form(&crate::polys::polytools::cancel(&ratio));
    }
    if !is_canonical(form.0.dom()) {
        form = normal_form(&hooks::simplify_ratio_inf(&ratio));
    }
    let (a, b, c) = form;
    if !is_canonical(a.dom()) {
        not_ported("gosper_term: solve over this domain (sympy.solvers)");
    }
    let b = b.shift(&s::negative_one());

    let degree = |p: &Poly| p.degree(0).expect("not 0");
    let (na, nb, k) = (degree(&a), degree(&b), degree(&c));
    let mut candidates = Vec::new();
    if na != nb || !py_eq(&a.lc(), &b.lc()) {
        candidates.push(k - na.max(nb));
    } else {
        candidates.push(k - na + 1);
        if na == 0 {
            candidates.push(0);
        } else {
            let d = (b.nth(&[na - 1]) - a.nth(&[na - 1])) / a.lc();
            if let Some(d) = d.as_int().filter(|d| !d.is_negative()) {
                candidates.push(
                    d.as_i64()
                        .filter(|d| *d < 1000)
                        .unwrap_or_else(|| not_ported("gosper_term of high degree")),
                );
            }
        }
    }
    let d = candidates.into_iter().filter(|d| *d >= 0).max()?;
    let x = solve_recurrence(&a, &b, &c, n, d)?;
    Some(b.as_expr() * x / c.as_expr())
}

/// `gosper_sum(f, k)` with `k = (k, a, b)`, or a Symbol for the indefinite
/// sum; `None` when not summable.
pub fn gosper_sum(f: &Expr, k: &Expr) -> Option<Expr> {
    if !k.is_cls(C::Tuple) {
        return Some(hooks::factor(&(f * gosper_term(f, k)?)));
    }
    let (k, a, b) = (k.arg(0), k.arg(1), k.arg(2));
    let g = gosper_term(f, k)?;
    let mut result = (f * (&g + s::one())).subs(k, b) - (f * &g).subs(k, a);
    if result.is_cls(C::NaN) {
        // (factor(None) is None)
        result = catch_kind(ErrorKind::NotImplementedError, || {
            hooks::limit(&(f * (&g + s::one())), k, b) - hooks::limit(&(f * &g), k, a)
        })?;
    }
    Some(hooks::factor(&result))
}
