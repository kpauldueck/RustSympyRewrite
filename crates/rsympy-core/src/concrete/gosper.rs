//! `sympy.concrete.gosper`, for quotients of successive terms with rational
//! coefficients. (Others take polys over larger domains.)

use rsympy_num::{Int, Rational};

use crate::error::not_ported;
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::univariate::{Coeffs, div_rem, gcd, monic, mul_coeffs, shift, trim};

use super::hooks;

fn one() -> Rational {
    Rational::from(1)
}

/// `e` as a polynomial in `n`.
fn poly(e: &Expr, n: &Expr) -> Coeffs {
    match hooks::poly(e, n) {
        hooks::InPoly::Coeffs(c) => c.iter().map(Expr::as_rational).collect(),
        _ => None,
    }
    .unwrap_or_else(|| not_ported("gosper_normal (sympy.polys)"))
}

/// An integer that no root of the monic `p` exceeds in absolute value
/// (Cauchy's bound).
fn root_bound(p: &Coeffs) -> i64 {
    let largest = p[..p.len() - 1]
        .iter()
        .map(Rational::abs)
        .max()
        .unwrap_or_else(|| Rational::from(0));
    let (q, _) = largest
        .numer()
        .div_mod(largest.denom())
        .expect("a denominator");
    (q + Int::from(2))
        .as_i64()
        .filter(|b| *b < 5_000)
        .unwrap_or_else(|| not_ported("gosper_normal: Poly.ground_roots (sympy.polys)"))
}

/// `gosper_normal(f, g, n)`: the polynomials `(Z*A, B, C)`.
fn normal(p: &Coeffs, q: &Coeffs) -> (Coeffs, Coeffs, Coeffs) {
    let lead = |p: &Coeffs| p.last().expect("a nonzero polynomial").clone();
    let z = lead(p).div(&lead(q)).expect("nonzero");
    let (mut a, mut b, mut c) = (monic(p), monic(q), vec![one()]);
    // The nonnegative integer roots of `resultant(A(n), B(n + h))`: where a
    // root of `B`, moved by `-h`, is a root of `A`.
    let (a0, b0) = (a.clone(), b.clone());
    let last = root_bound(&a0) + root_bound(&b0);
    for i in 0..=last {
        if gcd(&a0, &shift(&b0, i)).len() == 1 {
            continue;
        }
        let d = gcd(&a, &shift(&b, i));
        a = div_rem(&a, &d).0;
        b = div_rem(&b, &shift(&d, -i)).0;
        for j in 1..=i {
            c = mul_coeffs(&c, &shift(&d, -j));
        }
    }
    let a = a.iter().map(|v| v * &z).collect();
    (a, b, c)
}

fn poly_expr(p: &Coeffs, n: &Expr) -> Expr {
    let p: Vec<Expr> = p.iter().map(Expr::from_rational).collect();
    hooks::poly_expr(&p, n)
}

/// `gosper_normal(f, g, n, polys=False)`.
pub fn gosper_normal(f: &Expr, g: &Expr, n: &Expr) -> (Expr, Expr, Expr) {
    let (p, q) = (poly(f, n), poly(g, n));
    if p.is_empty() || q.is_empty() {
        not_ported("gosper_normal of 0");
    }
    let (a, b, c) = normal(&p, &q);
    (poly_expr(&a, n), poly_expr(&b, n), poly_expr(&c, n))
}

/// The polynomial `x` of degree at most `d` with
/// `a(n)*x(n + 1) - b(n)*x(n) = c(n)`. When there are several, `solve`
/// expresses the leading coefficients by later ones, which become 0.
fn solve_recurrence(a: &Coeffs, b: &Coeffs, c: &Coeffs, d: usize) -> Option<Coeffs> {
    let zero = Rational::from(0);
    let at = |p: &Coeffs, i: usize| p.get(i).cloned().unwrap_or_else(|| zero.clone());
    // the column of the coefficient of n**k, for k = d, ..., 0
    let columns: Vec<Coeffs> = (0..=d)
        .rev()
        .map(|k| {
            let mut power = vec![zero.clone(); k];
            power.push(one());
            let (up, same) = (mul_coeffs(a, &shift(&power, 1)), mul_coeffs(b, &power));
            (0..up.len().max(same.len()))
                .map(|i| &at(&up, i) - &at(&same, i))
                .collect()
        })
        .collect();
    let height = columns.iter().chain([c]).map(Vec::len).max()?;
    let mut m: Vec<Coeffs> = (0..height)
        .map(|i| columns.iter().chain([c]).map(|p| at(p, i)).collect())
        .collect();
    let mut x = vec![zero.clone(); d + 1];
    let mut pivots = Vec::new();
    for col in 0..=d + 1 {
        let top = pivots.len();
        let Some(r) = (top..height).find(|&r| !m[r][col].is_zero()) else {
            continue;
        };
        if col == d + 1 {
            return None; // inconsistent
        }
        m.swap(top, r);
        let row = m[top].clone();
        for (r, other) in m.iter_mut().enumerate() {
            if r != top && !other[col].is_zero() {
                let k = other[col].div(&row[col]).expect("nonzero");
                for (v, p) in other.iter_mut().zip(&row) {
                    *v = &*v - &(&k * p);
                }
            }
        }
        pivots.push(col);
    }
    for (row, &col) in pivots.iter().enumerate() {
        x[d - col] = m[row][d + 1].div(&m[row][col]).expect("nonzero");
    }
    Some(trim(x)).filter(|x| !x.is_empty())
}

/// `gosper_term(f, n)`: the rational function `g` with
/// `f(n) = g(n + 1)*f(n + 1) - g(n)*f(n)`; `None` when there is none.
pub fn gosper_term(f: &Expr, n: &Expr) -> Option<Expr> {
    // (None: 'f' is *not* a hypergeometric term. The normal form does not
    // depend on how hypersimp simplifies the quotient.)
    let (p, q) = hooks::hypersimp_ratio(f, n)?.as_numer_denom();
    let (p, q) = (poly(&p, n), poly(&q, n));
    if p.is_empty() || q.is_empty() {
        not_ported("gosper_normal of 0");
    }
    let (a, b, c) = normal(&p, &q);
    let b = shift(&b, -1);

    let degree = |p: &Coeffs| p.len() as i64 - 1;
    let (na, nb, k) = (degree(&a), degree(&b), degree(&c));
    let mut candidates = Vec::new();
    if na != nb || a.last() != b.last() {
        candidates.push(k - na.max(nb));
    } else {
        candidates.push(k - na + 1);
        if na == 0 {
            candidates.push(0);
        } else {
            let i = na as usize - 1;
            let d = (&b[i] - &a[i]).div(&a[na as usize]).expect("nonzero");
            if d.is_integer() {
                let d = d.numer().as_i64().filter(|d| *d < 200);
                candidates.push(d.unwrap_or_else(|| not_ported("gosper_term of high degree")));
            }
        }
    }
    let d = candidates.into_iter().filter(|d| *d >= 0).max()?;
    let x = solve_recurrence(&a, &b, &c, d as usize)?;
    Some(poly_expr(&b, n) * poly_expr(&x, n) / poly_expr(&c, n))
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
        result = crate::error::catch_kind(crate::ErrorKind::NotImplementedError, || {
            hooks::limit(&(f * (&g + s::one())), k, b) - hooks::limit(&(f * &g), k, a)
        })?;
    }
    Some(hooks::factor(&result))
}
