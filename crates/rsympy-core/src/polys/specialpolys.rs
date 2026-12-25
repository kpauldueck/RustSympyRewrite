//! `sympy.polys.specialpolys`, and the polynomials of `orthopolys` and
//! `appellseqs` as [`Poly`] (their dense forms are in
//! `rsympy_poly::orthopolys`).

use rsympy_num::Int;
use rsympy_poly::factortools::dup_zz_cyclotomic_poly;
use rsympy_poly::orthopolys as dense;
use rsympy_poly::{Dom, Dup, El};

use super::constructor::construct_domain;
use super::dmp::DMP;
use super::options::Options;
use super::poly::Poly;
use crate::add::add;
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::logic::boolalg::combinations;
use crate::mul::mul;
use crate::numbers::s;
use crate::ops;
use crate::symbol::dummy;

/// A family of [`named`] polynomials.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Family {
    Jacobi,
    Gegenbauer,
    ChebyshevT,
    ChebyshevU,
    Hermite,
    HermiteProb,
    Legendre,
    Laguerre,
    Bernoulli,
    BernoulliC,
    Genocchi,
    Euler,
    Andre,
}

impl Family {
    /// The family of the function `sympy.polys.orthopolys.{name}` or
    /// `sympy.polys.appellseqs.{name}`, and how many parameters it has.
    pub fn from_name(name: &str) -> Option<(Family, usize)> {
        Some(match name {
            "jacobi_poly" => (Family::Jacobi, 2),
            "gegenbauer_poly" => (Family::Gegenbauer, 1),
            "chebyshevt_poly" => (Family::ChebyshevT, 0),
            "chebyshevu_poly" => (Family::ChebyshevU, 0),
            "hermite_poly" => (Family::Hermite, 0),
            "hermite_prob_poly" => (Family::HermiteProb, 0),
            "legendre_poly" => (Family::Legendre, 0),
            "laguerre_poly" => (Family::Laguerre, 1),
            "bernoulli_poly" => (Family::Bernoulli, 0),
            "bernoulli_c_poly" => (Family::BernoulliC, 0),
            "genocchi_poly" => (Family::Genocchi, 0),
            "euler_poly" => (Family::Euler, 0),
            "andre_poly" => (Family::Andre, 0),
            _ => return None,
        })
    }

    /// `K` of `named_poly`; `None` where it is that of the parameters.
    fn domain(self) -> Option<Dom> {
        match self {
            Family::Jacobi | Family::Gegenbauer | Family::Laguerre => None,
            Family::Legendre | Family::Bernoulli | Family::BernoulliC | Family::Euler => {
                Some(Dom::QQ)
            }
            _ => Some(Dom::ZZ),
        }
    }

    /// `f(n, *params, K)`.
    pub fn dense(self, n: i64, v: &[El], k: &Dom) -> Dup {
        match self {
            Family::Jacobi => dense::dup_jacobi(n, &v[0], &v[1], k),
            Family::Gegenbauer => dense::dup_gegenbauer(n, &v[0], k),
            Family::ChebyshevT => dense::dup_chebyshevt(n, k),
            Family::ChebyshevU => dense::dup_chebyshevu(n, k),
            Family::Hermite => dense::dup_hermite(n, k),
            Family::HermiteProb => dense::dup_hermite_prob(n, k),
            Family::Legendre => dense::dup_legendre(n, k),
            Family::Laguerre => dense::dup_laguerre(n, &v[0], k),
            Family::Bernoulli => dense::dup_bernoulli(n, k),
            Family::BernoulliC => dense::dup_bernoulli_c(n, k),
            Family::Genocchi => dense::dup_genocchi(n, k),
            Family::Euler => dense::dup_euler(n, k),
            Family::Andre => dense::dup_andre(n, k),
        }
    }
}

/// `Poly.new(rep, x)`, or `PurePoly.new(rep, Dummy('x'))` without an `x`.
fn in_generator(rep: Dup, k: &Dom, x: Option<&Expr>) -> Poly {
    let rep = DMP::new(rsympy_poly::densebasic::dup_strip(rep), k, 0);
    let g = x.cloned().unwrap_or_else(|| dummy(Some("x"), &[]));
    Poly {
        pure: x.is_none(),
        ..Poly::new(rep, vec![g])
    }
}

/// `named_poly(n, f, K, name, (x, *params), polys=True)`.
pub fn named_poly(n: i64, f: Family, x: Option<&Expr>, params: &[Expr]) -> Poly {
    if n < 0 {
        raise(
            ErrorKind::ValueError,
            format!("Cannot generate {f:?} polynomial of index {n}"),
        );
    }
    let (k, v) = match f.domain() {
        Some(k) => (k, vec![]),
        None => {
            let opt = Options {
                field: Some(true),
                ..Options::default()
            };
            construct_domain(params, &opt)
        }
    };
    in_generator(f.dense(n, &v, &k), &k, x)
}

/// `spherical_bessel_fn(n, x, polys=True)`.
pub fn spherical_bessel_fn(n: i64, x: Option<&Expr>) -> Poly {
    let x = x.cloned().unwrap_or_else(|| dummy(Some("x"), &[]));
    let k = Dom::ZZ;
    let f = if n < 0 {
        dense::dup_spherical_bessel_fn_minus(-n, &k)
    } else {
        dense::dup_spherical_bessel_fn(n, &k)
    };
    in_generator(f, &k, Some(&ops::div(&s::one(), &x)))
}

/// `cyclotomic_poly(n, x, polys=True)`.
pub fn cyclotomic_poly(n: &Int, x: Option<&Expr>) -> Poly {
    if n.signum() <= 0 {
        raise(
            ErrorKind::ValueError,
            format!("Cannot generate cyclotomic polynomial of order {n}"),
        );
    }
    in_generator(dup_zz_cyclotomic_poly(n, &Dom::ZZ), &Dom::ZZ, x)
}

/// `interpolating_poly(n, x, X, Y)`, for the two sequences.
pub fn interpolating_poly(n: usize, x: &Expr, xs: &[Expr], ys: &[Expr]) -> Expr {
    let numert = mul(xs[..n].iter().map(|a| ops::sub(x, a)).collect());
    let terms = (0..n).zip(ys).map(|(i, y)| {
        let numer = ops::div(&numert, &ops::sub(x, &xs[i]));
        let others = (0..n).filter(|j| *j != i);
        let denom = mul(others.map(|j| ops::sub(&xs[i], &xs[j])).collect());
        ops::mul(&ops::div(&numer, &denom), y)
    });
    add(terms.collect())
}

/// `symmetric_poly(n, *gens)`: the elementary symmetric polynomial of
/// order `n`, as an expression.
pub fn symmetric_poly(n: usize, gens: &[Expr]) -> Expr {
    if n > gens.len() || gens.is_empty() {
        raise(
            ErrorKind::ValueError,
            format!("Cannot generate symmetric polynomial of order {n} for {gens:?}"),
        );
    }
    if n == 0 {
        return s::one();
    }
    let product = |idx: Vec<usize>| mul(idx.into_iter().map(|i| gens[i].clone()).collect());
    add(combinations(gens.len(), n)
        .into_iter()
        .map(product)
        .collect())
}

/// `swinnerton_dyer_poly(n, x)`, as an expression (`swinnerton_dyer_as_poly`
/// is it with `polys=True`).
pub fn swinnerton_dyer_poly(n: i64, x: &Expr) -> Expr {
    match small_swinnerton_dyer(n, x) {
        Some(e) => e,
        None => super::numberfields::minimal_polynomial(&square_roots(n), x, true, None),
    }
}

/// `swinnerton_dyer_poly(n, x, polys=True)`: a PurePoly up to 3 only.
pub fn swinnerton_dyer_as_poly(n: i64, x: &Expr) -> Poly {
    match small_swinnerton_dyer(n, x) {
        Some(e) => Poly {
            pure: true,
            ..Poly::with_gens(&e, std::slice::from_ref(x))
        },
        None => super::numberfields::minimal_poly(&square_roots(n), x, true, None),
    }
}

/// `sqrt(2) + sqrt(3) + ...`, n of them.
fn square_roots(n: i64) -> Expr {
    let mut p = Int::ONE;
    let roots = (0..n).map(|_| {
        p = rsympy_ntheory::nextprime(&p);
        crate::radsimp::sqrt(&Expr::integer(p.clone()))
    });
    add(roots.collect())
}

fn small_swinnerton_dyer(n: i64, x: &Expr) -> Option<Expr> {
    if n <= 0 {
        raise(
            ErrorKind::ValueError,
            format!("Cannot generate Swinnerton-Dyer polynomial of order {n}"),
        );
    }
    let terms: &[(i64, i64)] = match n {
        1 => &[(1, 2), (-2, 0)],
        2 => &[(1, 4), (-10, 2), (1, 0)],
        3 => &[(1, 8), (-40, 6), (352, 4), (-960, 2), (576, 0)],
        _ => return None,
    };
    let term = |(c, e): &(i64, i64)| ops::mul(&Expr::integer(*c), &ops::pow(x, &Expr::integer(*e)));
    Some(add(terms.iter().map(term).collect()))
}

/// `[y_0, y_1, ..., y_n]`.
fn fateman_gens(n: usize) -> Vec<Expr> {
    (0..=n)
        .map(|i| crate::symbol::symbol(&format!("y_{i}")))
        .collect()
}

/// `fateman_poly_F_1(n)`: a trivial gcd.
pub fn fateman_poly_f_1(n: usize) -> (Poly, Poly, Poly) {
    let ys = fateman_gens(n);
    if n == 0 {
        raise(ErrorKind::IndexError, "list index out of range");
    }
    let (y0, y1) = (&ys[0], &ys[1]);
    let int = |c: i64| Expr::integer(c);
    let square = |y: &Expr| ops::pow(y, &int(2));
    let u = ops::add(y0, &add(ys[1..].to_vec()));
    let v = ops::add(&square(y0), &add(ys[1..].iter().map(square).collect()));
    let plus = |e: &Expr, c: i64| ops::add(e, &int(c));
    let f = ops::mul(&plus(&u, 1), &plus(&u, 2));
    let last = ops::mul(&ops::mul(&int(-3), y1), &square(y0));
    let last = plus(&ops::add(&last, &square(y1)), -1);
    let g = ops::mul(&plus(&v, 1), &last);
    let of = |e: &Expr| Poly::with_gens(e, &ys);
    (of(&f), of(&g), of(&int(1)))
}

/// `fateman_poly_F_2(n)`: linearly dense quartic inputs.
pub fn fateman_poly_f_2(n: usize) -> (Poly, Poly, Poly) {
    let ys = fateman_gens(n);
    fateman_squares(&ys[0], &add(ys[1..].to_vec()), &ys)
}

/// `fateman_poly_F_3(n)`: sparse inputs.
pub fn fateman_poly_f_3(n: usize) -> (Poly, Poly, Poly) {
    let ys = fateman_gens(n);
    let e = Expr::integer(n as i64 + 1);
    let powers: Vec<Expr> = ys.iter().map(|y| ops::pow(y, &e)).collect();
    fateman_squares(&powers[0], &add(powers[1..].to_vec()), &ys)
}

/// `(H*F, H*G, H)` for the squares H of `y + u + 1`, F of `y - u - 2` and G
/// of `y + u + 2`.
fn fateman_squares(y: &Expr, u: &Expr, gens: &[Expr]) -> (Poly, Poly, Poly) {
    let square = |e: Expr, c: i64| {
        let e = ops::add(&e, &Expr::integer(c));
        Poly::with_gens(&ops::pow(&e, &Expr::integer(2)), gens)
    };
    let h = square(ops::add(y, u), 1);
    let f = square(ops::sub(y, u), -2);
    let g = square(ops::add(y, u), 2);
    (h.mul(&f), h.mul(&g), h)
}
