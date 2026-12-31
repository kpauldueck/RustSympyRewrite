//! `sympy.polys.numberfields.galoisgroups` and `galois_resolvents`: the Galois
//! groups of polynomials up to degree 6.
//!
//! The roots that a [`Resolvent`] approximates are rational numbers here, close
//! enough by the module's own bound; SymPy has them as mpmath numbers and
//! rounds to the same integers.

use rsympy_num::{Int, Rational};
use rsympy_poly::densearith as da;
use rsympy_poly::densetools::dup_eval;
use rsympy_poly::euclidtools::{dmp_discriminant, dmp_resultant};
use rsympy_poly::factortools::{dmp_irreducible_p, dup_factor_list};
use rsympy_poly::sqfreetools::dup_sqf_p;
use rsympy_poly::{Dom, El};

use crate::combinatorics::perm;
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::polys::DMP;
use crate::polys::domains::algebraic_field_of;
use crate::polys::generated_resolvents::RESOLVENTS;
use crate::polys::poly::Poly;
use crate::polys::polyroots::preprocess_roots;
use crate::polys::rootoftools::{RootOf, RootOfOptions, Which, get_roots, rootof};

/// A polynomial over ZZ.
type Dup = Vec<El>;

/// A member of an enumeration of `sympy.combinatorics.galois`, as the
/// enumeration's number and the member, and whether the group is alternating.
pub type Name = (usize, &'static str, bool);

const ZZ: &Dom = &Dom::ZZ;

fn max_tries_exception() -> ! {
    raise(ErrorKind::MaxTriesException, "")
}

fn int(n: impl Into<Int>) -> El {
    El::Int(n.into())
}

/// The coefficients that `coeff_search(m, 1)` yields.
struct CoeffSearch {
    r: i64,
    c: Vec<i64>,
}

impl CoeffSearch {
    fn new(m: usize) -> CoeffSearch {
        CoeffSearch {
            r: 1,
            c: vec![1; m],
        }
    }

    fn next(&mut self) -> Vec<i64> {
        loop {
            let (r, now) = (self.r, self.c.clone());
            let j = now.iter().rposition(|a| *a != -r).expect("not all of them");
            self.c[j] -= 1;
            self.c[j + 1..].fill(r);
            if self.c.iter().all(|a| *a == 0) {
                self.r += 1;
                self.c.fill(self.r);
            }
            if r == 1 || now.contains(&r) || now.contains(&-r) {
                return now;
            }
        }
    }
}

/// `tschirnhausen_transformation(T, max_tries=max_tries, history=history)`:
/// `A` and `U`.
pub fn tschirnhausen_transformation(
    t: &[El],
    max_tries: i64,
    history: &mut Vec<Dup>,
) -> (Dup, Dup) {
    history.push(t.to_vec());
    let mut generators: Vec<(usize, CoeffSearch)> = Vec::new();
    let mut sum = 3;
    let mut degree = 2;
    let mut next = |degree: usize| {
        let at = generators.iter().position(|(d, _)| *d == degree);
        let at = at.unwrap_or_else(|| {
            generators.push((degree, CoeffSearch::new(degree)));
            generators.len() - 1
        });
        generators[at].1.next()
    };
    for _ in 0..max_tries {
        let mut coeffs = next(degree);
        let m = coeffs.iter().map(|c| c.unsigned_abs() as usize).max();
        if degree + m.expect("a coefficient") > sum {
            if degree == 2 {
                sum += 1;
                degree = sum - 1;
            } else {
                degree -= 1;
            }
            coeffs = next(degree);
        }
        let a: Dup = std::iter::once(int(1))
            .chain(coeffs.into_iter().map(int))
            .collect();
        let u = characteristic(t, &a);
        if !history.contains(&u) && dup_sqf_p(&u, ZZ) {
            return (a, u);
        }
    }
    max_tries_exception()
}

/// `T.resultant(X - A)` as a polynomial in `X`.
fn characteristic(t: &[El], a: &[El]) -> Dup {
    let ground = |c: &El| {
        let zero = ZZ.is_zero(c);
        El::List(if zero { vec![] } else { vec![c.clone()] })
    };
    let f: Dup = t.iter().map(ground).collect();
    let mut g: Dup = da::dup_neg(a, ZZ).iter().map(ground).collect();
    let last = ZZ.neg(a.last().expect("a constant"));
    *g.last_mut().expect("a constant") = El::List(vec![int(1), last]);
    match dmp_resultant(&f, &g, 1, ZZ) {
        El::List(v) => v,
        c => panic!("no polynomial: {c:?}"),
    }
}

/// `has_square_disc(T)`.
fn has_square_disc(t: &[El]) -> bool {
    is_square(&dmp_discriminant(t, 0, ZZ))
}

fn is_square(d: &El) -> bool {
    ZZ.is_square(d)
}

/// `get_resolvent_by_lookup(T, number)`.
pub fn get_resolvent_by_lookup(t: &[El], number: usize) -> Dup {
    let key = (t.len() as i64 - 1, number);
    let Some((_, table)) = RESOLVENTS.iter().find(|(k, _)| *k == key) else {
        raise(ErrorKind::KeyError, format!("{key:?}"));
    };
    let value = |terms: &&[(i32, &[u8])]| {
        let mut sum = Int::ZERO;
        for (c, exponents) in terms.iter() {
            let mut term = Int::from(i64::from(*c));
            for (s, n) in t[1..].iter().zip(*exponents) {
                if *n > 0 {
                    term = &term * &s.as_int().pow(u64::from(*n));
                }
            }
            sum = &sum + &term;
        }
        int(sum)
    };
    std::iter::once(int(1))
        .chain(table.iter().map(value))
        .collect()
}

/// `x + y*I`
type Complex = (Rational, Rational);

fn complex_mul(a: &Complex, b: &Complex) -> Complex {
    (
        &(&a.0 * &b.0) - &(&a.1 * &b.1),
        &(&a.0 * &b.1) + &(&a.1 * &b.0),
    )
}

fn complex_add(a: &Complex, b: &Complex) -> Complex {
    (&a.0 + &b.0, &a.1 + &b.1)
}

fn round(a: &Rational) -> Int {
    (a + &Rational::from_reduced(Int::ONE, Int::small(2))).floor()
}

/// `Resolvent(F, X, s)`; `F` is a sum of products of the `X` with these
/// indices.
struct Resolvent {
    f: Vec<Vec<usize>>,
    s: Vec<Vec<usize>>,
}

impl Resolvent {
    /// `approximate_roots_of_poly(T)`, with `extra` more bits than the
    /// coefficients need.
    fn approximate_roots_of_poly(&self, t: &Poly, extra: u64) -> Vec<Complex> {
        let (coeff, t) = preprocess_roots(t);
        let coeff = coeff.as_rational().expect("a number");
        let roots = get_roots(Which::All, &t, false);
        let approximate = |size: &Rational| -> Vec<Complex> {
            let root = |e: &Expr| {
                let tol = (size.clone(), size.clone());
                let (re, im) = match RootOf::of(e) {
                    Some(r) => r.eval_rational_parts(tol),
                    None => (
                        e.as_rational().expect("a number"),
                        Rational::from(Int::ZERO),
                    ),
                };
                (&re * &coeff, &im * &coeff)
            };
            roots.iter().map(root).collect()
        };
        let one = Rational::from(Int::ONE);
        let size = |c: &Complex| &c.0.abs() + &c.1.abs();
        let start = approximate(&one);
        let largest = start.iter().map(size).max().expect("a root");
        let around = &coeff.abs() * &Rational::from(Int::small(2));
        let bound = &(&largest + &around) + &Rational::from(Int::small(2));
        let bound = &bound.floor() + &Int::ONE;
        // r**m*(m*t + 1)*M**(m*t - 1)*eps < 1/2
        let (r, m, t) = (self.f.len(), self.s.len(), self.f[0].len());
        let worst = &Int::from(r as i64).pow(m as u64) * &Int::from((m * t + 1) as i64);
        let worst = &worst * &bound.pow((m * t - 1) as u64);
        // (the error has two parts, times the coefficient)
        let worst = &worst * &Int::small(2).pow(extra);
        let worst = &Rational::from(&worst * &Int::small(8)) * &(&coeff.abs() + &one);
        approximate(&worst.recip().expect("not zero"))
    }

    fn roots_of_self(&self, t: &Poly) -> Vec<Complex> {
        self.roots_of_self_with(t, 0)
    }

    fn roots_of_self_with(&self, t: &Poly, extra: u64) -> Vec<Complex> {
        let x = self.approximate_roots_of_poly(t, extra);
        let value = |s: &Vec<usize>| {
            let zero = (Rational::from(Int::ZERO), Rational::from(Int::ZERO));
            self.f.iter().fold(zero, |sum, term| {
                let product = (term.iter().map(|k| x[s[*k]].clone()))
                    .reduce(|a, b| complex_mul(&a, &b))
                    .expect("a factor");
                complex_add(&sum, &product)
            })
        };
        self.s.iter().map(value).collect()
    }

    /// `eval_for_poly(T, find_integer_root=True)`: the resolvent, and the
    /// index of its first integer root.
    fn eval_for_poly(&self, t: &Poly) -> (Dup, Option<usize>) {
        let roots = self.roots_of_self(t);
        let r = Self::from_roots(&roots);
        let index = integer_roots(&roots)
            .into_iter()
            .find(|(_, a)| ZZ.is_zero(&dup_eval(&r, a, ZZ)))
            .map(|(i, _)| i);
        (r, index)
    }

    /// The polynomial with these roots, its coefficients rounded.
    fn from_roots(roots: &[Complex]) -> Dup {
        (Self::products(roots).iter())
            .map(|c| int(round(&c.0)))
            .collect()
    }

    /// The polynomial with these roots.
    fn products(roots: &[Complex]) -> Vec<Complex> {
        let zero = Rational::from(Int::ZERO);
        let mut r: Vec<Complex> = vec![(Rational::from(Int::ONE), zero.clone())];
        for root in roots {
            let minus = (-&root.0, -&root.1);
            r.push((zero.clone(), zero.clone()));
            for k in (1..r.len()).rev() {
                r[k] = complex_add(&r[k], &complex_mul(&r[k - 1], &minus));
            }
        }
        r
    }
}

/// The roots close to integers, as `round_roots_to_integers_for_poly` gives
/// them.
fn integer_roots(roots: &[Complex]) -> Vec<(usize, El)> {
    (roots.iter().enumerate())
        .filter(|(_, r)| round(&r.1).is_zero())
        .map(|(i, r)| (i, int(round(&r.0))))
        .collect()
}

/// The bits of [`Resolvent0`]'s approximations beyond what the coefficients
/// need.
const EXTRA: u64 = 24;

/// SymPy's `approximate_roots_of_poly` asks each root of `T` (after
/// `preprocess_roots`) for `eval_approx`, which a rational one has not.
fn rational_roots(t: &Poly) {
    let (_, t) = preprocess_roots(t);
    if let Some(e) = (get_roots(Which::All, &t, false).iter()).find(|e| RootOf::of(e).is_none()) {
        let name = e.class_name();
        raise(
            ErrorKind::AttributeError,
            format!("'{name}' object has no attribute 'eval_approx'"),
        )
    }
}

/// `approximate_roots_of_poly(T, target)` of a resolvent of `r` terms of
/// degree `t` and `m` permutations, as SymPy computes it with mpmath: the
/// precision of its context, and the roots.
pub fn approximate_roots_mpmath(
    t: &Poly,
    r: i64,
    m: i64,
    deg: i64,
    coeffs: bool,
) -> (i64, Vec<rsympy_mpf::Mpc>) {
    use rsympy_mpf::{
        FZERO, Mpf, Rnd, from_int, from_rational, mpc_abs, mpc_mul_mpf, mpc_pos, mpf_abs, mpf_add,
        mpf_cmp, mpf_mul,
    };
    let near = Rnd::Nearest;
    let fastlog = |x: &Mpf| x.exp.as_i64().expect("an exponent") + x.bc;
    let (coeff, scaled) = preprocess_roots(t);
    let q = coeff.as_rational().expect("a number");
    // ctx.mpf(str(coeff)), at 53 bits
    let c = from_rational(q.numer(), q.denom(), 53, near).unwrap_or_else(|_| unreachable!("q > 0"));
    let roots = get_roots(Which::All, &scaled, false);
    let one = from_int(&Int::ONE, 53, near);
    // M = max(abs(b) for b in approx0) + 1
    let mut largest: Option<Mpf> = None;
    for e in &roots {
        let q = match crate::evalf::evalf_with_bounded_error(e, None, 0) {
            crate::evalf::Res::Quad(q) => q,
            crate::evalf::Res::ComplexInfinity => crate::error::not_ported("a root at infinity"),
        };
        let size = match (q.re, q.im) {
            (re, Some(im)) => {
                let z = mpc_mul_mpf(&(re.unwrap_or(FZERO), im), &c, 53, near);
                mpc_abs(&z, 53, near)
            }
            (re, None) => mpf_abs(&mpf_mul(&c, &re.unwrap_or(FZERO), 53, near), 53, near),
        };
        if largest.as_ref().is_none_or(|l| mpf_cmp(&size, l) > 0) {
            largest = Some(size);
        }
    }
    let big = mpf_add(&largest.expect("a root"), &one, 53, near);
    // get_prec(M, target)
    let (factor, power) = if coeffs {
        (
            Int::from(r).pow(m as u64) * Int::from(m * deg + 1),
            m * deg - 1,
        )
    } else {
        (Int::from(r * (deg + 1)), deg - 1)
    };
    let two = from_int(&Int::small(2), 53, near);
    let value = if power == 0 || mpf_cmp(&big, &two) < 0 {
        // (an integer, which evalf gives with one bit)
        let at = if power == 0 {
            Int::ONE
        } else {
            Int::small(2).pow(power as u64)
        };
        from_int(&(&(&factor * &at) * &Int::small(2)), 1, near)
    } else {
        // Horner's rule in RR
        let mut v = from_int(&factor, 53, near);
        for _ in 0..power {
            v = mpf_mul(&v, &big, 53, near);
        }
        mpf_mul(&v, &two, 53, near)
    };
    let bits = fastlog(&value) + 1;
    let p = bits + fastlog(&big) + 1 + 1;
    let d = rsympy_mpf::prec_to_dps(p);
    let mut out = vec![];
    for e in &roots {
        let Some(root) = RootOf::of(e) else {
            raise(
                ErrorKind::AttributeError,
                format!("'{}' object has no attribute 'eval_approx'", e.class_name()),
            )
        };
        let z = match root.eval_approx_mpmath(d) {
            rsympy_mpf::ctx::Value::Mpf(x) => (x, FZERO),
            rsympy_mpf::ctx::Value::Mpc(z) => z,
        };
        // coeff*ctx.mpc(r)
        out.push(mpc_mul_mpf(&mpc_pos(&z, p, near), &c, p, near));
    }
    (p, out)
}

/// Whether `a` is within `d` of a half integer, where SymPy's rounding of
/// an approximation (to even, with its own error) may differ from this one.
fn near_half(a: &Rational, d: &Rational) -> bool {
    let half = Rational::from_reduced(Int::ONE, Int::small(2));
    let x = a - &Rational::from(a.floor());
    (&x - &half).abs() < *d
}

/// `Resolvent(F, X, s)`, with `F` a sum of products of the `X` with these
/// indices (an index once for each power) and `s` the permutations.
pub struct Resolvent0 {
    r: Resolvent,
}

impl Resolvent0 {
    pub fn new(f: Vec<Vec<usize>>, s: Vec<Vec<usize>>) -> Self {
        Resolvent0 {
            r: Resolvent { f, s },
        }
    }

    /// `eval_for_poly(T, find_integer_root)`: the resolvent and its first
    /// integer root with the index, if wanted; `None` where SymPy's
    /// approximations might round otherwise, or SymPy raises
    /// ResolventException (a coefficient that is not an integer).
    pub fn eval_for_poly(&self, t: &Poly, find: bool) -> Option<(Dup, Option<(El, usize)>)> {
        rational_roots(t);
        let roots = self.r.roots_of_self_with(t, EXTRA);
        let close = Rational::from_reduced(Int::ONE, Int::small(4096));
        let integer = |c: &Complex| {
            let near = |a: &Rational| (a - &Rational::from(round(a))).abs() < close;
            near(&c.0) && near(&c.1) && round(&c.1).is_zero()
        };
        let products = Resolvent::products(&roots);
        if !products.iter().all(integer) {
            return None;
        }
        let r: Dup = products.iter().map(|c| int(round(&c.0))).collect();
        if !find {
            return Some((r, None));
        }
        if roots
            .iter()
            .any(|c| near_half(&c.0, &close) || near_half(&c.1, &close))
        {
            return None;
        }
        let found = (integer_roots(&roots).into_iter())
            .find(|(_, a)| ZZ.is_zero(&dup_eval(&r, a, ZZ)))
            .map(|(i, a)| (a, i));
        Some((r, found))
    }

    /// `round_roots_to_integers_for_poly(T)`: the index and rounded real
    /// part of each root whose imaginary part rounds to 0; `None` where
    /// SymPy's rougher approximations (to a quarter, about) might round
    /// otherwise.
    pub fn round_roots_to_integers_for_poly(&self, t: &Poly) -> Option<Vec<(usize, El)>> {
        rational_roots(t);
        let roots = self.r.roots_of_self_with(t, EXTRA);
        let quarter = Rational::from_reduced(Int::ONE, Int::small(4));
        if roots
            .iter()
            .any(|c| near_half(&c.0, &quarter) || near_half(&c.1, &quarter))
        {
            return None;
        }
        Some(integer_roots(&roots))
    }
}

fn poly_of(t: &[El]) -> Poly {
    let gens = vec![crate::symbol::symbol("x")];
    Poly::new(DMP::new(t.to_vec(), ZZ, 0), gens)
}

fn swap(n: usize, pairs: &[(usize, usize)]) -> Vec<usize> {
    let mut v = perm::identity(n);
    for (i, j) in pairs {
        v.swap(*i, *j);
    }
    v
}

/// The second resolvent of degree 4 and 5: the discriminant of the one of
/// `X0*X1**2 + X1*X2**2 + ...` and `tau`, after `sigma`.
fn second_discriminant(t: &Poly, sigma: &[usize], tau: Vec<usize>) -> El {
    let n = sigma.len();
    let f = (0..n).map(|i| vec![sigma[i], sigma[(i + 1) % n], sigma[(i + 1) % n]]);
    let conjugate = |tau: &[usize]| perm::mul(&perm::mul(sigma, tau), sigma);
    let r2 = Resolvent {
        f: f.collect(),
        s: vec![conjugate(&perm::identity(n)), conjugate(&tau)],
    };
    dmp_discriminant(&r2.eval_for_poly(t).0, 0, ZZ)
}

/// `_galois_group_degree_4_root_approx(T, max_tries)`.
pub fn degree_4_root_approx(t: &[El], max_tries: i64) -> Name {
    let r1 = Resolvent {
        f: vec![vec![0, 2], vec![1, 3]],
        s: vec![swap(4, &[]), swap(4, &[(0, 1)]), swap(4, &[(0, 3)])],
    };
    let mut t = t.to_vec();
    let mut history = Vec::new();
    for i in 0..max_tries {
        if i > 0 {
            t = tschirnhausen_transformation(&t, max_tries, &mut history).1;
        }
        let p = poly_of(&t);
        let (r, i0) = r1.eval_for_poly(&p);
        if !dup_sqf_p(&r, ZZ) {
            continue;
        }
        let sq_disc = has_square_disc(&t);
        let Some(i0) = i0 else {
            return if sq_disc {
                (4, "A4", true)
            } else {
                (4, "S4", false)
            };
        };
        if sq_disc {
            return (4, "V", true);
        }
        let d = second_discriminant(&p, &r1.s[i0], swap(4, &[(0, 2)]));
        if ZZ.is_zero(&d) {
            continue;
        }
        return (4, if is_square(&d) { "C4" } else { "D4" }, false);
    }
    max_tries_exception()
}

/// The first of `T` and its transformations whose resolvent is square-free,
/// and that resolvent.
fn squarefree_resolvent(t: &[El], number: usize, max_tries: i64) -> (Dup, Dup) {
    let mut t = t.to_vec();
    let mut history = Vec::new();
    for _ in 0..max_tries {
        let r = get_resolvent_by_lookup(&t, number);
        if dup_sqf_p(&r, ZZ) {
            return (t, r);
        }
        t = tschirnhausen_transformation(&t, max_tries, &mut history).1;
    }
    max_tries_exception()
}

fn assertion() -> ! {
    raise(ErrorKind::AssertionError, "")
}

/// `_galois_group_degree_4_lookup(T, max_tries)`.
pub fn degree_4_lookup(t: &[El], max_tries: i64) -> Name {
    let (t, r) = squarefree_resolvent(t, 0, max_tries);
    let mut degrees: Vec<usize> = (dup_factor_list(&r, ZZ).1.iter())
        .flat_map(|(f, e)| rsympy_num::limit::repeated(f.len() - 1, *e as usize))
        .collect();
    degrees.sort_unstable();
    match degrees[..] {
        [6] if has_square_disc(&t) => (4, "A4", true),
        [6] => (4, "S4", false),
        [1, 1, 4] => (4, "C4", false),
        [2, 2, 2] => (4, "V", true),
        [2, 4] => (4, "D4", false),
        _ => assertion(),
    }
}

/// `_galois_group_degree_5_hybrid(T, max_tries)`.
pub fn degree_5_hybrid(t: &[El], max_tries: i64) -> Name {
    let pairs = [
        [(1, 4), (2, 3)],
        [(2, 0), (3, 4)],
        [(3, 1), (4, 0)],
        [(4, 2), (0, 1)],
        [(0, 3), (1, 2)],
    ];
    let term = |(i, p): (usize, &[(usize, usize); 2])| p.map(|(j, k)| vec![i, i, j, k]);
    let swaps = [(0, 1), (0, 2), (0, 3), (0, 4), (1, 4)];
    let r51 = Resolvent {
        f: pairs.iter().enumerate().flat_map(term).collect(),
        s: std::iter::once(swap(5, &[]))
            .chain(swaps.iter().map(|p| swap(5, &[*p])))
            .collect(),
    };
    let mut t = t.to_vec();
    let mut history = Vec::new();
    let mut reached_second_stage = false;
    for i in 0..max_tries {
        if i > 0 {
            t = tschirnhausen_transformation(&t, max_tries, &mut history).1;
        }
        let r = get_resolvent_by_lookup(&t, 1);
        if !dup_sqf_p(&r, ZZ) {
            continue;
        }
        if !reached_second_stage {
            if let Some(name) = large_group_of_degree_5(&t, &r) {
                return name;
            }
            reached_second_stage = true;
        }
        let p = poly_of(&t);
        let rounded = integer_roots(&r51.roots_of_self(&p));
        let found = (rounded.iter())
            .find(|(_, a)| ZZ.is_zero(&dup_eval(&r, a, ZZ)))
            .or(rounded.last());
        let Some((i0, _)) = found else {
            raise(ErrorKind::UnboundLocalError, "permutation_index");
        };
        let d = second_discriminant(&p, &r51.s[*i0], swap(5, &[(0, 1), (2, 4)]));
        if ZZ.is_zero(&d) {
            continue;
        }
        return (5, if is_square(&d) { "C5" } else { "D5" }, true);
    }
    max_tries_exception()
}

/// The groups of degree 5 that the resolvent and the discriminant tell apart.
fn large_group_of_degree_5(t: &[El], r: &[El]) -> Option<Name> {
    let sq_disc = has_square_disc(t);
    if dmp_irreducible_p(r, 0, ZZ) {
        return Some(if sq_disc {
            (5, "A5", true)
        } else {
            (5, "S5", false)
        });
    }
    (!sq_disc).then_some((5, "M20", false))
}

/// `_galois_group_degree_5_lookup_ext_factor(T, max_tries)`.
pub fn degree_5_lookup_ext_factor(t0: &[El], max_tries: i64) -> Name {
    let (t, r) = squarefree_resolvent(t0, 1, max_tries);
    if let Some(name) = large_group_of_degree_5(&t, &r) {
        return name;
    }
    let p = poly_of(t0);
    let options = RootOfOptions {
        radicals: false,
        expand: true,
    };
    let root = rootof(&p.as_expr(), None, &Expr::integer(4), options);
    let modulus = p.set_domain(&Dom::QQ).rep.rep;
    let fl = p
        .set_domain(&algebraic_field_of(modulus, &root))
        .factor_list();
    (5, if fl.1.len() == 5 { "C5" } else { "D5" }, true)
}

/// `_galois_group_degree_6_lookup(T, max_tries)`.
pub fn degree_6_lookup(t: &[El], max_tries: i64) -> Name {
    let (t, r) = squarefree_resolvent(t, 1, max_tries);
    let factors: Vec<Dup> = (dup_factor_list(&r, ZZ).1.into_iter())
        .map(|(f, _)| f)
        .collect();
    let of_degree = |d: usize| factors.iter().filter(move |f| f.len() == d + 1);
    let mut degrees: Vec<usize> = factors.iter().map(|f| f.len() - 1).collect();
    degrees.sort_unstable();
    let square = |d: usize| of_degree(d).next().is_some_and(|f| has_square_disc(f));
    let t_square = has_square_disc(&t);
    let name = |yes: bool, a: &'static str, b: &'static str| (6, if yes { a } else { b }, false);
    match degrees[..] {
        [1, 2, 3] => return name(square(3), "C6", "D6"),
        [3, 3] => return name(of_degree(3).any(|f| has_square_disc(f)), "G18", "G36m"),
        [2, 4] if t_square => return (6, "S4p", true),
        [2, 4] => return name(square(4), "A4xC2", "S4xC2"),
        [1, 1, 4] if t_square => return (6, "A4", true),
        [1, 1, 4] => return (6, "S4m", false),
        [1, 5] if t_square => return (6, "PSL2F5", true),
        [1, 5] => return (6, "PGL2F5", false),
        [1, 1, 1, 3] => return (6, "S3", false),
        [6] => {}
        _ => assertion(),
    }
    let (t, r) = squarefree_resolvent(&t, 2, max_tries);
    let irreducible = dmp_irreducible_p(&r, 0, ZZ);
    match (irreducible, has_square_disc(&t)) {
        (true, true) => (6, "A6", true),
        (true, false) => (6, "S6", false),
        (false, true) => (6, "G36p", true),
        (false, false) => (6, "G72", false),
    }
}

/// `_galois_group_degree_3(T)`.
pub fn degree_3(t: &[El]) -> Name {
    if has_square_disc(t) {
        (3, "A3", true)
    } else {
        (3, "S3", false)
    }
}

/// `Poly.galois_group(max_tries=max_tries)`.
pub fn galois_group(f: &Poly, max_tries: i64) -> Name {
    let value = |m: &str| -> ! { raise(ErrorKind::ValueError, m) };
    if !f.is_univariate() || !f.rep.is_irreducible() || !matches!(f.dom(), Dom::ZZ | Dom::QQ) {
        value("Polynomial must be irreducible and univariate over ZZ or QQ.");
    }
    match f.degree(0).unwrap_or(-1) {
        7.. => value("Only polynomials up to degree 6 are supported."),
        ..1 => value("Constant polynomial has no Galois group."),
        1 => (1, "S1", true),
        2 => (2, "S2", false),
        n => {
            let g = f.make_monic_over_integers_by_scaling_roots().0.rep.rep;
            match n {
                3 => degree_3(&g),
                4 => degree_4_lookup(&g, max_tries),
                5 => degree_5_lookup_ext_factor(&g, max_tries),
                _ => degree_6_lookup(&g, max_tries),
            }
        }
    }
}
