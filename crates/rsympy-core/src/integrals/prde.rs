//! `sympy.integrals.prde`: the parametric Risch differential equation
//! `Dy + f*y == Sum(ci*gi)`.
//!
//! `G` is a list of fractions, `Q` a list of polynomials: the terms of the
//! right hand side. A solution is a basis `h` of the possible `y` and a
//! matrix `A` of the relations between its coefficients and the `ci`.

pub(super) mod pending;
mod polymatrix;

pub use polymatrix::PolyMatrix;

use rsympy_num::Int;

use crate::add::add;
use crate::error::{ErrorKind, catch_any, not_ported, raise};
use crate::expr::Expr;
use crate::mul::mul;
use crate::numbers::s;
use crate::ops;
use crate::polys::constructor::construct_domain;
use crate::polys::domains::convert_expr;
use crate::polys::options::{Extension, Options};
use crate::polys::poly::Poly;
use crate::polys::polytools::{Method, cancel, generic_factor_list, lcm_expr};
use crate::symbol::dummy;

use super::rde::{
    Frac, Kind, Num, bound_degree, common_denom, deg, diff, int, is_zero, lead, minus_quotient,
    order_at_oo, order_of, poly_rde_kind, power, rational_roots, reduced_b, small, special_poly,
    weak_normalizer,
};
use super::risch::{
    DifferentialExtension, as_poly, derivation, derivation_basic, frac_in, frac_in_cancel,
    frac_in_field, gcdex_diophantine, must_poly, poly_in, poly_int, poly_of, splitfactor,
};
use pending::{recognize_log_derivative, residue_reduce, residue_reduce_derivation};

fn not_implemented(what: &str) -> ! {
    raise(ErrorKind::NotImplementedError, what)
}

fn field_poly(e: &Expr, t: &Expr) -> Poly {
    let opt = Options {
        field: Some(true),
        ..Options::with_gens(std::slice::from_ref(t))
    };
    Poly::from_basic(e, &opt.done())
}

/// `reduce(lambda i, j: i.lcm(j), first, *rest)`.
fn lcm_all<'a>(first: &Poly, rest: impl IntoIterator<Item = &'a Poly>) -> Poly {
    rest.into_iter().fold(first.clone(), |i, j| i.lcm(j))
}

/// `max(qi.degree(t) for qi in Q)`, `None` if all are zero.
fn max_degree<'a>(q: impl IntoIterator<Item = &'a Poly>, t: &Expr) -> Option<i64> {
    q.into_iter().filter_map(|q| deg(q, t)).max()
}

/// `Matrix(n + 1, m, lambda i, j: Q[j].nth(i), t)` for the degree `n` of
/// the polynomials; without rows if all are zero.
fn coefficients(q: &[Poly], gens: &[Expr], shift: i64, degree: Option<i64>) -> PolyMatrix {
    let rows = degree.map_or(0, |n| n + 1 - shift).max(0) as usize;
    PolyMatrix::tabulate(rows, q.len(), gens, |i, j| q[j].nth(&[i as i64 + shift]))
}

// ---------------------------------------------------------------------------
// denominators

/// `prde_normal_denom(fa, fd, G, DE)`: `(a, (ba, bd), G, h)`.
pub fn prde_normal_denom(
    fa: &Poly,
    fd: &Poly,
    g: &[Frac],
    de: &DifferentialExtension,
) -> (Poly, Frac, Vec<Frac>, Poly) {
    let (dn, _) = splitfactor(fd, de);
    let gd = lcm_all(&poly_int(1, de.t()), g.iter().map(|(_, d)| d));
    let (en, _) = splitfactor(&gd, de);
    let (a, h) = common_denom(&dn, &en, de);
    let c = a.mul(&h);
    let ba = (a.mul(fa))
        .sub(&dn.mul(&derivation(&h, de)).mul(fd))
        .cancel_include(fd);
    let g = g.iter().map(|(a, d)| c.mul(a).cancel_include(d)).collect();
    (a, ba, g, h)
}

/// `real_imag(ba, bd, gen)`: the real and the imaginary part of the
/// numerator of `ba/bd` at `sqrt(-1)`, and the denominator.
pub fn real_imag(ba: &Poly, bd: &Poly, generator: &Expr) -> (Poly, Poly, Poly) {
    let gens = std::slice::from_ref(generator);
    // the coefficients with the degrees r and r + 2 (mod 4)
    let part = |p: &Poly, r: i64| {
        let mut sum = s::zero();
        for (m, c) in p.terms(None) {
            if m[0] % 4 == r {
                sum = ops::add(&sum, &c);
            } else if m[0] % 4 == r + 2 {
                sum = ops::add(&sum, &ops::neg(&c));
            }
        }
        sum
    };
    let (bd, ba) = (must_poly(bd, gens), must_poly(ba, gens));
    let (bd_real, bd_imag) = (part(&bd, 0), part(&bd, 1));
    let (ba_real, ba_imag) = (part(&ba, 0), part(&ba, 1));
    let poly = |e: Expr| must_poly(&e, gens);
    (
        poly(ops::add(
            &ops::mul(&ba_real, &bd_real),
            &ops::mul(&ba_imag, &bd_imag),
        )),
        poly(ops::sub(
            &ops::mul(&ba_imag, &bd_real),
            &ops::mul(&ba_real, &bd_imag),
        )),
        poly(ops::add(
            &ops::mul(&bd_real, &bd_real),
            &ops::mul(&bd_imag, &bd_imag),
        )),
    )
}

/// `prde_special_denom(a, ba, bd, G, DE, case)`: `(A, B, GG, h)`.
pub fn prde_special_denom(
    a: &Poly,
    ba: &Poly,
    bd: &Poly,
    g: &[Frac],
    de: &DifferentialExtension,
    case: Option<&str>,
) -> (Poly, Poly, Vec<Frac>, Poly) {
    let case = case.unwrap_or(de.case());
    let t = de.t();
    let Some(p) = special_poly(case, t) else {
        return (a.clone(), ba.quo(bd, true), g.to_vec(), poly_int(1, t));
    };

    let nb = order_of(ba, bd, &p, t);
    if g.is_empty() {
        raise(ErrorKind::ValueError, "min() iterable argument is empty");
    }
    // (None is oo)
    let nc = g.iter().filter_map(|(a, d)| order_of(a, d, &p, t)).min();
    let below = nb.map_or(0, |n| n.min(0));
    let mut n = nc.map_or(0, |nc| (nc - below).min(0));
    if nb == Some(0) {
        // Possible cancellation.
        let dcoeff = de
            .d()
            .quo(&special_poly(case, t).expect("no other case"), true);
        let found = de.decremented(|| {
            let u = de.t();
            if case == "exp" {
                let (alphaa, alphad) = frac_in(&minus_quotient(ba, bd, a, &s::zero()), u);
                let (etaa, etad) = frac_in(&dcoeff, u);
                let (q, m, _) = parametric_log_deriv(&alphaa, &alphad, &etaa, &etad, de)?;
                return (q == s::one()).then_some(m);
            }
            let (betaa, alphaa, alphad) = real_imag(ba, &bd.mul(a), u);
            let (etaa, etad) = frac_in(&dcoeff, u);
            if !recognize_log_derivative(&poly_int(2, u).mul(&betaa), &alphad, de, None) {
                return None;
            }
            let a = parametric_log_deriv(&alphaa, &alphad, &etaa, &etad, de);
            let b = parametric_log_deriv(&betaa, &alphad, &etaa, &etad, de);
            let ((q, m, _), _) = a.zip(b)?;
            (q == s::one()).then(|| ops::div(&m, &int(2)))
        });
        if let Some(m) = found
            && ops::lt(&m, &int(n)).truthy()
        {
            if !m.is_Integer() {
                // p**-n
                raise(
                    ErrorKind::TypeError,
                    "unsupported operand type(s) for ** or pow()",
                );
            }
            n = small(&m);
        }
    }
    let p_big = power(&p, nb.map_or(0, |nb| (-nb).max(0)));
    let pn = power(&p, -n); // This is 1/h
    let b = reduced_b(a, ba, bd, &p, &p_big, &int(n), de);
    let g = g
        .iter()
        .map(|(ga, gd)| ga.mul(&p_big).mul(&pn).cancel_include(gd))
        .collect();
    // (a*p**N, (b + n*a*Dp/p)*p**N, g1*p**(N - n), ..., gm*p**(N - n), p**-n)
    (a.mul(&p_big), b, g, pn)
}

// ---------------------------------------------------------------------------
// constraints

/// `prde_linear_constraints(a, b, G, DE)`: the polynomial parts of the `gi`
/// and the constraints for the others to vanish.
pub fn prde_linear_constraints(g: &[Frac], de: &DifferentialExtension) -> (Vec<Poly>, PolyMatrix) {
    let Some(((_, first), rest)) = g.split_first() else {
        raise(
            ErrorKind::ValueError,
            "not enough values to unpack (expected 2, got 0)",
        );
    };
    let d = lcm_all(first, rest.iter().map(|(_, d)| d)).to_field();
    let (q, r): (Vec<Poly>, Vec<Poly>) = g
        .iter()
        .map(|(ga, gd)| ga.mul(&d.quo(gd, true)).div(&d, true))
        .unzip();
    let t = de.t();
    let m = coefficients(&r, std::slice::from_ref(t), 0, max_degree(&r, t));
    (q, m)
}

/// `poly_linear_constraints(p, d)`: the quotients of the `pi` by `d`, and
/// the constraints for the remainders to vanish.
pub fn poly_linear_constraints(p: &[Poly], d: &Poly) -> (Vec<Poly>, PolyMatrix) {
    if p.is_empty() {
        raise(
            ErrorKind::ValueError,
            "not enough values to unpack (expected 2, got 0)",
        );
    }
    let (q, r): (Vec<Poly>, Vec<Poly>) = p.iter().map(|p| p.div(d, true)).unzip();
    let n = r.iter().filter_map(|r| r.degree(0)).max();
    let m = coefficients(&r, &d.gens, 0, n);
    (q, m)
}

/// `constant_system(A, u, DE)`: a system `B*x == v` over the constants with
/// the constant solutions of `A*x == u`.
pub fn constant_system(
    a: &PolyMatrix,
    u: &PolyMatrix,
    de: &DifferentialExtension,
) -> (PolyMatrix, PolyMatrix) {
    if a.is_empty() {
        return (a.clone(), u.clone());
    }
    let (au, _) = a.row_join(u).rref();
    let last = au.cols - 1;
    let (mut a, mut u) = (au.block(0..au.rows, 0..last), au.col(last));

    let d = |e: &Expr| derivation_basic(e, de);
    let (rows, cols) = (a.rows, a.cols);
    for (j, i) in (0..cols).flat_map(|j| (0..rows).map(move |i| (j, i))) {
        let aij = a.get(i, j).as_expr();
        if !de.T.iter().any(|t| aij.has(t)) {
            continue;
        }
        // This assumes that const(F(t0, ..., tn) == const(K) == F
        let daij = d(&aij);
        let rm1 = a.row(i).applyfunc(|x| ops::div(&d(x), &daij));
        let um1 = ops::div(&d(&u.at(i).as_expr()), &daij);

        let aj = a.col(j);
        a = a.sub(&aj.mul(&rm1));
        u = u.sub(&aj.mul(&PolyMatrix::new(
            1,
            1,
            std::slice::from_ref(&um1),
            &u.gens(),
        )));

        a = a.col_join(&rm1);
        u = u.col_join(&PolyMatrix::new(1, 1, &[um1], &u.gens()));
    }
    (a, u)
}

/// [`constant_system`] of `A*x == 0`: `B`.
fn constants(a: &PolyMatrix, de: &DifferentialExtension) -> PolyMatrix {
    constant_system(a, &PolyMatrix::zeros(a.rows, 1, de.t()), de).0
}

/// `prde_spde(a, b, Q, n, DE)`: `(A, B, Qq, R, n1)`.
pub fn prde_spde(
    a: &Poly,
    b: &Poly,
    q: &[Poly],
    n: &Num,
    de: &DifferentialExtension,
) -> (Poly, Poly, Vec<Poly>, Vec<Poly>, Num) {
    if q.is_empty() {
        raise(
            ErrorKind::ValueError,
            "not enough values to unpack (expected 2, got 0)",
        );
    }
    let (r, z): (Vec<Poly>, Vec<Poly>) = q.iter().map(|q| gcdex_diophantine(b, a, q)).unzip();
    let b = b.add(&derivation(a, de));
    let qq = r
        .iter()
        .zip(&z)
        .map(|(r, z)| z.sub(&derivation(r, de)))
        .collect();
    let da = deg(a, de.t()).unwrap_or_else(|| not_ported("prde_spde with a zero polynomial"));
    (a.clone(), b, qq, r, n.minus(da))
}

// ---------------------------------------------------------------------------
// polynomial solutions

/// `q - derivation(p, DE) - b*p`.
fn rest(q: &Poly, b: &Poly, p: &Poly, de: &DifferentialExtension) -> Poly {
    q.sub(&derivation(p, de)).sub(&b.mul(p))
}

/// The constraints for the `Q` that are left to vanish, and the solutions
/// `Sum(ci*hi)`.
fn direct(q: &[Poly], de: &DifferentialExtension) -> PolyMatrix {
    let t = de.t();
    let m = q.len();
    let a = coefficients(q, std::slice::from_ref(t), 0, max_degree(q, t));
    let a = constants(&a, de);
    let c = PolyMatrix::eye(m, t);
    a.row_join(&PolyMatrix::zeros(a.rows, m, t))
        .col_join(&c.row_join(&c.neg()))
}

/// `Q[i], H[i]` after the term `c*t**n` of the solution for `Q[i]`.
fn take_term(q: &mut Poly, h: &mut Poly, c: &Expr, n: i64, b: &Poly, de: &DifferentialExtension) {
    let t = de.t();
    let term = poly_of(&ops::mul(c, &ops::pow(t, &int(n))), t);
    *h = h.add(&term);
    *q = rest(q, b, &term, de);
}

/// `prde_no_cancel_b_large(b, Q, n, DE)`: `(H, A)`.
pub fn prde_no_cancel_b_large(
    b: &Poly,
    q: &[Poly],
    n: i64,
    de: &DifferentialExtension,
) -> (Vec<Poly>, PolyMatrix) {
    let t = de.t();
    let db = deg(b, t).unwrap_or_else(|| not_ported("prde_no_cancel_b_large: b is zero"));
    let mut q = q.to_vec();
    let mut h = vec![poly_int(0, t); q.len()];
    for k in (0..=n).rev() {
        for (q, h) in q.iter_mut().zip(&mut h) {
            let si = ops::div(&q.nth(&[k + db]), &b.lc());
            take_term(q, h, &si, k, b, de);
        }
    }
    let a = direct(&q, de);
    (h, a)
}

/// `prde_no_cancel_b_small(b, Q, n, DE)`: `(H, A)`.
pub fn prde_no_cancel_b_small(
    b: &Poly,
    q: &[Poly],
    n: i64,
    de: &DifferentialExtension,
) -> (Vec<Poly>, PolyMatrix) {
    let t = de.t();
    let ts = std::slice::from_ref(t);
    let m = q.len();
    let mut q = q.to_vec();
    let mut h = vec![poly_int(0, t); m];
    let dd = deg(de.d(), t).unwrap_or_else(|| not_ported("prde_no_cancel_b_small: D is zero"));
    for k in (1..=n).rev() {
        for (q, h) in q.iter_mut().zip(&mut h) {
            let below = ops::mul(&int(k), &de.d().lc());
            let si = ops::div(&q.nth(&[k + dd - 1]), &below);
            take_term(q, h, &si, k, b, de);
        }
    }

    if let Some(db) = deg(b, t).filter(|n| *n > 0) {
        for (q, h) in q.iter_mut().zip(&mut h) {
            let si = poly_of(&ops::div(&q.nth(&[db]), &b.lc()), t);
            *h = h.add(&si);
            *q = rest(q, b, &si, de);
        }
        let a = direct(&q, de);
        return (h, a);
    }

    // else: b is in k, deg(qi) < deg(Dt)
    let (f, b) = if de.case() == "base" {
        // Dy == 0 for all y in k and b == 0: y = d1*f1 for f1 = 1 and any d1
        // in k, if Sum(ci*qi) == 0.
        let mut row: Vec<Expr> = q.iter().map(Poly::tc).collect();
        row.push(s::zero());
        let b = PolyMatrix::new(1, m + 1, &row, ts);
        (vec![field_poly(&s::one(), t)], b)
    } else {
        let (f, b) = de.decremented(|| {
            let t0 = de.t(); // k = k0(t0)
            let (ba, bd) = frac_in_field(b, t0);
            let q0: Vec<Frac> = q.iter().map(|q| frac_in_field(&q.tc(), t0)).collect();
            param_risch_de(&ba, &bd, &q0, de)
        });
        (constants_in(&f, t), b.set_gens(t))
    };

    // Coefficients of t^j (j > 0) in Sum(ci*qi) must be zero.
    let d = max_degree(&q, t);
    let a = match d {
        Some(d) if d > 0 => constants(&coefficients(&q, ts, 1, Some(d)), de),
        // No constraints on the hj.
        _ => PolyMatrix::new(0, m, &[], ts),
    };

    // Solutions of the original equation are
    //    y = Sum(dj*fj, (j, 1, r) + Sum(ei*hi, (i, 1, m)),
    // where  ei == ci  (i = 1, ..., m),  when
    // A*Matrix([c1, ..., cm]) == 0 and
    // B*Matrix([c1, ..., cm, d1, ..., dr]) == 0
    let r = f.len();
    let i = PolyMatrix::eye(m, t);
    let zeros = |rows, cols| PolyMatrix::zeros(rows, cols, t);
    let a = a.row_join(&zeros(a.rows, r + m));
    let b = b.row_join(&zeros(b.rows, m));
    let c = i.row_join(&zeros(m, r)).row_join(&i.neg());
    ([f, h].concat(), a.col_join(&b).col_join(&c))
}

/// `[Poly(fa.as_expr()/fd.as_expr(), t, field=True) for fa, fd in f]`.
fn constants_in(f: &[Frac], t: &Expr) -> Vec<Poly> {
    f.iter()
        .map(|(fa, fd)| field_poly(&ops::div(&fa.as_expr(), &fd.as_expr()), t))
        .collect()
}

/// `prde_cancel_liouvillian(b, Q, n, DE)`, page 237: `(H, M)`.
pub fn prde_cancel_liouvillian(
    b: &Poly,
    q: &[Poly],
    n: i64,
    de: &DifferentialExtension,
) -> (Vec<Poly>, PolyMatrix) {
    let unbound = || -> ! { raise(ErrorKind::UnboundLocalError, "ba") };
    let t = de.t();
    let primitive = (de.case() == "primitive").then(|| de.decremented(|| frac_in_field(b, de.t())));
    let mut h: Vec<Poly> = Vec::new();
    let mut q = q.to_vec();
    let mut m: Option<PolyMatrix> = None;

    for i in (0..=n).rev() {
        let (ba, bd) = match (de.case(), &primitive) {
            ("exp", _) => de.decremented(|| {
                // (the derivation is that of the level below)
                let u = de.t();
                let eta = ops::div(&derivation(u, de).as_expr(), u);
                let more = must_poly(&ops::mul(&int(i), &eta), &b.gens);
                frac_in_field(&b.add(&more), u)
            }),
            (_, Some(b)) => b.clone(),
            _ => unbound(),
        };
        let (fi, ai) = de.decremented(|| {
            let qy: Vec<Frac> = (q.iter())
                .map(|q| frac_in_field(&q.nth(&[i]), de.t()))
                .collect();
            param_risch_de(&ba, &bd, &qy, de)
        });
        let fi = constants_in(&fi, t);
        let ai = ai.set_gens(t);
        m = Some(match m {
            None => ai,
            Some(m) => ai.col_join(&m.row_join(&PolyMatrix::zeros(m.rows, fi.len(), t))),
        });

        // from eq. on top of p.238 (unnumbered)
        for f in &fi {
            let hji = f.mul(&must_poly(&ops::pow(t, &int(i)), &f.gens));
            // building up Sum(djn*(D(fjn*t^n) - b*fjnt^n))
            q.push(derivation(&hji, de).sub(&b.mul(&hji)).neg());
            h.push(hji);
        }
    }
    let m = m.unwrap_or_else(|| unbound());
    (h, m)
}

/// `[(Matrix([row])*vj)[0] for vj in V]`.
fn combinations(row: &[Poly], v: &[PolyMatrix]) -> Vec<Poly> {
    let row = PolyMatrix::row_of(row);
    v.iter().map(|v| row.mul(v).at(0)).collect()
}

/// The relations `ci == Sum(dj*aji)` joined with `B`, those between the
/// `dj` and the `extra` other coefficients.
fn relations(m: usize, v: &[PolyMatrix], extra: usize, b: &PolyMatrix, t: &Expr) -> PolyMatrix {
    let a = v
        .iter()
        .fold(PolyMatrix::eye(m, t).neg(), |a, v| a.row_join(v));
    let a = a.row_join(&PolyMatrix::zeros(m, extra, t));
    a.col_join(&PolyMatrix::zeros(b.rows, m, t).row_join(b))
}

/// `param_poly_rischDE(a, b, q, n, DE)`: the polynomial solutions of
/// `a*Dp + b*p == Sum(ci*qi)`.
pub fn param_poly_risch_de(
    a: &Poly,
    b: &Poly,
    q: &[Poly],
    n: i64,
    de: &DifferentialExtension,
) -> (Vec<Poly>, PolyMatrix) {
    let t = de.t();
    let ts = std::slice::from_ref(t);
    let m = q.len();
    if n < 0 {
        // Only the trivial zero solution is possible.
        // Find relations between the qi.
        let Some(d) = max_degree(q, t) else {
            return (vec![], PolyMatrix::zeros(1, m, t)); // No constraints.
        };
        return (vec![], constants(&coefficients(q, ts, 0, Some(d)), de));
    }

    if a.rep.is_ground() {
        // Normalization: a = 1.
        let lc = a.lc();
        let normal = |p: &Poly| {
            let p = p.to_field();
            p.per(p.rep.exquo_ground(&convert_expr(p.dom(), &lc)))
        };
        let b = normal(b);
        let q: Vec<Poly> = q.iter().map(normal).collect();
        return match poly_rde_kind(&b, &Num::Int(n), de) {
            Kind::Large => prde_no_cancel_b_large(&b, &q, n, de),
            Kind::Small => prde_no_cancel_b_small(&b, &q, n, de),
            Kind::Equal => not_implemented("prde_no_cancel_b_equal() is not yet implemented."),
            Kind::Cancellation if matches!(de.case(), "primitive" | "exp") => {
                prde_cancel_liouvillian(&b, &q, n, de)
            }
            Kind::Cancellation => {
                not_implemented("non-linear and hypertangent cases have not yet been implemented")
            }
        };
    }

    // else: deg(a) > 0

    // Iterate SPDE as long as possible cumulating coefficient
    // and terms for the recovery of original solutions.
    let constant = |c| a.per(a.rep.ground_new(c));
    let mut alpha = constant(a.dom().one());
    let mut beta = vec![constant(a.dom().zero()); m];
    let (mut a, mut b, mut q, mut n) = (a.clone(), b.clone(), q.to_vec(), n);
    let d = loop {
        // (a, b relatively prime)
        let (a1, b1, q1, r, n1) = prde_spde(&a, &b, &q, &Num::Int(n), de);
        (a, b, q, n) = (a1, b1, q1, small(&n1.expr()));
        for (beta, r) in beta.iter_mut().zip(&r) {
            *beta = beta.add(&alpha.mul(r));
        }
        alpha = alpha.mul(&a);
        // Solutions p of a*Dp + b*p = Sum(ci*qi) correspond to
        // solutions alpha*p + Sum(ci*betai) of the initial equation.
        let d = a.gcd(&b);
        if !d.rep.is_ground() || n < 0 {
            break d;
        }
    };

    // a*Dp + b*p = Sum(ci*qi) may have a polynomial solution
    // only if the sum is divisible by d.
    let (qq, mm) = poly_linear_constraints(&q, &d);
    let v = constants(&mm, de).nullspace();
    // Sum(ci*qi) is divisible by d if and only if ci = Sum(dj*aji)
    // (i = 1, ..., m) for some d1, ..., du in Const(k), vj = (aj1, ..., ajm).
    // In that case, solutions of
    //     a*Dp + b*p = Sum(ci*qi) = Sum(dj*Sum(aji*qi))
    // are the same as those of
    //     (a/d)*Dp + (b/d)*p = Sum(dj*rj)
    // where rj = Sum(aji*qqi).
    if v.is_empty() {
        // No non-trivial solution.
        return (vec![], PolyMatrix::eye(m, t));
    }
    let r = combinations(&qq, &v);
    // Solutions of (a/d)*Dp + (b/d)*p = Sum(dj*rj) correspond to
    // solutions alpha*p + Sum(Sum(dj*aji)*betai) of the initial
    // equation. These are equal to alpha*p + Sum(dj*fj) where
    // fj = Sum(aji*betai).
    let mut h = combinations(&beta, &v);

    // Solve the reduced equation recursively.
    let (g, b) = param_poly_risch_de(&a.quo(&d, true), &b.quo(&d, true), &r, n, de);
    h.extend(g.iter().map(|gk| alpha.mul(gk)));
    let a = relations(m, &v, g.len(), &b, t);
    (h, a)
}

/// `param_rischDE(fa, fd, G, DE)`: the solutions of `Dy + f*y ==
/// Sum(ci*Gi)` in `k(t)`.
pub fn param_risch_de(
    fa: &Poly,
    fd: &Poly,
    g: &[Frac],
    de: &DifferentialExtension,
) -> (Vec<Frac>, PolyMatrix) {
    let t = de.t();
    let ts = std::slice::from_ref(t);
    let m = g.len();
    let (q, (fa, fd)) = weak_normalizer(fa, fd, de, None);
    // Solutions of the weakly normalized equation Dz + f*z = q*Sum(ci*Gi)
    // correspond to solutions y = z/q of the original equation.
    let g: Vec<Frac> = (g.iter())
        .map(|(ga, gd)| q.mul(ga).cancel_include(gd))
        .collect();

    let (a, (ba, bd), g, hn) = prde_normal_denom(&fa, &fd, &g, de);
    // Solutions q in k<t> of  a*Dq + b*q = Sum(ci*Gi) correspond
    // to solutions z = q/hn of the weakly normalized equation.
    let (a, b, g, hs) = prde_special_denom(&a, &ba, &bd, &g, de, None);
    // Solutions p in k[t] of  A*Dp + B*p = Sum(ci*Gi) correspond
    // to solutions q = p/hs of the previous equation.
    let gamma = q.mul(&hn).mul(&hs);

    let d = a.gcd(&b);
    let (a, b) = (a.quo(&d, true), b.quo(&d, true));
    let g: Vec<Frac> = (g.iter())
        .map(|(ga, gd)| ga.cancel_include(&gd.mul(&d)))
        .collect();

    // a*Dp + b*p = Sum(ci*gi)  may have a polynomial solution
    // only if the sum is in k[t].
    let (q, mm) = prde_linear_constraints(&g, de);
    let v = constants(&mm, de).nullspace();
    // Sum(ci*gi) is in k[t] if and only is ci = Sum(dj*aji)
    // (i = 1, ..., m) for some d1, ..., du in Const(k).
    // In that case,
    //     Sum(ci*gi) = Sum(ci*qi) = Sum(dj*Sum(aji*qi)) = Sum(dj*rj)
    // where rj = Sum(aji*qi) (j = 1, ..., u) in k[t].
    if v.is_empty() {
        // No non-trivial solution
        return (vec![], PolyMatrix::eye(m, t));
    }
    let r = combinations(&q, &v);

    // Solutions of a*Dp + b*p = Sum(dj*rj) correspond to solutions
    // y = p/gamma of the initial equation with ci = Sum(dj*aji).
    let n = match catch_any(&[ErrorKind::NotImplementedError], || {
        bound_degree(&a, &b, &r, de, None)
    }) {
        Ok(n) => small(&n.expr()),
        Err(_) => 5, // A temporary bound
    };
    let (h, b) = param_poly_risch_de(&a, &b, &r, n, de);

    // The solutions of the original equation for ci = Sum(dj*aji)
    // (i = 1, ..., m) are then y = Sum(ek*hk, (k, 1, v))/gamma.
    let a = relations(m, &v, h.len(), &b, t);

    // Eliminate d1, ..., du.
    let w = a.nullspace();
    let nh = h.len();
    let mut items: Vec<Expr> = Vec::new();
    for wl in &w {
        let wl: Vec<Expr> = wl.flat().iter().map(Poly::expr).collect();
        items.extend_from_slice(&wl[..m]);
        // wl[-v:], which is all of it for v = 0
        items.extend_from_slice(&wl[if nh == 0 { 0 } else { wl.len() - nh }..]);
    }
    let relations = PolyMatrix::new(w.len(), m + nh, &items, ts);

    // the linear relations between c1, ..., cm, e1, ..., ev
    let n = relations.nullspace();
    let rows: Vec<Expr> = (n.iter())
        .flat_map(|ni| ni.flat().iter().map(Poly::expr).collect::<Vec<_>>())
        .collect();
    let cols = if n.is_empty() { 0 } else { m + nh };
    let c = PolyMatrix::new(n.len(), cols, &rows, ts);
    (h.iter().map(|hk| hk.cancel_include(&gamma)).collect(), c)
}

// ---------------------------------------------------------------------------
// limited integration

/// `limited_integrate_reduce(fa, fd, G, DE)`: `(a, b, h, N, g, V)`.
#[allow(clippy::type_complexity)]
pub fn limited_integrate_reduce(
    fa: &Poly,
    fd: &Poly,
    g: &[Frac],
    de: &DifferentialExtension,
) -> (Poly, Poly, Poly, i64, Frac, Vec<Frac>) {
    let t = de.t();
    let (dn, ds) = splitfactor(fd, de);
    let (en, es): (Vec<Poly>, Vec<Poly>) = g.iter().map(|(_, gd)| splitfactor(gd, de)).unzip();
    if en.is_empty() {
        raise(
            ErrorKind::ValueError,
            "not enough values to unpack (expected 2, got 0)",
        );
    }
    let c = lcm_all(&dn, &en); // lcm(dn, en1, ..., enm)
    let hn = c.gcd(&diff(&c, t));
    if !matches!(de.case(), "base" | "primitive" | "exp" | "tan") {
        not_implemented("limited_integrate_reduce");
    }
    // the cases where S1irr = Sirr
    let hs = lcm_all(&ds, &es); // lcm(ds, es1, ..., esm)
    let a = hn.mul(&hs);
    let b = derivation(&hn, de)
        .neg()
        .sub(&hn.mul(&derivation(&hs, de)).quo(&hs, true));
    // (None is oo)
    let mu = std::iter::once(order_at_oo(fa, fd, t))
        .chain(g.iter().map(|(ga, gd)| order_at_oo(ga, gd, t)))
        .flatten()
        .min();
    let degree = |p: &Poly| deg(p, t).unwrap_or_else(|| not_ported("a zero denominator"));
    let more = mu.map_or(0, |mu| (1 - degree(de.d()) - mu).max(0));
    let n = degree(&hn) + degree(&hs) + more;

    let v = g
        .iter()
        .map(|(ga, gd)| a.neg().mul(&hn).mul(ga).cancel_include(gd))
        .collect();
    let f = a.mul(&hn).mul(fa).cancel_include(fd);
    (a.clone(), b, a, n, f, v)
}

/// `p*Poly(1/d.LC(), t), d.monic()`.
fn monic(p: &Poly, d: &Poly, t: &Expr) -> Frac {
    let inverse = ops::div(&s::one(), &d.lc());
    (p.mul(&poly_of(&inverse, t)), d.monic(true))
}

/// `limited_integrate(fa, fd, G, DE)`: `v` and the `ci` of `f == Dv +
/// Sum(ci*wi)`.
pub fn limited_integrate(
    fa: &Poly,
    fd: &Poly,
    g: &[Frac],
    de: &DifferentialExtension,
) -> Option<(Frac, Vec<Poly>)> {
    let t = de.t();
    // interpreting limited integration problem as a
    // parametric Risch DE problem
    let mut all = vec![monic(fa, fd, t)];
    all.extend_from_slice(g);
    let (h, a) = param_risch_de(&poly_int(0, t), &poly_int(1, t), &all, de);
    // we can take any vector from V, we take V[0]
    let v = (a.nullspace().into_iter()).find(|v| !is_zero(&v.at(0)))?;
    let v = v.truediv(&v.at(0).neg().as_expr());
    // v = [-1, c1, ..., cm, d1, ..., dr]
    let r = h.len();
    let m = v.len() - r - 1;
    let c = (1..=m).map(|k| v.at(k)).collect();
    if r == 0 {
        // -sum([]) is an int
        raise(
            ErrorKind::AttributeError,
            "'int' object has no attribute 'as_numer_denom'",
        );
    }
    let mut y = s::zero();
    for (i, (ha, hd)) in h.iter().enumerate() {
        let term = v.at(m + 1 + i).mul(&poly_in(&ha.as_expr(), &v.gens()));
        y = ops::add(&y, &ops::div(&term.as_expr(), &hd.as_expr()));
    }
    let (num, den) = ops::neg(&y).as_numer_denom();
    Some((monic(&poly_of(&num, t), &poly_of(&den, t), t), c))
}

// ---------------------------------------------------------------------------
// logarithmic derivatives

/// `s[c1]` for `s = solve([pi - c1*qi, ...], c1)`, if it is rational.
fn solve_ratio(eqs: &[(Expr, Expr)]) -> Option<Expr> {
    let all: Vec<Expr> = eqs
        .iter()
        .flat_map(|(p, q)| [p.clone(), q.clone()])
        .collect();
    if all.is_empty() {
        return None;
    }
    let opt = Options {
        field: Some(true),
        extension: Some(Extension::True),
        ..Options::default()
    };
    let (k, v) = construct_domain(&all, &opt);
    let pairs = || v.chunks(2).map(|c| (&c[0], &c[1]));
    let (p, q) = pairs().find(|(_, q)| q.truthy())?;
    if !k.is_exact() {
        not_ported("solve: a linear system with floating point numbers");
    }
    let c = k.truediv(p, q);
    let solved = pairs().all(|(p, q)| !k.sub(p, &k.mul(&c, q)).truthy());
    let c = crate::polys::domains::to_sympy(&k, &c);
    if k.is_ex() && !(solved && c.is_Rational()) {
        // (EX does not know all of its zeros)
        not_ported("solve: a linear system with coefficients in EX");
    }
    (solved && c.is_Rational()).then_some(c)
}

/// `(n, m, v)` with `n*f == Dv/v + m*Dtheta/theta`.
pub type LogDeriv = (Expr, Expr, Expr);

/// `parametric_log_deriv_heu(fa, fd, wa, wd, DE)`: a heuristic; `None` if
/// there is no solution.
pub fn parametric_log_deriv_heu(
    fa: &Poly,
    fd: &Poly,
    wa: &Poly,
    wd: &Poly,
    de: &DifferentialExtension,
) -> Option<LogDeriv> {
    let t = de.t();
    let ts = std::slice::from_ref(t);
    let (p, _) = fa.div(fd, true);
    let (q, _) = wa.div(wd, true);
    let dt = derivation(t, de);
    let b = deg(&dt, t).map_or(0, |d| (d - 1).max(0));

    // N*f - M*w for c = M/N, if that is the logarithmic derivative of a
    // k(t)-radical
    let finish = |c: Expr, gens: &[Expr]| {
        let (m, n) = c.as_numer_denom();
        let top = must_poly(&n, gens)
            .mul(fa)
            .mul(wd)
            .sub(&must_poly(&m, gens).mul(wa).mul(fd));
        let (q, v) = is_log_deriv_k_t_radical_in_field(&top, &fd.mul(wd), de, None, None)?;
        if q.is_zero() == Some(true) || v.is_zero() == Some(true) {
            return None;
        }
        Some((ops::mul(&q, &n), ops::mul(&q, &m), v))
    };
    let system = |p: &Poly, q: &Poly, degrees: std::ops::Range<i64>| {
        let eqs: Vec<(Expr, Expr)> = degrees.map(|i| (p.nth(&[i]), q.nth(&[i]))).collect();
        solve_ratio(&eqs)
    };

    if let Some(dq) = deg(&q, t).filter(|d| *d > b) {
        let c = deg(&p, t).map_or(dq, |dp| dp.max(dq));
        // (no solution: deg(q) > B, no solution for c)
        return finish(system(&p, &q, b + 1..c + 1)?, &q.gens);
    }
    if deg(&p, t).is_some_and(|d| d > b) {
        return None;
    }

    let c = lcm_expr(&lead(fd, t), &lead(wd, t));
    let l = fd.monic(true).lcm(&wd.monic(true)).mul(&poly_of(&c, t));
    let (ln, ls) = splitfactor(&l, de);
    let z = ls.mul(&ln.gcd(&diff(&ln, t)));

    let (_, r1) = fa.mul(&l.quo(fd, true)).div(&z, true); // (l*f).div(z)
    let (_, r2) = wa.mul(&l.quo(wd, true)).div(&z, true); // (l*w).div(z)
    let dz = deg(&z, t).unwrap_or_else(|| not_ported("parametric_log_deriv: z is zero"));
    // (no solution: deg(q) <= B, no solution for c)
    finish(system(&r1, &r2, 0..dz)?, ts)
}

/// `parametric_log_deriv(fa, fd, wa, wd, DE)`.
pub fn parametric_log_deriv(
    fa: &Poly,
    fd: &Poly,
    wa: &Poly,
    wd: &Poly,
    de: &DifferentialExtension,
) -> Option<LogDeriv> {
    parametric_log_deriv_heu(fa, fd, wa, wd, de)
}

/// The arguments of the monomials with these indices.
fn extargs(de: &DifferentialExtension, of: &[usize]) -> Vec<Expr> {
    let Some(all) = &de.extargs else {
        raise(
            ErrorKind::TypeError,
            "'NoneType' object is not subscriptable",
        );
    };
    let one = |i: &usize| match all.get(*i) {
        Some(Some(e)) => e.clone(),
        Some(None) => not_ported("a monomial without an argument"),
        None => raise(ErrorKind::IndexError, "list index out of range"),
    };
    of.iter().map(one).collect()
}

/// The rational coefficients of `Df/f` as a sum of the `Dt_i/t_i` of the
/// exponentials and the `Dt_i` of the logarithms, with the indices of both.
fn structure(
    dfa: &Poly,
    dfd: &Poly,
    de: &DifferentialExtension,
) -> Option<(Vec<Expr>, Vec<usize>, Vec<usize>)> {
    let exts = de.exts.as_ref().map(Vec::len);
    let exts = exts.unwrap_or_else(|| {
        raise(
            ErrorKind::TypeError,
            "object of type 'NoneType' has no len()",
        )
    });
    // Our assumption here is that each monomial is recursively transcendental
    if exts != de.D.len() {
        not_implemented("Nonelementary extensions not supported in the structure theorems.");
    }
    let (exps, logs) = (de.indices("exp"), de.indices("log"));
    let e_part = exps
        .iter()
        .map(|i| de.D[*i].quo(&poly_of(&de.T[*i], &de.T[*i]), true).as_expr());
    let l_part = logs.iter().map(|i| de.D[*i].as_expr());
    let row: Vec<Expr> = e_part.chain(l_part).collect();

    // The expression dfa/dfd might not be polynomial in any of its symbols so we
    // use a Dummy as the generator for PolyMatrix.
    let dum = [dummy(None, &[])];
    let lhs = PolyMatrix::new(1, row.len(), &row, &dum);
    let rhs = ops::div(&dfa.as_expr(), &dfd.as_expr());
    let rhs = PolyMatrix::new(1, 1, &[rhs], &dum);
    let (a, u) = constant_system(&lhs, &rhs, de);
    let u = u.to_exprs();
    let constant = |e: &Expr| derivation_basic(e, de).is_zero() == Some(true);
    if a.is_empty() || !u.iter().all(constant) {
        // the elements of u are not all constant
        return None;
    }
    if !u.iter().all(Expr::is_Rational) {
        not_implemented("Cannot work with non-rational coefficients in this case.");
    }
    Some((u, exps, logs))
}

fn variables(de: &DifferentialExtension, of: &[usize]) -> Vec<Expr> {
    of.iter().map(|i| de.T[*i].clone()).collect()
}

/// `Mul(*([Pow(coeff, j)] + [Pow(b, e*j) for b, e in terms]))` for the
/// square-free factors of `p`.
fn sqf_power(p: &Expr, j: &Expr) -> Expr {
    let f = generic_factor_list(p, &Options::default(), Method::Sqf);
    let mut factors = vec![ops::pow(&f.coeff, j)];
    for (b, e) in &f.numer {
        factors.push(ops::pow(&b.as_expr(), &ops::mul(&e.value, j)));
    }
    mul(factors)
}

/// `is_deriv_k(fa, fd, DE)`: `(ans, u, const)` with `Df/f == Du`, `u` the
/// sum of the products of the pairs `ans`, and `log(const) + f == u`.
#[allow(clippy::type_complexity)]
pub fn is_deriv_k(
    fa: &Poly,
    fd: &Poly,
    de: &DifferentialExtension,
) -> Option<(Vec<(Expr, Expr)>, Expr, Expr)> {
    // Compute Df/f
    let top = fd
        .mul(&derivation(fa, de))
        .sub(&fa.mul(&derivation(fd, de)));
    let (dfa, dfd) = top.cancel_include(&fd.mul(fa));
    let (u, exps, logs) = structure(&dfa, &dfd, de)?;

    let terms = [extargs(de, &exps), variables(de, &logs)].concat();
    let ans: Vec<(Expr, Expr)> = terms.into_iter().zip(u.iter().cloned()).collect();
    let result = add(ans.iter().map(|(i, j)| ops::mul(i, j)).collect::<Vec<_>>());
    let argterms = [variables(de, &exps), extargs(de, &logs)].concat();
    let (mut l, mut ld) = (Vec::new(), Vec::new());
    for (i, j) in argterms.iter().zip(&u) {
        // We need to get around things like sqrt(x**2) != x
        // and also sqrt(x**2 + 2*x + 1) != x + 1
        // Issue 10798: i need not be a polynomial
        let (i, d) = i.as_numer_denom();
        l.push(sqf_power(&i, j));
        ld.push(sqf_power(&d, j));
    }
    let f = ops::div(&fa.as_expr(), &fd.as_expr());
    let constant = cancel(&ops::mul(&ops::div(&f, &mul(l)), &mul(ld)));
    Some((ans, result, constant))
}

/// `reduce(ilcm, [i.as_numer_denom()[1] for i in v], first)`.
fn common_multiple<'a>(first: &Int, v: impl IntoIterator<Item = &'a Expr>) -> Int {
    v.into_iter().fold(first.clone(), |n, e| {
        let q = e.as_rational().expect("a rational number");
        n.lcm(q.denom())
    })
}

/// `is_log_deriv_k_t_radical(fa, fd, DE, Df)`: `(ans, u, n, const)` with
/// `n*Df == Du/u`, `u` the product of the powers `ans`, and `exp(const)*f
/// == u`.
#[allow(clippy::type_complexity)]
pub fn is_log_deriv_k_t_radical(
    fa: &Poly,
    fd: &Poly,
    de: &DifferentialExtension,
    df: bool,
) -> Option<(Vec<(Expr, Expr)>, Expr, Expr, Expr)> {
    let (dfa, dfd) = if df {
        fd.mul(&derivation(fa, de))
            .sub(&fa.mul(&derivation(fd, de)))
            .cancel_include(&fd.pow(2))
    } else {
        (fa.clone(), fd.clone())
    };
    let (u, exps, logs) = structure(&dfa, &dfd, de)?;

    let n = Expr::integer(common_multiple(&Int::from(1), &u));
    let u: Vec<Expr> = u.iter().map(|i| ops::mul(i, &n)).collect();
    let terms = [variables(de, &exps), extargs(de, &logs)].concat();
    let ans: Vec<(Expr, Expr)> = terms.into_iter().zip(u.iter().cloned()).collect();
    let result = mul(ans.iter().map(|(i, j)| ops::pow(i, j)).collect::<Vec<_>>());

    // exp(f) will be the same as result up to a multiplicative
    // constant.  We now find the log of that constant.
    let argterms = [extargs(de, &exps), variables(de, &logs)].concat();
    let sum = add((argterms.iter().zip(&u))
        .map(|(i, j)| ops::mul(i, &ops::div(j, &n)))
        .collect::<Vec<_>>());
    let f = ops::div(&fa.as_expr(), &fd.as_expr());
    let constant = cancel(&ops::sub(&f, &sum));
    Some((ans, result, n, constant))
}

/// `is_log_deriv_k_t_radical_in_field(fa, fd, DE, case, z)`: `(n, u)` with
/// `n*f == Du/u`.
pub fn is_log_deriv_k_t_radical_in_field(
    fa: &Poly,
    fd: &Poly,
    de: &DifferentialExtension,
    case: Option<&str>,
    z: Option<&Expr>,
) -> Option<(Expr, Expr)> {
    let t = de.t();
    let ts = std::slice::from_ref(t);
    let (fa, fd) = fa.cancel_include(fd);
    splitfactor(&fd, de); // f must be simple

    let z = &z.map_or_else(|| dummy(Some("z"), &[]), Expr::clone);
    let (h, b) = residue_reduce(&fa, &fd, de, Some(z), true);
    if !b {
        return None;
    }
    let roots: Vec<(Vec<Expr>, bool)> = h.iter().map(|(i, _)| rational_roots(i)).collect();
    if !roots.iter().all(|(_, all)| *all) {
        // If f is the logarithmic derivative of a k(t)-radical, then all the
        // roots of the resultant must be rational numbers.
        return None;
    }
    // [(a, i), ...], where i*log(a) is a term in the log-part of the integral
    // of f
    let residueterms: Vec<(Expr, Expr)> = (h.iter().zip(&roots))
        .flat_map(|((_, a), (roots, _))| {
            let a = a.expr();
            roots.iter().map(move |i| (a.subs(z, i), i.clone()))
        })
        .collect();

    let f = ops::div(&fa.as_expr(), &fd.as_expr());
    let p = cancel(&ops::sub(&f, &residue_reduce_derivation(&h, de, z)));
    // f - Dg will be in k[t] if f is the logarithmic derivative of a k(t)-radical
    let p = as_poly(&p, ts)?;
    if deg(&p, t) >= Some(deg(de.d(), t).map_or(1, |d| d.max(1))) {
        return None;
    }

    let (n, u) = match case.unwrap_or(de.case()) {
        "exp" => {
            let w = derivation(t, de).cancel_include(&poly_of(t, t));
            let (n, e, u) = de.decremented(|| {
                let below = de.t();
                let (pa, pd) = frac_in_cancel(&p, below);
                let (wa, wd) = frac_in(&w, below);
                parametric_log_deriv(&pa, &pd, &wa, &wd, de)
            })?;
            (n, ops::mul(&u, &ops::pow(t, &e)))
        }
        "primitive" => de.decremented(|| {
            let (pa, pd) = frac_in(&p, de.t());
            is_log_deriv_k_t_radical_in_field(&pa, &pd, de, None, None)
        })?,
        "base" => {
            // TODO: we can use more efficient residue reduction from ratint()
            if !fd.rep.is_sqf() || fa.degree(0) >= fd.degree(0) {
                // f is the logarithmic derivative in the base case if and only if
                // f = fa/fd, fd is square-free, deg(fa) < deg(fd), and
                // gcd(fa, fd) == 1.  The last condition is handled by cancel() above.
                return None;
            }
            // Note: if residueterms = [], returns (1, 1)
            // f had better be 0 in that case.
            let n = common_multiple(&Int::from(1), residueterms.iter().map(|(_, i)| i));
            let n = Expr::integer(n);
            return Some((n.clone(), powers(&residueterms, &n)));
        }
        "tan" => not_implemented(
            "The hypertangent case is not yet implemented for \
             is_log_deriv_k_t_radical_in_field()",
        ),
        c @ ("other_linear" | "other_nonlinear") => raise(
            ErrorKind::ValueError,
            format!("The {c} case is not supported in this function."),
        ),
        c => raise(
            ErrorKind::ValueError,
            format!("case must be one of {{'primitive', 'exp', 'tan', 'base', 'auto'}}, not {c}"),
        ),
    };

    let common = common_multiple(&Int::from(1), residueterms.iter().map(|(_, i)| i));
    let denom = n
        .as_int()
        .unwrap_or_else(|| not_ported("ilcm of this object"));
    let common = Expr::integer(common.lcm(denom));
    let m = ops::div(&common, &n);
    let u = ops::mul(&ops::pow(&u, &m), &powers(&residueterms, &common));
    Some((common, cancel(&u)))
}

/// `Mul(*[Pow(i, j*n) for i, j in terms])`.
fn powers(terms: &[(Expr, Expr)], n: &Expr) -> Expr {
    mul(terms
        .iter()
        .map(|(i, j)| ops::pow(i, &ops::mul(j, n)))
        .collect::<Vec<_>>())
}
