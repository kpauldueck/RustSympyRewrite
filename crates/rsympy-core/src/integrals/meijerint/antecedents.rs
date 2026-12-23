//! The conditions under which the integration theorems hold:
//! `_check_antecedents_1`, `_check_antecedents` and
//! `_check_antecedents_inversion`.
//!
//! Python's comparisons with an int on the left (`1 <= n`) are calls of the
//! reflected method, and written so here.

use super::condsimp::{boolean, eval_cond, is_false};
use super::gfun::{G, meijerg, sum};
use super::helpers::{flip_g, get_coeff_exp};
use crate::error::{ErrorKind, catch_kind};
use crate::expr::Expr;
use crate::functions::complexes::{unbranched_argument, unpolarify};
use crate::functions::piecewise::piecewise;
use crate::functions::{abs, arg, ceiling, cos, exp, im, re, sign, sin};
use crate::logic::boolalg::{and, not, or};
use crate::numbers::s;
use crate::ops::{self, ge, gt, le, lt};
use crate::relational::{equality as eq, unequality as ne};

fn int(n: i64) -> Expr {
    Expr::integer(n)
}

fn yes(b: Option<bool>) -> bool {
    b == Some(true)
}

/// `x.is_positive is True`, as an argument of And.
fn positive(x: &Expr) -> Expr {
    boolean(yes(x.is_positive()))
}

/// `x.is_negative is True`, as an argument of And.
fn negative(x: &Expr) -> Expr {
    boolean(yes(x.is_negative()))
}

/// `I*pi`.
fn i_pi() -> Expr {
    s::imaginary_unit() * s::pi()
}

/// `And(*parts)` of several lists.
fn and_all(parts: &[&[Expr]]) -> Expr {
    and(parts.concat())
}

/// `Abs(unbranched_argument(x))`.
fn abs_arg(x: &Expr) -> Expr {
    abs(&unbranched_argument(x))
}

/// `_check_antecedents_1(g, x, helper)`: a condition under which the mellin
/// transform of g exists. Any power of x has already been absorbed into the
/// G function, so this is just `Integral(g, (x, 0, oo))`.
///
/// See [L, section 5.6.1]. (Note that s=1.)
///
/// If `helper` is true, only check if the MT exists at infinity, i.e. if
/// `Integral(g, (x, 1, oo))` exists.
pub fn check_antecedents_1(g: &Expr, x: &Expr, helper: bool) -> Expr {
    let g = G::of(g);
    let pi = s::pi();
    let (zero, one) = (s::zero(), s::one());
    let delta = g.delta();
    let (eta, _) = get_coeff_exp(&g.argument, x);
    let [m, n, p, q] = g.orders();

    if gt(&p, &q).truthy() {
        let tr = |l: &[Expr]| l.iter().map(|x| s::one() - x).collect();
        let flipped = meijerg(tr(&g.bm), tr(&g.bother), tr(&g.an), tr(&g.aother), x / &eta);
        // (without helper)
        return check_antecedents_1(&flipped, x, false);
    }

    let b_cond = |b: &Expr| lt(&-re(b), &one);
    let a_cond = |a: &Expr| gt(&(s::one() - re(a)), &one);
    let mut tmp: Vec<Expr> = g.bm.iter().map(b_cond).collect();
    tmp.extend(g.an.iter().map(a_cond));
    let cond_3 = and(tmp);
    // (cond_3_star only goes into debugging output)

    let cond_4 = gt(&(-re(&g.nu()) + (&q + 1 - &p) / 2), &(&q - &p));

    let mut conds = Vec::new();
    let arg_eta = abs_arg(&eta);
    let small_arg = lt(&arg_eta, &(&delta * &pi));
    let extra = |e: Vec<Expr>| if helper { vec![] } else { e };

    // case 1
    let tmp1 = vec![ge(&n, &one), lt(&p, &q), ge(&m, &one)];
    let tmp2 = vec![
        ge(&p, &one),
        ge(&m, &one),
        eq(&q, &(&p + 1)),
        not(&and(vec![eq(&n, &zero), eq(&m, &(&p + 1))])),
    ];
    let mut tmp3 = vec![ge(&p, &one), eq(&q, &p)];
    let turns = (ceiling(&(&delta / 2)) + 1).p().as_i64();
    for k in 0..turns.expect("half the number of parameters") {
        tmp3.push(ne(&arg_eta, &((&delta - 2 * k) * &pi)));
    }
    let tmp = [gt(&delta, &zero), small_arg.clone()];
    let extra1 = extra(vec![ne(&eta, &zero), cond_3.clone()]);
    for t in [tmp1, tmp2, tmp3] {
        conds.push(and_all(&[&t, &tmp, &extra1]));
    }

    // case 2
    conds.push(and_all(&[
        &[
            eq(&n, &zero),
            le(&(&p + 1), &m),
            le(&m, &q),
            small_arg.clone(),
        ],
        &extra(vec![cond_3.clone()]),
    ]));

    // case 3
    let extra3 = extra(vec![cond_3.clone(), cond_4]);
    conds.push(and_all(&[
        &[
            lt(&p, &q),
            ge(&m, &one),
            gt(&delta, &zero),
            eq(&arg_eta, &(&delta * &pi)),
        ],
        &extra3,
    ]));
    conds.push(and_all(&[
        &[le(&p, &(&q - 2)), eq(&delta, &zero), eq(&arg_eta, &zero)],
        &extra3,
    ]));

    // TODO altered cases 4-7

    // extra case from wofram functions site:
    // (reproduced verbatim from Prudnikov, section 2.24.2)
    // https://functions.wolfram.com/HypergeometricFunctions/MeijerG/21/02/01/
    let mut case_extra = vec![
        eq(&p, &q),
        eq(&delta, &zero),
        eq(&unbranched_argument(&eta), &zero),
        ne(&eta, &zero),
    ];
    if !helper {
        case_extra.push(cond_3.clone());
    }
    let diffs: Vec<Expr> = g.ap().iter().zip(&g.bq()).map(|(a, b)| b - a).collect();
    case_extra.push(lt(&re(&sum(&diffs)), &zero));
    conds.push(and(case_extra));

    let mut case_extra_2 = vec![and(vec![gt(&delta, &zero), small_arg])];
    if !helper {
        case_extra_2.push(cond_3);
    }
    conds.push(and(case_extra_2));

    // TODO This leaves only one case from the three listed by Prudnikov.
    //      Investigate if these indeed cover everything; if so, remove the rest.

    or(conds)
}

/// `_check_antecedents(g1, g2, x)`: a condition under which the integral
/// theorem applies.
///
/// The conditions are found in [P], Section 2.24.1. They are also
/// reproduced (verbatim!) at
/// <https://functions.wolfram.com/HypergeometricFunctions/MeijerG/21/02/03/>.
/// Note: k=l=r=alpha=1
#[allow(clippy::too_many_lines)]
pub fn check_antecedents(g1_: &Expr, g2_: &Expr, x: &Expr) -> Expr {
    let (g1, g2) = (G::of(g1_), G::of(g2_));
    let pi = s::pi();
    let (zero, one) = (s::zero(), s::one());
    let half3 = Expr::rational(-3, 2);
    let (sigma, _) = get_coeff_exp(&g1.argument, x);
    let (omega, _) = get_coeff_exp(&g2.argument, x);
    let [s, t, u, v] = g1.orders();
    let [m, n, p, q] = g2.orders();
    let bstar = &s + &t - (&u + &v) / 2;
    let cstar = &m + &n - (&p + &q) / 2;
    let rho = g1.nu() + (&u - &v) / 2 + 1;
    let mu = g2.nu() + (&p - &q) / 2 + 1;
    let phi = &q - &p - (&v - &u);
    let eta = int(1) - (&v - &u) - &mu - &rho;
    let arg_omega = abs_arg(&omega);
    let arg_sigma = abs_arg(&sigma);
    let psi = (&pi * (&q - &m - &n) + &arg_omega) / (&q - &p);
    let theta = (&pi * (&v - &s - &t) + &arg_sigma) / (&v - &u);

    let c1 = boolean([&g1, &g2].iter().all(|g| {
        g.an.iter().all(|i| {
            g.bm.iter().all(|j| {
                let diff = i - j;
                !(yes(diff.is_integer()) && yes(diff.is_positive()))
            })
        })
    }));
    // for i in l1 for j in l2
    let pairs = |l1: &[Expr], l2: &[Expr], f: &dyn Fn(Expr) -> Expr| -> Expr {
        let out = l1
            .iter()
            .flat_map(|i| l2.iter().map(move |j| f(re(&(i + 1 + j)))));
        and(out.collect())
    };
    let c2 = pairs(&g1.bm, &g2.bm, &|e| gt(&e, &zero));
    let c3 = pairs(&g1.an, &g2.an, &|e| lt(&e, &int(2)));
    // (a - b)*re(1 + i [- 1]) - re(c) > -3/2
    let each = |l: &[Expr], factor: &Expr, one_less: bool, c: &Expr| -> Expr {
        let out = l.iter().map(|i| {
            let i1 = if one_less { i + 1 - 1 } else { i + 1 };
            gt(&(factor * re(&i1) - re(c)), &half3)
        });
        and(out.collect())
    };
    let (pq, uv) = (&p - &q, &u - &v);
    let c4 = each(&g1.an, &pq, true, &mu);
    let c5 = each(&g1.bm, &pq, false, &mu);
    let c6 = each(&g2.an, &uv, true, &rho);
    let c7 = each(&g2.bm, &uv, false, &rho);
    let inner = re(&((&rho - 1) * (&q - &p) + (&v - &u) * (&q - &p) + (&mu - 1) * (&v - &u)));
    let c8 = gt(&(abs(&phi) + int(2) * &inner), &zero);
    let c9 = gt(&(abs(&phi) - int(2) * &inner), &zero);
    let c10 = lt(&arg_sigma, &(&bstar * &pi));
    let c11 = eq(&arg_sigma, &(&bstar * &pi));
    let c12 = lt(&arg_omega, &(&cstar * &pi));
    let c13 = eq(&arg_omega, &(&cstar * &pi));

    // The following condition is *not* implemented as stated on the wolfram
    // function site. In the book of Prudnikov there is an additional part
    // (the And involving re()). See SymPy's comments.
    let z0 = exp(&(-(&bstar + &cstar) * &pi * s::imaginary_unit()));
    let zos = unpolarify(&(&z0 * &omega / &sigma), false);
    let zso = unpolarify(&(&z0 * &sigma / &omega), false);
    let one_plus = |e: &Expr| lt(&re(e), &one);
    let c14 = if zos == ops::reflected::div(&one, &zso) {
        and(vec![
            eq(&phi, &zero),
            le(&(&bstar + &cstar), &one),
            or(vec![
                ne(&zos, &one),
                one_plus(&(&mu + &rho + &v - &u)),
                one_plus(&(&mu + &rho + &q - &p)),
            ]),
        ])
    } else {
        // True if abs(arg(1-z)) < pi, avoiding arg(0).
        let cond = |z: &Expr| {
            if *z != one {
                lt(&abs(&arg(&(s::one() - z))), &pi)
            } else {
                boolean(false)
            }
        };
        let c14 = and(vec![
            eq(&phi, &zero),
            le(&(&bstar - 1 + &cstar), &zero),
            or(vec![
                and(vec![ne(&zos, &one), cond(&zos)]),
                and(vec![one_plus(&(&mu + &rho + &v - &u)), eq(&zos, &one)]),
            ]),
        ]);

        let c14_alt = and(vec![
            eq(&phi, &zero),
            le(&(&cstar - 1 + &bstar), &zero),
            or(vec![
                and(vec![ne(&zso, &one), cond(&zso)]),
                and(vec![one_plus(&(&mu + &rho + &q - &p)), eq(&zso, &one)]),
            ]),
        ]);

        // Since r=k=l=1, in our case there is c14_alt which is the same as
        // calling us with (g1, g2) = (g2, g1). The conditions below
        // enumerate all cases (i.e. we don't have to try arguments reversed
        // by hand), and indeed try all symmetric cases. (i.e. whenever there
        // is a condition involving c14, there is also a dual condition which
        // is exactly what we would get when g1, g2 were interchanged, *but
        // c14 was unaltered*). Hence the following seems correct:
        or(vec![c14, c14_alt])
    };

    // When `c15` is NaN the comparison to 0 raises an error; the value of
    // NaN is replaced with False.
    let c15 = catch_kind(ErrorKind::TypeError, || {
        let (qp, vu) = (&q - &p, &v - &u);
        // c1*(q - p)*Abs(omega)**(1/(q - p))*f(psi)
        //     + c2*(v - u)*Abs(sigma)**(1/(v - u))*f(theta)
        let combine = |c1: Option<&Expr>, c2: Option<&Expr>, f: fn(&Expr) -> Expr| -> Expr {
            let term = |c: Option<&Expr>, d: &Expr, arg: &Expr, angle: &Expr| {
                let d_ = c.map_or(d.clone(), |c| c * d);
                d_ * abs(arg).pow(&ops::reflected::div(&s::one(), d)) * f(angle)
            };
            term(c1, &qp, &omega, &psi) + term(c2, &vu, &sigma, &theta)
        };
        let lambda_c = combine(None, None, cos);
        // the TypeError might be raised here, e.g. if lambda_c is NaN
        let c = gt(&lambda_c, &zero);
        if !is_false(&eval_cond(&c)) {
            return c;
        }
        let lambda_s0 = |c1: &Expr, c2: &Expr| combine(Some(c1), Some(c2), sin);
        let (plus, minus) = (s::one(), s::negative_one());
        let (ua_sigma, ua_omega) = (unbranched_argument(&sigma), unbranched_argument(&omega));
        let (s_sigma, s_omega) = (sign(&ua_sigma), sign(&ua_omega));
        let lambda_s = piecewise(vec![
            (
                lambda_s0(&plus, &plus) * lambda_s0(&minus, &minus),
                and(vec![eq(&ua_sigma, &zero), eq(&ua_omega, &zero)]),
            ),
            (
                lambda_s0(&s_omega, &plus) * lambda_s0(&s_omega, &minus),
                and(vec![eq(&ua_sigma, &zero), ne(&ua_omega, &zero)]),
            ),
            (
                lambda_s0(&plus, &s_sigma) * lambda_s0(&minus, &s_sigma),
                and(vec![ne(&ua_sigma, &zero), eq(&ua_omega, &zero)]),
            ),
            (lambda_s0(&s_omega, &s_sigma), boolean(true)),
        ]);
        or(vec![
            c,
            and(vec![
                eq(&lambda_c, &zero),
                ne(&lambda_s, &zero),
                gt(&re(&eta), &minus),
            ]),
            and(vec![
                eq(&lambda_c, &zero),
                eq(&lambda_s, &zero),
                gt(&re(&eta), &zero),
            ]),
        ])
    })
    .unwrap_or_else(|| boolean(false));

    // We will return Or(*conds)
    let mut conds: Vec<Expr> = Vec::new();
    macro_rules! case {
        ($($cond:expr),* $(,)?) => {
            conds.push(and(vec![$($cond.clone()),*]))
        };
    }
    let (bstar_pos, cstar_pos) = (positive(&bstar), positive(&cstar));
    let (bstar_neg, cstar_neg) = (negative(&bstar), negative(&cstar));
    let (bstar0, cstar0) = (eq(&bstar, &zero), eq(&cstar, &zero));
    let (bstar_ge, cstar_ge) = (ge(&bstar, &zero), ge(&cstar, &zero));
    let (sigma_pos, omega_pos) = (positive(&sigma), positive(&omega));
    let (s_pos, t_pos) = (positive(&s), positive(&t));
    let (m_pos, n_pos) = (positive(&m), positive(&n));
    let (phi_pos, phi_neg, phi0) = (positive(&phi), negative(&phi), eq(&phi, &zero));
    let (peq, ueq) = (eq(&p, &q), eq(&u, &v));
    let (pgt, plt, ugt, ult) = (gt(&p, &q), lt(&p, &q), gt(&u, &v), lt(&u, &v));
    let (re_mu, re_rho) = (one_plus(&mu), one_plus(&rho));
    let (s0, t0, m0, n0) = (eq(&s, &zero), eq(&t, &zero), eq(&m, &zero), eq(&n, &zero));

    let nonzero = boolean(&m * &n * &s * &t != zero);
    case!(nonzero, bstar_pos, cstar_pos, c1, c2, c3, c10, c12); // 1
    case!(ueq, bstar0, cstar_pos, sigma_pos, re_rho, c1, c2, c3, c12); // 2
    case!(peq, cstar0, bstar_pos, omega_pos, re_mu, c1, c2, c3, c10); // 3
    let differ = ne(&sigma, &omega);
    case!(
        peq, ueq, bstar0, cstar0, sigma_pos, omega_pos, re_mu, re_rho, differ, c1, c2, c3
    ); // 4
    let differ = ne(&omega, &sigma);
    let re_both = one_plus(&(&mu + &rho));
    case!(
        peq, ueq, bstar0, cstar0, sigma_pos, omega_pos, re_both, differ, c1, c2, c3
    ); // 5
    case!(pgt, s_pos, bstar_pos, cstar_ge, c1, c2, c3, c5, c10, c13); // 6
    case!(plt, t_pos, bstar_pos, cstar_ge, c1, c2, c3, c4, c10, c13); // 7
    case!(ugt, m_pos, cstar_pos, bstar_ge, c1, c2, c3, c7, c11, c12); // 8
    case!(ult, n_pos, cstar_pos, bstar_ge, c1, c2, c3, c6, c11, c12); // 9
    case!(
        pgt, ueq, bstar0, cstar_ge, sigma_pos, re_rho, c1, c2, c3, c5, c13
    ); // 10
    case!(
        plt, ueq, bstar0, cstar_ge, sigma_pos, re_rho, c1, c2, c3, c4, c13
    ); // 11
    case!(
        peq, ugt, bstar_ge, cstar0, omega_pos, re_mu, c1, c2, c3, c7, c11
    ); // 12
    case!(
        peq, ult, bstar_ge, cstar0, omega_pos, re_mu, c1, c2, c3, c6, c11
    ); // 13
    case!(plt, ugt, bstar_ge, cstar_ge, c1, c2, c3, c4, c7, c11, c13); // 14
    case!(pgt, ult, bstar_ge, cstar_ge, c1, c2, c3, c5, c6, c11, c13); // 15
    case!(
        pgt, ugt, bstar_ge, cstar_ge, c1, c2, c3, c5, c7, c8, c11, c13, c14
    ); // 16
    case!(
        plt, ult, bstar_ge, cstar_ge, c1, c2, c3, c4, c6, c9, c11, c13, c14
    ); // 17
    case!(t0, s_pos, bstar_pos, phi_pos, c1, c2, c10); // 18
    case!(s0, t_pos, bstar_pos, phi_neg, c1, c3, c10); // 19
    case!(n0, m_pos, cstar_pos, phi_neg, c1, c2, c12); // 20
    case!(m0, n_pos, cstar_pos, phi_pos, c1, c3, c12); // 21
    let st0 = eq(&(&s * &t), &zero);
    case!(st0, bstar_pos, cstar_pos, c1, c2, c3, c10, c12); // 22
    let mn0 = eq(&(&m * &n), &zero);
    case!(mn0, bstar_pos, cstar_pos, c1, c2, c3, c10, c12); // 23

    // The following case is from [Luke1969]. As far as I can tell, it is *not*
    // covered by Prudnikov's.
    // Let G1 and G2 be the two G-functions. Suppose the integral exists from
    // 0 to a > 0 (this is easy the easy part), that G1 is exponential decay at
    // infinity, and that the mellin transform of G2 exists.
    // Then the integral exists.
    let mt1_exists = check_antecedents_1(g1_, x, true);
    let mt2_exists = check_antecedents_1(g2_, x, true);
    case!(mt2_exists, t0, lt(&u, &s), bstar_pos, c10, c1, c2, c3); // E1
    case!(mt2_exists, s0, lt(&v, &t), bstar_pos, c10, c1, c2, c3); // E2
    case!(mt1_exists, n0, lt(&p, &m), cstar_pos, c12, c1, c2, c3); // E3
    case!(mt1_exists, m0, lt(&q, &n), cstar_pos, c12, c1, c2, c3); // E4

    // Let's short-circuit if this worked ...
    // the rest is corner-cases and terrible to read.
    let r = or(conds.clone());
    if !is_false(&eval_cond(&r)) {
        return r;
    }

    let below = |a: &Expr, turns: Expr| lt(a, &(turns * &pi));
    let omega_p = below(&arg_omega, &m + &n - &p + 1);
    let omega_q = below(&arg_omega, &m + &n - &q + 1);
    let omega_above = lt(&(&cstar * &pi), &arg_omega);
    let sigma_u = below(&arg_sigma, &s + &t - &u + 1);
    let sigma_v = below(&arg_sigma, &s + &t - &v + 1);
    let sigma_above = lt(&(&bstar * &pi), &arg_sigma);
    let sigma_b = below(&arg_sigma, &bstar + 1);

    case!(
        gt(&(&m + &n), &p),
        t0,
        phi0,
        s_pos,
        bstar_pos,
        cstar_neg,
        omega_p,
        c1,
        c2,
        c10,
        c14,
        c15
    ); // 24
    case!(
        gt(&(&m + &n), &q),
        s0,
        phi0,
        t_pos,
        bstar_pos,
        cstar_neg,
        omega_q,
        c1,
        c3,
        c10,
        c14,
        c15
    ); // 25
    case!(
        eq(&p, &(&q - 1)),
        t0,
        phi0,
        s_pos,
        bstar_pos,
        cstar_ge,
        omega_above,
        c1,
        c2,
        c10,
        c14,
        c15
    ); // 26
    case!(
        eq(&p, &(&q + 1)),
        s0,
        phi0,
        t_pos,
        bstar_pos,
        cstar_ge,
        omega_above,
        c1,
        c3,
        c10,
        c14,
        c15
    ); // 27
    case!(
        lt(&p, &(&q - 1)),
        t0,
        phi0,
        s_pos,
        bstar_pos,
        cstar_ge,
        omega_above,
        omega_p,
        c1,
        c2,
        c10,
        c14,
        c15
    ); // 28
    case!(
        gt(&p, &(&q + 1)),
        s0,
        phi0,
        t_pos,
        bstar_pos,
        cstar_ge,
        omega_above,
        omega_q,
        c1,
        c3,
        c10,
        c14,
        c15
    ); // 29
    case!(
        n0,
        phi0,
        gt(&(&s + &t), &zero),
        m_pos,
        cstar_pos,
        bstar_neg,
        sigma_u,
        c1,
        c2,
        c12,
        c14,
        c15
    ); // 30
    case!(
        m0,
        phi0,
        gt(&(&s + &t), &v),
        n_pos,
        cstar_pos,
        bstar_neg,
        sigma_v,
        c1,
        c3,
        c12,
        c14,
        c15
    ); // 31
    case!(
        n0,
        phi0,
        eq(&u, &(&v - 1)),
        m_pos,
        cstar_pos,
        bstar_ge,
        sigma_above,
        sigma_b,
        c1,
        c2,
        c12,
        c14,
        c15
    ); // 32
    case!(
        m0,
        phi0,
        eq(&u, &(&v + 1)),
        n_pos,
        cstar_pos,
        bstar_ge,
        sigma_above,
        sigma_b,
        c1,
        c3,
        c12,
        c14,
        c15
    ); // 33
    case!(
        n0,
        phi0,
        lt(&u, &(&v - 1)),
        m_pos,
        cstar_pos,
        bstar_ge,
        sigma_above,
        sigma_u,
        c1,
        c2,
        c12,
        c14,
        c15
    ); // 34
    case!(
        m0,
        phi0,
        gt(&u, &(&v + 1)),
        n_pos,
        cstar_pos,
        bstar_ge,
        sigma_above,
        sigma_v,
        c1,
        c3,
        c12,
        c14,
        c15
    ); // 35

    or(conds)

    // NOTE An alternative, but as far as I can tell weaker, set of conditions
    //      can be found in [L, section 5.6.2].
}

/// `statement_half(a, b, c, z, plus)`.
fn statement_half(a: &Expr, b: &Expr, c: &Expr, z: &Expr, x: &Expr, plus: bool) -> Expr {
    let zero = s::zero();
    let (coeff, exponent) = get_coeff_exp(z, x);
    let a = a * &exponent;
    let b = b * coeff.pow(c);
    let c = c * &exponent;
    let i = if plus {
        s::imaginary_unit()
    } else {
        -s::imaginary_unit()
    };
    let w = &b * exp(&(i * re(&c) * s::pi() / 2));
    or(vec![
        and(vec![
            or(vec![eq(&b, &zero), le(&re(&c), &zero)]),
            le(&re(&a), &s::negative_one()),
        ]),
        and(vec![
            ne(&b, &zero),
            eq(&im(&c), &zero),
            gt(&re(&c), &zero),
            lt(&re(&w), &zero),
        ]),
        and(vec![
            ne(&b, &zero),
            eq(&im(&c), &zero),
            gt(&re(&c), &zero),
            le(&re(&w), &zero),
            le(&re(&a), &s::negative_one()),
        ]),
    ])
}

/// `_check_antecedents_inversion(g, x)`: check antecedents for the laplace
/// inversion integral.
pub fn check_antecedents_inversion(g_: &Expr, x: &Expr) -> super::Cond {
    use super::Cond;
    let g = G::of(g_);
    let z = &g.argument;
    let (zero, one, pi) = (s::zero(), s::one(), s::pi());
    let (_, e) = get_coeff_exp(z, x);
    if lt(&e, &zero).truthy() {
        // We want to assume that argument gets large as |x| -> oo
        return check_antecedents_inversion(&flip_g(g_), x);
    }

    // A convergence statement for z**a * exp(b*z**c), c/f sphinx docs.
    let statement = |a: &Expr, b: &Expr, c: &Expr, z: &Expr| {
        and(vec![
            statement_half(a, b, c, z, x, true),
            statement_half(a, b, c, z, x, false),
        ])
    };

    // Notations from [L], section 5.7-10
    let [m, n, p, q] = g.orders();
    let tau = &m + &n - &p;
    let nu = &q - &m - &n;
    let rho = (&tau - &nu) / 2;
    let sigma = &q - &p;
    let epsilon = if sigma == one {
        s::half()
    } else if gt(&sigma, &one).truthy() {
        one.clone()
    } else {
        s::nan()
    };
    let theta = ((int(1) - &sigma) / 2 + sum(&g.bq()) - sum(&g.ap())) / &sigma;
    let delta = g.delta();

    // First check if the computation is valid.
    if !(ge(&delta, &(&e / 2)).truthy() || ge(&p, &one).truthy() && ge(&p, &q).truthy()) {
        return Cond::Py(false);
    }

    // Now check if the inversion integral exists.

    // Test "condition A"
    for a in &g.an {
        for b in &g.bm {
            if yes((a - b).is_integer()) && gt(a, b).truthy() {
                return Cond::Py(false); // Not a valid G function.
            }
        }
    }

    // There are two cases. If p >= q, we can directly use a slater expansion
    // like [L], 5.2 (11). Note in particular that the asymptotics of such an
    // expansion even hold when some of the parameters differ by integers, i.e.
    // the formula itself would not be valid! (b/c G functions are cts. in their
    // parameters)
    // When p < q, we need to use the theorems of [L], 5.10.
    let slater = |z: &Expr| {
        let each = g.an.iter().map(|a| statement(&(a - 1), &zero, &zero, z));
        and(each.collect())
    };
    if ge(&p, &q).truthy() {
        return Cond::Expr(slater(z));
    }

    let minus_sigma = -&sigma;
    let inv_sigma = ops::reflected::div(&one, &sigma);
    let h = |z: &Expr| statement(&theta, &minus_sigma, &inv_sigma, z);
    let hp = |z: &Expr| statement_half(&theta, &minus_sigma, &inv_sigma, z, x, true);
    let hm = |z: &Expr| statement_half(&theta, &minus_sigma, &inv_sigma, z, x, false);
    // z*exp(I*pi*k) and z*exp(-I*pi*k)
    let turn = |k: &Expr| z * exp(&(i_pi() * k));
    let turn_back = |k: &Expr| z * exp(&(-s::imaginary_unit() * &pi * k));
    let half_pi = &pi / 2;

    // [L], section 5.10
    or(vec![
        // Theorem 1 -- p < q from test above
        and(vec![
            ge(&n, &one),
            ge(&m, &one),
            ge(&(&rho * &pi - &delta), &half_pi),
            gt(&delta, &zero),
            slater(&turn(&(&nu + 1))),
        ]),
        // Theorem 2, statements (2) and (3)
        and(vec![
            le(&(&p + 1), &m),
            le(&(&m + 1), &q),
            gt(&delta, &zero),
            lt(&delta, &half_pi),
            boolean(n == zero),
            ge(&((&m - &p + 1) * &pi - &delta), &half_pi),
            hp(&turn(&(&q - &m))),
            hm(&turn_back(&(&q - &m))),
        ]),
        // Theorem 2, statement (5)  -- p < q from test above
        and(vec![
            boolean(m == q),
            boolean(n == zero),
            gt(&delta, &zero),
            ge(&((&sigma + &epsilon) * &pi - &delta), &half_pi),
            h(z),
        ]),
        // Theorem 3, statements (6) and (7)
        and(vec![
            or(vec![
                and(vec![
                    le(&p, &(&q - 2)),
                    ge(&tau, &one),
                    le(&tau, &(&sigma / 2)),
                ]),
                and(vec![
                    le(&(&p + 1), &(&m + &n)),
                    le(&(&m + &n), &((&p + &q) / 2)),
                ]),
            ]),
            gt(&delta, &zero),
            lt(&delta, &half_pi),
            ge(&((&tau + 1) * &pi - &delta), &half_pi),
            hp(&turn(&nu)),
            hm(&turn_back(&nu)),
        ]),
        // Theorem 4, statements (10) and (11)  -- p < q from test above
        and(vec![
            ge(&m, &one),
            gt(&rho, &zero),
            gt(&delta, &zero),
            lt(&(&delta + &rho * &pi), &half_pi),
            ge(&((&tau + &epsilon) * &pi - &delta), &half_pi),
            hp(&turn(&nu)),
            hm(&turn_back(&nu)),
        ]),
        // Trivial case
        boolean(m == zero),
    ])
    .into()
    // TODO
    // Theorem 5 is quite general
    // Theorem 6 contains special cases for q=p+1
}

impl From<Expr> for super::Cond {
    fn from(e: Expr) -> super::Cond {
        super::Cond::Expr(e)
    }
}
