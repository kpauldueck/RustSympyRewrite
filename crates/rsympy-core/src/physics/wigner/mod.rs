//! `sympy.physics.wigner`: Wigner, Clebsch-Gordan, Racah and Gaunt
//! coefficients.
//!
//! Python computes with ints and floats that are integers or half-integers;
//! here those are twice their value, as [`Twice`].

use rsympy_num::{Int, Rational};

use crate::add::add;
use crate::error::{ErrorKind, not_ported, raise};
use crate::evalf::{EvalfOptions, evalf_with, n_with};
use crate::expr::Expr;
use crate::functions::factorials::math_factorial;
use crate::functions::misc::sqrt;
use crate::functions::{self, Head, re};
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::parsing::Obj;
use crate::parsing::areas::Area;
use crate::parsing::ast::Kind;
use crate::parsing::eval::{Args, binop, call_global, sympify_expr, unary};
use crate::parsing::instance::int;
use crate::parsing::protocol::ObjectArea;
use crate::parsing::routes::{as_int, small};
use crate::symbol::dummy;

/// The `Basic` classes and the functions.
pub(crate) static AREA: Area = Area {
    call,
    method,
    ..Area::NONE
};

/// The classes that are not `Basic`.
pub(crate) static OBJECTS: ObjectArea = ObjectArea {
    prefix: "sympy.physics.wigner.",
    ..ObjectArea::NONE
};

/// Two times an integer or half-integer.
type Twice = i64;

/// `_Factlist[n]`
fn fact(n: i64) -> Int {
    if n < 0 {
        // (a list index that counts from the end)
        not_ported("a wigner function that reads _Factlist from its end");
    }
    math_factorial(&Int::from(n))
}

/// The product of `_Factlist[int(n)]`.
fn facts(n: &[Twice]) -> Int {
    n.iter().fold(Int::from(1), |p, n| p * fact(n / 2))
}

fn ratio(p: Int, q: Int) -> Rational {
    Rational::new(p, q).expect("a factorial is not 0")
}

/// Twice the number, if that is an integer.
fn twice(e: &Expr) -> Option<Twice> {
    if e.is_Rational() {
        let two = Int::from(2);
        return match e.q().as_i64()? {
            1 => (e.p() * two).as_i64(),
            2 => e.p().as_i64(),
            _ => None,
        };
    }
    if e.is_Float() {
        let x = 2.0 * crate::rounding::py_float(e);
        return (x.fract() == 0.0 && x.abs() < 1e15).then_some(x as i64);
    }
    None
}

/// `_int_or_halfint(value)`
fn int_or_halfint(value: &Expr) -> Twice {
    twice(value).unwrap_or_else(|| {
        raise(
            ErrorKind::ValueError,
            format!("expecting integer or half-integer, got {value}"),
        )
    })
}

/// `_int_or_halfint` as Python gets the values: its message has a float as
/// Python writes it.
fn check_halves<'a>(v: impl Iterator<Item = &'a Obj>) {
    for value in v {
        if twice(&sympify_expr(value)).is_none() {
            let text = crate::printing::obj_from_py(value).py_str();
            let message = format!("expecting integer or half-integer, got {text}");
            raise(ErrorKind::ValueError, message);
        }
    }
}

/// `(-1)**n`
fn minus_one_to(n: i64) -> i64 {
    if n % 2 == 0 { 1 } else { -1 }
}

/// `sum((-1)**ii / den(ii))` over the integers of `imin..=imax`, as Python's
/// `int()` rounds them.
fn alternating(imin: Twice, imax: Twice, den: impl Fn(i64) -> Int) -> Expr {
    let sum = (imin / 2..=imax / 2).fold(Rational::from_int(Int::from(0)), |sum, ii| {
        &sum + &ratio(Int::from(minus_one_to(ii)), den(ii))
    });
    Expr::from_rational(&sum)
}

/// `wigner_3j(j_1, j_2, j_3, m_1, m_2, m_3)`
pub(crate) fn wigner_3j(v: &[Expr; 6]) -> Expr {
    let [j_1, j_2, j_3, m_1, m_2, m_3] = v.each_ref().map(int_or_halfint);
    let zero = s::zero();
    if m_1 + m_2 + m_3 != 0 {
        return zero;
    }
    if j_1 + j_2 - j_3 < 0 || j_1 - j_2 + j_3 < 0 || -j_1 + j_2 + j_3 < 0 {
        return zero;
    }
    if m_1.abs() > j_1 || m_2.abs() > j_2 || m_3.abs() > j_3 {
        return zero;
    }
    if [j_1 - m_1, j_2 - m_2, j_3 - m_3].iter().any(|n| n % 2 != 0) {
        return zero;
    }
    let argsqrt = ratio(
        facts(&[
            j_1 + j_2 - j_3,
            j_1 - j_2 + j_3,
            -j_1 + j_2 + j_3,
            j_1 - m_1,
            j_1 + m_1,
            j_2 - m_2,
            j_2 + m_2,
            j_3 - m_3,
            j_3 + m_3,
        ]),
        facts(&[j_1 + j_2 + j_3 + 2]),
    );
    let mut ressqrt = sqrt(&Expr::from_rational(&argsqrt), None);
    if ressqrt.is_complex() == Some(true) || ressqrt.is_infinite() == Some(true) {
        ressqrt = ressqrt.as_real_imag().0;
    }
    let imin = (-j_3 + j_1 + m_2).max(-j_3 + j_2 - m_1).max(0);
    let imax = (j_2 + m_2).min(j_1 - m_1).min(j_1 + j_2 - j_3);
    let sumres = alternating(imin, imax, |ii| {
        let ii = 2 * ii;
        facts(&[
            ii,
            ii + j_3 - j_1 - m_2,
            j_2 + m_2 - ii,
            j_1 - ii - m_1,
            ii + j_3 - j_2 + m_1,
            j_1 + j_2 - j_3 - ii,
        ])
    });
    let prefid = minus_one_to((j_1 - j_2 - m_3) / 2);
    ressqrt * sumres * prefid
}

/// `clebsch_gordan(j_1, j_2, j_3, m_1, m_2, m_3)`
pub(crate) fn clebsch_gordan(v: &[Expr; 6]) -> Expr {
    let [j_1, j_2, j_3, m_1, m_2, m_3] = v;
    let w = wigner_3j(&[j_1, j_2, j_3, m_1, m_2, &-m_3].map(Clone::clone));
    let sign = s::negative_one().pow(&(j_1 - j_2 + m_3));
    sign * sqrt(&(Expr::integer(2) * j_3 + 1), None) * w
}

/// `_big_delta_coeff(aa, bb, cc, prec)`
fn big_delta_coeff(aa: Twice, bb: Twice, cc: Twice, prec: Option<i64>) -> Expr {
    let sums = [aa + bb - cc, aa + cc - bb, bb + cc - aa];
    if sums.iter().any(|n| n % 2 != 0) {
        raise(
            ErrorKind::ValueError,
            "j values must be integer or half integer and fulfill the triangle relation",
        );
    }
    if sums.iter().any(|n| *n < 0) {
        return s::zero();
    }
    let argsqrt = ratio(facts(&sums), facts(&[aa + bb + cc + 2]));
    let ressqrt = sqrt(&Expr::from_rational(&argsqrt), None);
    match prec {
        Some(prec) if prec != 0 => {
            let v = evalf_with(&ressqrt, prec, &EvalfOptions::default());
            v.as_real_imag().0
        }
        _ => ressqrt,
    }
}

/// `racah(aa, bb, cc, dd, ee, ff, prec)`
fn racah(v: [Twice; 6], prec: Option<i64>) -> Expr {
    let [aa, bb, cc, dd, ee, ff] = v;
    let prefac = big_delta_coeff(aa, bb, ee, prec)
        * big_delta_coeff(cc, dd, ee, prec)
        * big_delta_coeff(aa, cc, ff, prec)
        * big_delta_coeff(bb, dd, ff, prec);
    if prefac.is_zero() == Some(true) {
        return s::zero();
    }
    let low = [aa + bb + ee, cc + dd + ee, aa + cc + ff, bb + dd + ff];
    let high = [aa + bb + cc + dd, aa + dd + ee + ff, bb + cc + ee + ff];
    let imin = low.into_iter().max().expect("four");
    let imax = high.into_iter().min().expect("three");
    let sum = (imin / 2..=imax / 2).fold(Rational::from_int(Int::from(0)), |sum, kk| {
        let lows = low.map(|n| 2 * kk - n);
        let highs = high.map(|n| n - 2 * kk);
        let den = facts(&lows) * facts(&highs);
        &sum + &ratio(Int::from(minus_one_to(kk)) * fact(kk + 1), den)
    });
    prefac * Expr::from_rational(&sum) * minus_one_to((aa + bb + cc + dd) / 2)
}

/// The arguments of `racah`, `wigner_6j` and `wigner_9j`, which take any
/// number until a sum of them is no integer.
fn halves<const N: usize>(v: &[Expr; N]) -> [Twice; N] {
    v.each_ref()
        .map(|e| twice(e).unwrap_or_else(|| not_ported(format!("racah and wigner_6j of {e}"))))
}

/// `wigner_6j(j_1, ..., j_6, prec)`
fn wigner_6j(v: [Twice; 6], prec: Option<i64>) -> Expr {
    let [j_1, j_2, j_3, j_4, j_5, j_6] = v;
    let sign = Expr::integer(minus_one_to((j_1 + j_2 + j_4 + j_5) / 2));
    sign * racah([j_1, j_2, j_5, j_4, j_3, j_6], prec)
}

/// `wigner_9j(j_1, ..., j_9, prec)`
fn wigner_9j(v: [Twice; 9], prec: Option<i64>) -> Expr {
    let [j_1, j_2, j_3, j_4, j_5, j_6, j_7, j_8, j_9] = v;
    let imax = (j_1 + j_9).min(j_2 + j_6).min(j_4 + j_8);
    let mut sumres = s::zero();
    // (kk is twice the summation index)
    let mut kk = imax.rem_euclid(2);
    while kk <= imax {
        let term = Expr::integer(kk + 1)
            * racah([j_1, j_2, j_9, j_6, j_3, kk], prec)
            * racah([j_4, j_6, j_8, j_2, j_5, kk], prec)
            * racah([j_1, j_4, j_9, j_8, j_7, kk], prec);
        sumres = sumres + term;
        kk += 2;
    }
    sumres
}

/// `gaunt(l_1, l_2, l_3, m_1, m_2, m_3, prec)`
pub(crate) fn gaunt(v: [i64; 6], prec: Option<i64>) -> Expr {
    let [l_1, l_2, l_3, m_1, m_2, m_3] = v;
    if l_1 + l_2 - l_3 < 0
        || l_1 - l_2 + l_3 < 0
        || -l_1 + l_2 + l_3 < 0
        || m_1 + m_2 + m_3 != 0
        || m_1.abs() > l_1
        || m_2.abs() > l_2
        || m_3.abs() > l_3
        || (l_1 + l_2 + l_3) % 2 != 0
    {
        return s::zero();
    }
    let big_l = (l_1 + l_2 + l_3) / 2;
    let imin = (-l_3 + l_1 + m_2).max(-l_3 + l_2 - m_1).max(0);
    let imax = (l_2 + m_2).min(l_1 - m_1).min(l_1 + l_2 - l_3);
    let product = |n: &[i64]| n.iter().fold(Int::from(1), |p, n| p * fact(*n));

    let under = Int::from((2 * l_1 + 1) * (2 * l_2 + 1))
        * Int::from(2 * l_3 + 1)
        * product(&[
            l_1 - m_1,
            l_1 + m_1,
            l_2 - m_2,
            l_2 + m_2,
            l_3 - m_3,
            l_3 + m_3,
        ]);
    let four_pi = Expr::integer(4) * s::pi();
    let ressqrt = sqrt(&(Expr::integer(under) / four_pi), None);
    let prefac = ratio(
        product(&[big_l, l_2 - l_1 + l_3, l_1 - l_2 + l_3, l_1 + l_2 - l_3]),
        product(&[2 * big_l + 1, big_l - l_1, big_l - l_2, big_l - l_3]),
    );
    let sumres = alternating(2 * imin, 2 * imax, |ii| {
        product(&[
            ii,
            ii + l_3 - l_1 - m_2,
            l_2 + m_2 - ii,
            l_1 - ii - m_1,
            ii + l_3 - l_2 + m_1,
            l_1 + l_2 - l_3 - ii,
        ])
    });
    let sign = minus_one_to(big_l + l_3 + m_1 - m_2);
    let res = ressqrt * Expr::from_rational(&prefac) * sumres * sign;
    match prec {
        Some(prec) => n_with(&res, prec, &EvalfOptions::default()),
        None => res,
    }
}

/// `real_gaunt(l_1, l_2, l_3, mu_1, mu_2, mu_3, prec)`
fn real_gaunt(v: [i64; 6], prec: Option<i64>) -> Expr {
    let [l_1, l_2, l_3, mu_1, mu_2, mu_3] = v;
    let negative = [mu_1, mu_2, mu_3].iter().filter(|i| **i < 0).count();
    if negative % 2 != 0 || (l_1 + l_2 + l_3) % 2 != 0 {
        return s::zero();
    }
    let lmax = l_2 + l_3;
    let mut lmin = (l_2 - l_3)
        .abs()
        .max((mu_2 + mu_3).abs().min((mu_2 - mu_3).abs()));
    if (lmin + lmax) % 2 != 0 {
        lmin += 1;
    }
    if lmin > lmax {
        return s::zero();
    }
    let kron_del = |i: i64, j: i64| i64::from(i == j);
    let t = |x: i64| i64::from(x > 0);
    let a = |mu: i64, m: i64| t(-mu) * (minus_one_to(m) * kron_del(m, mu) - kron_del(m, -mu));
    let b = |mu: i64, m: i64| t(mu) * (kron_del(m, mu) + minus_one_to(m) * kron_del(m, -mu));
    let u = |mu: i64, m: i64| {
        let real = Expr::integer(b(mu, m)) + s::imaginary_unit() * a(mu, m);
        let both_zero = Expr::integer(kron_del(mu, 0) * kron_del(m, 0));
        Expr::integer(kron_del(mu.abs(), m.abs()))
            * (both_zero + real / sqrt(&Expr::integer(2), None))
    };
    let mut ugnt = s::zero();
    for m1 in -l_1..=l_1 {
        let u1 = u(mu_1, m1);
        for m2 in -l_2..=l_2 {
            let u2 = u(mu_2, m2);
            let u3 = u(mu_3, -m1 - m2);
            let g = gaunt([l_1, l_2, l_3, m1, m2, -m1 - m2], prec);
            ugnt = ugnt + re(&(&u1 * u2 * u3)) * g;
        }
    }
    ugnt
}

/// `dot_rot_grad_Ynm(j, p, l, m, theta, phi)`
fn dot_rot_grad_ynm([j, p, l, m, theta, phi]: &[Expr; 6]) -> Expr {
    let k = &dummy(Some("k"), &[]);
    let one_more = |n: &Expr| Expr::integer(2) * n + 1;
    let zero = s::zero;
    let w = |args: [Expr; 6]| functions::call(C::Wigner3j, args.to_vec());
    let of = |v: [&Expr; 6]| w(v.map(Clone::clone));
    let size = one_more(l) * one_more(j) * one_more(k) / (Expr::integer(4) * s::pi());
    let alpha = sqrt(&size, None)
        * of([j, l, k, &zero(), &zero(), &zero()])
        * of([j, l, k, p, m, &(-m - p)]);
    let harmonic = [k, &(m + p), theta, phi].map(|e| Obj::Expr(e.clone()));
    let harmonic = sympify_expr(&call_global("Ynm", harmonic.to_vec(), vec![]));
    let last = k.powi(2) - j.powi(2) - l.powi(2) + k - j - l;
    let term = harmonic * alpha / 2 * last;
    let limits = [k.clone(), ops::abs(&(l - j)), l + j].map(Obj::Expr);
    let args = vec![Obj::Expr(term), Obj::tuple(limits.to_vec())];
    let sum = sympify_expr(&call_global("Sum", args, vec![]));
    s::negative_one().pow(&(m + p)) * sum
}

/// The entries of `wigner_d_small(J, beta)`; `jj` is twice J.
fn wigner_d_entries(jj: Twice, beta: &Obj) -> Vec<Vec<Expr>> {
    // (beta may be a Python number: 0/2 is 0.0)
    let half = sympify_expr(&binop(Kind::Div, beta, &int(2)));
    let cos = functions::call(C::Cos, vec![half.clone()]);
    let sin = functions::call(C::Sin, vec![half]);
    let factorial = |n: Twice| Expr::integer(fact(n / 2));
    let binomial = |n: Twice, k: i64| {
        functions::call(C::Binomial, vec![Expr::integer(n / 2), Expr::integer(k)])
    };
    // Mi and Mj, doubled
    let row = |mi: Twice| (0..=jj).map(move |j| (mi, jj - 2 * j));
    let entry = |(mi, mj): (Twice, Twice)| {
        let sigmamax = (jj - mi).min(jj - mj) / 2;
        let sigmamin = (-(mi + mj) / 2).max(0);
        let dij = factorial(jj + mi) * factorial(jj - mi) / factorial(jj + mj) / factorial(jj - mj);
        let terms = (sigmamin..=sigmamax).map(|s| {
            let left = (jj - mi) / 2 - s;
            Expr::integer(minus_one_to(left))
                * binomial(jj + mj, left)
                * binomial(jj - mj, s)
                * cos.powi(2 * s + (mi + mj) / 2)
                * sin.powi(jj - 2 * s - (mj + mi) / 2)
        });
        sqrt(&dij, None) * add(terms.collect())
    };
    (0..=jj)
        .map(|i| row(jj - 2 * i).map(entry).collect())
        .collect()
}

/// `ImmutableMatrix(rows)`
fn immutable_matrix(rows: Vec<Vec<Expr>>) -> Obj {
    let list = |row: Vec<Expr>| Obj::list(row.into_iter().map(Obj::Expr).collect());
    let rows = Obj::list(rows.into_iter().map(list).collect());
    call_global("ImmutableMatrix", vec![rows], vec![])
}

/// The entries of `wigner_d(J, alpha, beta, gamma)`.
fn wigner_d(jj: Twice, alpha: &Expr, beta: &Obj, gamma: &Expr) -> Vec<Vec<Expr>> {
    let phase = |i: usize, angle: &Expr| {
        let m = Expr::rational(jj - 2 * i as i64, 2);
        functions::call(C::Exp, vec![s::imaginary_unit() * m * angle])
    };
    let rows = wigner_d_entries(jj, beta).into_iter().enumerate();
    let rows = rows.map(|(i, row)| {
        let row = row.into_iter().enumerate();
        row.map(|(j, d)| phase(i, alpha) * d * phase(j, gamma))
            .collect()
    });
    rows.collect()
}

/// Twice the J of `wigner_d_small`.
fn doubled_j(j: Option<Obj>) -> Twice {
    let j = j.expect("required");
    let no_index = |class: &str| {
        raise(
            ErrorKind::TypeError,
            format!("'{class}' object cannot be interpreted as an integer"),
        )
    };
    if matches!(j, Obj::Float(_)) {
        no_index("float");
    }
    let j = sympify_expr(&j);
    // range(2*J + 1)
    let size = Expr::integer(2) * &j + 1;
    if size.is_Rational() || size.is_Float() {
        if !size.is_Integer() {
            no_index(size.class_name());
        }
        if size.is_negative() == Some(true) {
            raise(
                ErrorKind::ValueError,
                format!("Cannot create a {size} x {size} matrix. Both dimensions must be positive"),
            );
        }
    }
    twice(&j)
        .filter(|n| j.is_Rational() && *n >= 0)
        .unwrap_or_else(|| not_ported(format!("wigner_d_small with J = {j}")))
}

/// The head of `Wigner3j`, a function that only `doit` evaluates.
pub struct Wigner3jHead;

impl Head for Wigner3jHead {
    fn class_id(&self) -> C {
        C::Wigner3j
    }
}

fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    let Some(name) = target.strip_prefix("sympy.physics.wigner.") else {
        return Err(args);
    };
    let of = |v: Option<Obj>| sympify_expr(&v.expect("required"));
    let precision = |v: &Option<Obj>| match v {
        None | Some(Obj::None) => None,
        Some(v) => Some(small(v, "a precision")),
    };
    const J: [&str; 6] = ["j_1", "j_2", "j_3", "m_1", "m_2", "m_3"];
    Ok(Obj::Expr(match name {
        "wigner_3j" => {
            let v = args.bind(J, 6);
            check_halves(v.iter().flatten());
            wigner_3j(&v.map(of))
        }
        "clebsch_gordan" => {
            let v = args.bind(J, 6);
            check_halves(v[..5].iter().flatten());
            check_halves(v[5].as_ref().map(|m| unary(Kind::USub, m)).iter());
            clebsch_gordan(&v.map(of))
        }
        "Wigner3j" if args.kw.is_empty() => functions::call(C::Wigner3j, args.sympify_strict()),
        "racah" | "wigner_6j" => {
            let names = if name == "racah" {
                ["aa", "bb", "cc", "dd", "ee", "ff", "prec"]
            } else {
                ["j_1", "j_2", "j_3", "j_4", "j_5", "j_6", "prec"]
            };
            let [a, b, c, d, e, f, prec] = args.bind(names, 6);
            let v = halves(&[a, b, c, d, e, f].map(of));
            if name == "racah" {
                racah(v, precision(&prec))
            } else {
                wigner_6j(v, precision(&prec))
            }
        }
        "wigner_9j" => {
            let names = [
                "j_1", "j_2", "j_3", "j_4", "j_5", "j_6", "j_7", "j_8", "j_9", "prec",
            ];
            let [a, b, c, d, e, f, g, h, i, prec] = args.bind(names, 9);
            let v = halves(&[a, b, c, d, e, f, g, h, i].map(of));
            wigner_9j(v, precision(&prec))
        }
        "gaunt" | "real_gaunt" => {
            let names = if name == "gaunt" {
                ["l_1", "l_2", "l_3", "m_1", "m_2", "m_3", "prec"]
            } else {
                ["l_1", "l_2", "l_3", "mu_1", "mu_2", "mu_3", "prec"]
            };
            let [a, b, c, d, e, f, prec] = args.bind(names, 6);
            let v = [a, b, c, d, e, f].map(|v| {
                let v = as_int(&v.expect("required"));
                v.as_i64()
                    .unwrap_or_else(|| not_ported("gaunt of huge numbers"))
            });
            let f = if name == "gaunt" { gaunt } else { real_gaunt };
            f(v, precision(&prec))
        }
        "dot_rot_grad_Ynm" => {
            let names = ["j", "p", "l", "m", "theta", "phi"];
            dot_rot_grad_ynm(&args.bind(names, 6).map(of))
        }
        "wigner_d_small" => {
            let [j, beta] = args.bind(["J", "beta"], 2);
            let d = wigner_d_entries(doubled_j(j), &beta.expect("required"));
            return Ok(immutable_matrix(d));
        }
        "wigner_d" => {
            let [j, alpha, beta, gamma] = args.bind(["J", "alpha", "beta", "gamma"], 4);
            let beta = beta.expect("required");
            let d = wigner_d(doubled_j(j), &of(alpha), &beta, &of(gamma));
            return Ok(immutable_matrix(d));
        }
        _ => return Err(args),
    }))
}

fn method(obj: &Obj, name: &str, args: Args) -> Result<Obj, Args> {
    match obj {
        // Wigner3j.doit
        Obj::Expr(e) if e.is_cls(C::Wigner3j) && name == "doit" => {
            if !e.args().iter().all(Expr::is_number) {
                return Ok(obj.clone());
            }
            let v = <&[Expr; 6]>::try_from(e.args());
            let v = v.unwrap_or_else(|_| raise(ErrorKind::TypeError, "wigner_3j() takes 6"));
            Ok(Obj::Expr(wigner_3j(v)))
        }
        _ => Err(args),
    }
}

#[cfg(debug_assertions)]
pub(crate) mod tests {
    use super::*;

    fn texts(rows: &[Vec<Expr>]) -> Vec<String> {
        rows.concat().iter().map(Expr::to_string).collect()
    }

    pub(crate) fn symbols() {
        let n = |v: [i64; 6]| v.map(Expr::integer);
        assert_eq!(
            wigner_3j(&n([2, 6, 4, 0, 0, 0])).to_string(),
            "sqrt(715)/143"
        );
        assert_eq!(wigner_6j([6; 6], None), Expr::rational(-1, 14));
        assert_eq!(
            wigner_9j([2, 2, 2, 2, 2, 2, 2, 2, 0], None),
            Expr::rational(1, 18)
        );
        assert_eq!(
            gaunt([1, 0, 1, 1, 0, -1], None).to_string(),
            "-1/(2*sqrt(pi))"
        );
        let w = functions::call(C::Wigner3j, n([1, 1, 0, 0, 0, 0]).to_vec());
        assert_eq!(
            w.doit(&functions::Hints::default()).to_string(),
            "-sqrt(3)/3"
        );
    }

    pub(crate) fn rotation() {
        let d = wigner_d_entries(1, &Obj::Expr(s::pi() / 2));
        let half = "sqrt(2)/2";
        assert_eq!(texts(&d), [half, half, "-sqrt(2)/2", half]);
    }
}
