//! `roots_quintic` of `sympy.polys.polyroots`, with
//! `sympy.polys.polyquinticconst`: D. S. Dummit, Solving solvable quintics.

use rsympy_num::{Int, Rational};

use super::poly::{Poly, PolyOr};
use super::polytools::cancel;
use super::rationaltools::together;
use crate::add::add;
use crate::error::not_ported;
use crate::evalf::{N, evalf, n_with};
use crate::expr::Expr;
use crate::functions::call;
use crate::functions::misc::sqrt as sqrt_with;
use crate::generated::ClassId as C;
use crate::generated_quintic as tables;
use crate::numbers::s;
use crate::numerically::{Tol, comp};
use crate::ops;
use crate::powsimp::{Combine, powsimp};

fn sqrt(e: &Expr) -> Expr {
    sqrt_with(e, None)
}

fn q(p: i64, q: i64) -> Expr {
    Expr::rational(p, q)
}

/// `_quintic_simplify(expr)`.
fn simplified(e: &Expr) -> Expr {
    together(&cancel(&powsimp(e, Combine::All)), false, true)
}

/// `PolyQuintic(poly)`: the coefficients of `x**5 + p*x**3 + q*x**2 + r*x + s`.
struct Quintic([Rational; 4]);

impl Quintic {
    /// The polynomials of a table at p, q, r and s.
    fn values(&self, table: &[&[tables::Term]]) -> Vec<Rational> {
        let power = |(x, n): (&Rational, &u8)| x.pow(i64::from(*n)).expect("no pole");
        let term = |(c, m): &tables::Term| {
            let c = Rational::from_int(Int::from(*c));
            (self.0.iter().zip(m).map(power)).fold(c, |a, b| &a * &b)
        };
        let zero = Rational::from_int(Int::ZERO);
        let sum = |v: &&[tables::Term]| v.iter().map(term).fold(zero.clone(), |a, b| &a + &b);
        table.iter().map(sum).collect()
    }

    /// `Poly(table, x).eval(theta)`.
    fn at(&self, table: &[&[tables::Term]], theta: &Rational) -> Expr {
        let zero = Rational::from_int(Int::ZERO);
        let v = self.values(table);
        let v = v.iter().fold(zero, |a, c| &(&a * theta) + c);
        Expr::from_rational(&v)
    }

    fn f(&self) -> Expr {
        Expr::from_rational(&self.values(tables::F)[0])
    }
}

/// `roots_quintic(f)`: the exact roots of a solvable irreducible quintic;
/// empty for the others.
pub fn roots_quintic(f: &Poly) -> Vec<Expr> {
    let none = vec![];
    let coeffs = f.all_coeffs();
    if coeffs.iter().any(|c| !c.is_Rational()) {
        return none;
    }
    let [c5, ..] = &coeffs[..] else { return none };
    let monic = (*c5 != s::one()).then(|| Poly::with_gens(&(f.as_expr() / c5), &[]));
    let mut f = monic.unwrap_or_else(|| f.clone());
    let coeffs = f.all_coeffs();
    let [_, c4, p_, q_, r_, s_] = &coeffs[..] else {
        not_ported("roots_quintic of another degree")
    };
    let n = |n: i64| Expr::integer(n);
    let c4k = |k: i64| ops::pow(c4, &n(k));
    // Cancel coeff_4 to form x^5 + px^3 + qx^2 + rx + s
    let mut own = [p_.clone(), q_.clone(), r_.clone(), s_.clone()];
    if c4.truthy() {
        own = [
            p_ - n(2) * c4 * c4 / 5,
            q_ - n(3) * c4 * p_ / 5 + n(4) * c4k(3) / 25,
            r_ - n(2) * c4 * q_ / 5 + n(3) * c4k(2) * p_ / 25 - n(3) * c4k(4) / 125,
            s_ - c4 * r_ / 5 + c4k(2) * q_ / 25 - c4k(3) * p_ / 125 + n(4) * c4k(5) / 3125,
        ];
        let x = f.generator().clone();
        let term = |(c, k): (&Expr, i64)| c * ops::pow(&x, &n(k));
        let mut terms: Vec<Expr> = own.iter().zip([3, 2, 1, 0]).map(term).collect();
        terms.push(ops::pow(&x, &n(5)));
        f = Poly::with_gens(&add(terms), &[]);
    }
    let quintic = Quintic(own.map(|c| c.as_rational().expect("a Rational")));
    // Eqn standardized. Algo for solving starts here
    if !f.rep.is_irreducible() {
        return none;
    }
    let x = f.generator();
    let values = quintic.values(tables::F20);
    let terms =
        (values.iter().rev().zip(0..)).map(|(c, k)| Expr::from_rational(c) * ops::pow(x, &n(k)));
    let f20 = Poly::with_gens(&add(terms.collect()), std::slice::from_ref(x));
    // Check if f20 has linear factors over domain Z
    if f20.rep.is_irreducible() {
        return none;
    }
    // Now, we know that f is solvable
    let (_, factors) = f20.factor_list();
    let Some((linear, _)) = factors.iter().find(|(g, _)| g.degree(0) == Some(1)) else {
        not_ported("roots_quintic of a quintic whose resolvent has no rational root")
    };
    let [a, b] = &linear.all_coeffs()[..] else {
        unreachable!("a linear polynomial")
    };
    let theta = (-b / a).as_rational().expect("a Rational");
    let PolyOr::Expr(d) = f.discriminant() else {
        unreachable!("univariate")
    };
    let delta = sqrt(&d);
    // zeta = a fifth root of unity
    let i = s::imaginary_unit();
    let r5 = sqrt(&n(5));
    let (plus, minus) = (sqrt(&(&r5 / 8 + q(5, 8))), sqrt(&(-&r5 / 8 + q(5, 8))));
    let zeta = [
        q(-1, 4) + &r5 / 4 + &i * &plus,
        -&r5 / 4 - q(1, 4) + &i * &minus,
        -&r5 / 4 - q(1, 4) - &i * &minus,
        q(-1, 4) + &r5 / 4 - &i * &plus,
    ];
    let big = quintic.f();
    let t = [
        -quintic.at(tables::B1, &theta) / (n(2) * &big),
        quintic.at(tables::B2, &theta) / (n(2) * &d * &big),
        quintic.at(tables::B3, &theta) / (n(2) * &big),
        quintic.at(tables::B4, &theta) / (n(2) * &d * &big),
    ];
    let tol = Tol::Number(crate::numbers::float_from_f64(1e-10));
    let is_zero = |e: &Expr| comp(e, &s::zero(), &tol).truthy();
    let (alpha, alpha_bar) = (&t[0] + &t[1] * &delta, &t[0] - &t[1] * &delta);
    let (beta, beta_bar) = (&t[2] + &t[3] * &delta, &t[2] - &t[3] * &delta);
    let disc = ops::pow(&alpha, &n(2)) - n(4) * &beta;
    let disc_bar = ops::pow(&alpha_bar, &n(2)) - n(4) * &beta_bar;

    let l0 = quintic.at(tables::A, &theta) / &big;
    let l1 = simplified(&((-&alpha + sqrt(&disc)) / 2));
    let l4 = simplified(&((-&alpha - sqrt(&disc)) / 2));
    let mut l2 = simplified(&((-&alpha_bar + sqrt(&disc_bar)) / 2));
    let mut l3 = simplified(&((-&alpha_bar - sqrt(&disc_bar)) / 2));

    let float = |e: &Expr| n_with(e, 15, &Default::default());
    let order = N(&(quintic.at(tables::O, &theta) / (&d * &big)), 15);
    let test = (order * float(&delta)) - ((float(&l1) - float(&l4)) * (float(&l2) - float(&l3)));
    // Comparing floats
    if !is_zero(&test) {
        std::mem::swap(&mut l2, &mut l3);
    }

    // Now we have correct order of l's
    let combine = |l: [&Expr; 4]| {
        let terms = l.into_iter().zip(&zeta).map(|(l, z)| l * z);
        // Simplifying improves performance a lot for exact expressions
        simplified(&terms.fold(l0.clone(), |a, b| a + b))
    };
    let rs = [
        combine([&l1, &l2, &l3, &l4]),
        combine([&l3, &l1, &l4, &l2]),
        combine([&l2, &l4, &l1, &l3]),
        combine([&l4, &l3, &l2, &l1]),
    ];

    // hard-coded results for [factor(i) for i in _vsolve(x**5 - a - I*b, x)]
    let z = crate::symbol::symbol("z");
    let x0 = ops::pow(&z, &q(1, 5));
    let x1 = sqrt(&n(2));
    let x2 = sqrt(&n(5));
    let x3 = sqrt(&(n(5) - &x2));
    let x4 = &i * &x2;
    let x5 = &x4 + &i;
    let x6 = &i * &x0 / 4;
    let x7 = &x1 * sqrt(&(&x2 + 5));
    let sol = [
        x0,
        -&x6 * (&x1 * &x3 - &x5),
        &x6 * (&x1 * &x3 + &x5),
        -&x6 * (&x4 + &x7 - &i),
        &x6 * (-&x4 + &x7 + &i),
    ];
    let res = rs.map(|r| {
        let (re, im) = r.as_real_imag();
        let value = crate::py::PyDict::from_iter([(z.clone(), re + &i * im)]);
        sol.each_ref().map(|e| simplified(&e.xreplace(&value)))
    });
    let res_n = res.each_ref().map(|v| v.each_ref().map(float));
    let res = res.map(|v| v.map(|e| simplified(&e)));

    let (r1, r1_n) = (&res[0][0], &res_n[0][0]);
    let real = |j: &usize| is_zero(&call(C::Im, vec![r1_n * &res_n[3][*j]]));
    let Some(j) = (0..5).find(real) else {
        not_ported("roots_quintic without the fourth resolvent")
    };
    let r4 = &res[3][j];

    // Now we have various Res values. Each will be a list of five
    // values. We have to pick one r value from those five for each Res
    let u = float(&(&quintic_q(&quintic) * q(-25, 2)));
    let v = float(&(quintic.at(tables::C, &theta) / (n(2) * &d * &big)));
    let test_plus = float(&(&u + &v * &delta * sqrt(&n(5))));
    let test_minus = float(&(&u - &v * &delta * sqrt(&n(5))));

    // Evaluated numbers suffixed with _n
    // We will use evaluated numbers for calculation. Much faster.
    let r4_n = float(r4);
    let square = |e: &Expr| ops::pow(e, &n(2));
    let fits = |(i, j): &(usize, usize)| {
        let (r2, r3) = (&res_n[1][*i], &res_n[2][*j]);
        is_zero(&float(
            &(r1_n * square(r2) + &r4_n * square(r3) - &test_plus),
        )) && is_zero(&float(
            &(r3 * square(r1_n) + r2 * square(&r4_n) - &test_minus),
        ))
    };
    let pairs = (0..5).flat_map(|i| (0..5).map(move |j| (i, j)));
    let Some((i2, i3)) = pairs.into_iter().find(fits) else {
        return none; // fall back to normal solve
    };
    let (r2, r3) = (&res[1][i2], &res[2][i3]);

    // Now, we have r's so we can get roots
    let [z1, z2, z3, z4] = &zeta;
    let mut roots = vec![
        (r1 + r2 + r3 + r4) / 5,
        (r1 * z4 + r2 * z3 + r3 * z2 + r4 * z1) / 5,
        (r1 * z3 + r2 * z1 + r3 * z4 + r4 * z2) / 5,
        (r1 * z2 + r2 * z4 + r3 * z1 + r4 * z3) / 5,
        (r1 * z1 + r2 * z2 + r3 * z3 + r4 * z4) / 5,
    ];
    // Now check if solutions are distinct
    let mut saw: Vec<Expr> = vec![];
    for r in &roots {
        let r = evalf(r, 2);
        if saw.contains(&r) {
            // Roots were identical. Abort, return []
            // and fall back to usual solve
            return vec![];
        }
        saw.push(r);
    }
    // Restore to original equation where coeff_4 is nonzero
    if c4.truthy() {
        roots = roots.iter().map(|x| x - c4 / 5).collect();
    }
    roots
}

fn quintic_q(quintic: &Quintic) -> Expr {
    Expr::from_rational(&quintic.0[1])
}
