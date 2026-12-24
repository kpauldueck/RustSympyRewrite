//! `roots_quintic` of `sympy.polys.polyroots`: the roots of a solvable
//! quintic after D. S. Dummit, with `sympy.polys.polyquinticconst`.

use rsympy_num::Rational;

use super::options::Options;
use super::poly::{Poly, coefficients};
use super::polytools::cancel;
use super::rationaltools::together;
use crate::error::not_ported;
use crate::evalf::evalf;
use crate::expr::Expr;
use crate::functions::im;
use crate::functions::misc::sqrt as sqrt_with;
use crate::generated_quintic::{A, B1, B2, B3, B4, C, F, F20, O, Table};
use crate::numbers::{float_from_f64, s};
use crate::numerically::{Tol, comp};
use crate::ops;
use crate::powsimp::{Combine, powsimp};
use crate::symbol::symbol;

fn sqrt(e: &Expr) -> Expr {
    sqrt_with(e, None)
}

fn sqrt_of(n: i64) -> Expr {
    sqrt(&Expr::integer(n))
}

fn q(p: i64, q: i64) -> Expr {
    Expr::rational(p, q)
}

fn quotient(a: &Rational, b: &Rational) -> Rational {
    Rational::new(a.numer() * b.denom(), a.denom() * b.numer()).expect("F and d are not 0")
}

/// `PolyQuintic(f)`, for `x**5 + p*x**3 + q*x**2 + r*x + s`.
struct PolyQuintic([Rational; 4]);

impl PolyQuintic {
    /// The values of the coefficients of a table, the leading one first.
    fn coeffs(&self, table: Table) -> Vec<Rational> {
        let term = |c: i64, m: &[u32; 4]| {
            self.0.iter().zip(m).fold(Rational::from(c), |t, (b, e)| {
                (0..*e).fold(t, |t, _| &t * b)
            })
        };
        let sum = |terms: &&[(i64, [u32; 4])]| {
            terms
                .iter()
                .fold(Rational::from(0), |sum, (c, m)| &sum + &term(*c, m))
        };
        table.iter().map(sum).collect()
    }

    /// `Poly(table, x).eval(theta)`
    fn at(&self, table: Table, theta: &Rational) -> Rational {
        let zero = Rational::from(0);
        let coeffs = self.coeffs(table);
        coeffs.iter().fold(zero, |v, c| &(&v * theta) + c)
    }

    fn f(&self) -> Rational {
        self.coeffs(F).remove(0)
    }

    fn f20(&self) -> Poly {
        let coeffs = self.coeffs(F20);
        let coeffs: Vec<Expr> = coeffs.iter().map(Expr::from_rational).collect();
        // (Poly(f20, x) finds the domain ZZ or QQ)
        let opt = Options::with_gens(&[symbol("x")]);
        let (dom, v) = coefficients(coeffs.iter(), &opt);
        Poly::from_list(v, &dom, &opt)
    }
}

/// `PolyQuintic.zeta`: the fifth roots of unity but 1.
fn zeta() -> [Expr; 4] {
    let s5 = sqrt_of(5);
    let i = s::imaginary_unit();
    let plus = &i * sqrt(&(&s5 / 8 + q(5, 8)));
    let minus = &i * sqrt(&(-&s5 / 8 + q(5, 8)));
    [
        q(-1, 4) + &s5 / 4 + &plus,
        -&s5 / 4 - q(1, 4) + &minus,
        -&s5 / 4 - q(1, 4) - &minus,
        q(-1, 4) + &s5 / 4 - &plus,
    ]
}

/// `_quintic_simplify(expr)`
fn simplify(e: &Expr) -> Expr {
    together(&cancel(&powsimp(e, Combine::All)), false, true)
}

fn n(e: &Expr) -> Expr {
    evalf(e, 15)
}

/// `[factor(i) for i in _vsolve(x**5 - z, x)]`, hard-coded in SymPy too.
fn fifth_roots(z: &Expr) -> [Expr; 5] {
    let i = s::imaginary_unit();
    let x0 = ops::pow(z, &q(1, 5));
    let x1 = sqrt_of(2);
    let x2 = sqrt_of(5);
    let x3 = sqrt(&(Expr::integer(5) - &x2));
    let x4 = &i * &x2;
    let x5 = &x4 + &i;
    let x6 = &i * &x0 / 4;
    let x7 = &x1 * sqrt(&(&x2 + 5));
    let x13 = &x1 * &x3;
    [
        x0,
        -&x6 * (&x13 - &x5),
        &x6 * (&x13 + &x5),
        -&x6 * (&x4 + &x7 - &i),
        &x6 * (-&x4 + &x7 + &i),
    ]
}

/// `roots_quintic(f)`
pub(super) fn roots_quintic(f: &Poly) -> Vec<Expr> {
    let coeffs: Option<Vec<Rational>> = f.all_coeffs().iter().map(Expr::as_rational).collect();
    let Some(coeffs) = coeffs else {
        return vec![];
    };
    // Cancel coeff_4 to form x^5 + px^3 + qx^2 + rx + s
    let monic = f.mul_ground_expr(&ops::div(&s::one(), &f.lc()));
    let coeff_4 = Expr::from_rational(&quotient(&coeffs[1], &coeffs[0]));
    let x = f.generator();
    let shifted = monic.as_expr().subs(x, &(x - &coeff_4 / 5));
    let f = Poly::with_gens(&shifted, &f.gens);
    if !f.rep.is_irreducible() {
        return vec![];
    }
    let c = |n: i64| f.nth(&[n]).as_rational().expect("a Rational");
    let quintic = PolyQuintic([c(3), c(2), c(1), c(0)]);
    // Check if f20 has linear factors over domain Z
    let f20 = quintic.f20();
    if f20.rep.is_irreducible() {
        return vec![];
    }
    // Now, we know that f is solvable
    let factors = f20.factor_list().1;
    let Some((linear, _)) = factors.iter().find(|(g, _)| g.degree(0) == Some(1)) else {
        not_ported("roots_quintic: a resolvent without a linear factor");
    };
    let theta = quotient(
        &-linear.nth(&[0]).as_rational().expect("a Rational"),
        &linear.nth(&[1]).as_rational().expect("a Rational"),
    );
    let d = f.discriminant().as_expr();
    let delta = sqrt(&d);
    let d = d.as_rational().expect("a Rational");
    let [z1, z2, z3, z4] = &zeta();

    let ff = quintic.f();
    let two_f = &Rational::from(2) * &ff;
    let at = |t: Table, den: &Rational| Expr::from_rational(&quotient(&quintic.at(t, &theta), den));
    let t1 = -at(B1, &two_f);
    let t2 = at(B2, &(&two_f * &d));
    let t3 = at(B3, &two_f);
    let t4 = at(B4, &(&two_f * &d));
    let tol = Tol::Number(float_from_f64(1e-10));
    let zero = s::zero();
    let close = |e: &Expr| comp(e, &zero, &tol).truthy();
    let alpha = &t1 + &t2 * &delta;
    let alpha_bar = &t1 - &t2 * &delta;
    let beta = &t3 + &t4 * &delta;
    let beta_bar = &t3 - &t4 * &delta;
    let square = |e: &Expr| ops::pow(e, &Expr::integer(2));

    let disc = square(&alpha) - Expr::integer(4) * &beta;
    let disc_bar = square(&alpha_bar) - Expr::integer(4) * &beta_bar;

    let l0 = at(A, &ff);
    let l1 = simplify(&((-&alpha + sqrt(&disc)) / 2));
    let l4 = simplify(&((-&alpha - sqrt(&disc)) / 2));
    let mut l2 = simplify(&((-&alpha_bar + sqrt(&disc_bar)) / 2));
    let mut l3 = simplify(&((-&alpha_bar - sqrt(&disc_bar)) / 2));

    let order = n(&at(O, &(&d * &ff)));
    let test = order * n(&delta) - (n(&l1) - n(&l4)) * (n(&l2) - n(&l3));
    // Comparing floats
    if !close(&test) {
        std::mem::swap(&mut l2, &mut l3);
    }

    // Now we have correct order of l's
    let big_r = |a: &Expr, b: &Expr, c: &Expr, d: &Expr| {
        // Simplifying improves performance a lot for exact expressions
        simplify(&(&l0 + a * z1 + b * z2 + c * z3 + d * z4)).as_real_imag()
    };
    let rs = [
        big_r(&l1, &l2, &l3, &l4),
        big_r(&l3, &l1, &l4, &l2),
        big_r(&l2, &l4, &l1, &l3),
        big_r(&l4, &l3, &l2, &l1),
    ];
    let z = symbol("z");
    let sol = fifth_roots(&z);
    let mut res: Vec<Vec<Expr>> = vec![];
    let mut res_n: Vec<Vec<Expr>> = vec![];
    for (re, im) in &rs {
        let value = re + s::imaginary_unit() * im;
        let rule = std::iter::once((z.clone(), value)).collect();
        let row: Vec<Expr> = sol.iter().map(|s| simplify(&s.xreplace(&rule))).collect();
        res_n.push(row.iter().map(n).collect());
        res.push(row.iter().map(simplify).collect());
    }
    let (r1, r1_n) = (&res[0][0], &res_n[0][0]);
    let Some(i) = (0..5).find(|&i| close(&im(&(r1_n * &res_n[3][i])))) else {
        not_ported("roots_quintic: no matching fifth root (UnboundLocalError)");
    };
    let (r4, r4_n) = (&res[3][i], n(&res[3][i]));

    // Now we have various Res values. Each will be a list of five
    // values. We have to pick one r value from those five for each Res
    let u = n(&(f.nth(&[2]) * q(-25, 2)));
    let v = n(&at(C, &(&two_f * &d)));
    let part = &v * &delta * sqrt_of(5);
    let testplus = n(&(&u + &part));
    let testminus = n(&(&u - &part));

    // We will use evaluated numbers for calculation. Much faster.
    let pair = (0..25).map(|k| (k / 5, k % 5)).find(|&(i, j)| {
        let (r2, r3) = (&res_n[1][i], &res_n[2][j]);
        close(&n(&(r1_n * square(r2) + &r4_n * square(r3) - &testplus)))
            && close(&n(&(r3 * square(r1_n) + r2 * square(&r4_n) - &testminus)))
    });
    let Some((i, j)) = pair else {
        return vec![]; // fall back to normal solve
    };
    let (r2, r3) = (&res[1][i], &res[2][j]);

    // Now, we have r's so we can get roots
    let root = |a: &Expr, b: &Expr, c: &Expr, d: &Expr| (r1 * a + r2 * b + r3 * c + r4 * d) / 5;
    let result = vec![
        (r1 + r2 + r3 + r4) / 5,
        root(z4, z3, z2, z1),
        root(z3, z1, z4, z2),
        root(z2, z4, z1, z3),
        root(z1, z2, z3, z4),
    ];

    // Now check if solutions are distinct
    let mut saw: Vec<Expr> = vec![];
    for r in &result {
        let r = evalf(r, 2);
        if saw.contains(&r) {
            // Roots were identical. Abort, return []
            // and fall back to usual solve
            return vec![];
        }
        saw.push(r);
    }

    // Restore to original equation where coeff_4 is nonzero
    if coeff_4.truthy() {
        return result.iter().map(|x| x - &coeff_4 / 5).collect();
    }
    result
}
