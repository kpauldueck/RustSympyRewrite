//! The integer and rational polynomials of `sympy.polys.appellseqs` and
//! `sympy.polys.orthopolys` that `bernoulli`, `euler`, `genocchi`,
//! `chebyshevt` and `chebyshevu` evaluate to, and `named_poly(...)`'s
//! conversion to an expression. Coefficients are listed from degree 0 up.

use rsympy_num::{Int, Rational};

use crate::add::add;
use crate::expr::Expr;
use crate::mul::mul;
use crate::ops;

/// A dense polynomial over the rationals, constant term first.
pub type Coeffs = Vec<Rational>;

fn q(n: i64) -> Rational {
    Rational::from_int(Int::from(n))
}

/// `Poly.new(poly, x).as_expr()`: `expr_from_dict`, constant term first.
pub fn poly_expr(p: &[Rational], x: &Expr) -> Expr {
    let term = |(m, c): (usize, &Rational)| {
        let mut term = vec![Expr::from_rational(c)];
        if m > 0 {
            term.push(ops::pow(x, &Expr::integer(m as i64)));
        }
        mul(term)
    };
    add(p
        .iter()
        .enumerate()
        .filter(|(_, c)| !c.is_zero())
        .map(term)
        .collect())
}

/// `dup_integrate(dup_mul_ground(p, i), 1)`.
fn integrate(p: &[Rational], i: i64) -> Coeffs {
    let mut out = vec![q(0)];
    out.extend(p.iter().enumerate().map(|(k, c)| {
        let f = Rational::new(Int::from(i), Int::from(k as i64 + 1)).expect("k + 1 > 0");
        c * &f
    }));
    out
}

fn eval_at(p: &[Rational], x: &Rational) -> Rational {
    p.iter().rev().fold(q(0), |acc, c| &(&acc * x) + c)
}

/// `dup_bernoulli(n)`.
pub fn bernoulli(n: i64) -> Coeffs {
    if n < 1 {
        return vec![q(1)];
    }
    let half = Rational::new(Int::ONE, Int::from(2)).expect("2 != 0");
    let mut p = vec![-&half, q(1)];
    for i in 2..=n {
        p = integrate(&p, i);
        if i % 2 == 0 {
            let two = Int::from(2);
            let c = Rational::new(two.pow(i as u64 - 1), &two.pow(i as u64) - 1).expect("i > 0");
            p[0] = &p[0] - &(&eval_at(&p, &half) * &c);
        }
    }
    p
}

/// `dup_genocchi(n)`.
pub fn genocchi(n: i64) -> Coeffs {
    if n < 1 {
        return vec![];
    }
    let mut p = vec![q(-1)];
    for i in 2..=n {
        p = integrate(&p, i);
        if i % 2 == 0 {
            let half = eval_at(&p, &q(1))
                .numer()
                .floor_div(&Int::from(2))
                .expect("2 != 0");
            p[0] = &p[0] - &Rational::from_int(half);
        }
    }
    p
}

/// `dup_euler(n)`.
pub fn euler(n: i64) -> Coeffs {
    let c = Rational::new(Int::from(-1), Int::from(n + 1)).expect("n >= 0");
    genocchi(n + 1).iter().map(|t| t * &c).collect()
}

/// `p_n = 2*x*p_(n-1) - p_(n-2)` with `p_0 = 1` and `p_1 = first*x`.
fn chebyshev(n: i64, first: i64) -> Coeffs {
    let (mut m2, mut m1) = (vec![q(1)], vec![q(0), q(first)]);
    if n < 1 {
        return m2;
    }
    for _ in 2..=n {
        let mut next = vec![q(0)];
        next.extend(m1.iter().map(|c| c * &q(2)));
        for (a, b) in next.iter_mut().zip(&m2) {
            *a = &*a - b;
        }
        m2 = std::mem::replace(&mut m1, next);
    }
    m1
}

/// `dup_chebyshevt(n)`.
pub fn chebyshevt(n: i64) -> Coeffs {
    chebyshev(n, 1)
}

/// `dup_chebyshevu(n)`.
pub fn chebyshevu(n: i64) -> Coeffs {
    chebyshev(n, 2)
}
