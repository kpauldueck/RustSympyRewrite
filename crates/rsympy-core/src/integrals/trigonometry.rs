//! `sympy.integrals.trigonometry`: `sin(a*x)**n * cos(a*x)**m` for integers
//! `n` and `m`.

use rsympy_num::Int;

use crate::basic::Pattern;
use crate::expr::{Expr, WildProperty};
use crate::functions::piecewise::piecewise;
use crate::functions::{call, cos, sin};
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::power::pow;
use crate::relational::unequality;
use crate::symbol::{dummy, wild_with};

use super::engine::{IntegrateHints, integrate_1};

fn int(i: impl Into<Int>) -> Expr {
    Expr::integer(i)
}

/// `f**n` for an integer `n`.
fn power(f: &Expr, n: &Int) -> Expr {
    pow(f, &int(n.clone()))
}

fn integrate(f: &Expr, x: &Expr) -> Expr {
    integrate_1(f, x, &IntegrateHints::default())
}

/// `trigintegrate(f, x, conds)`; `conds` is "piecewise" by default.
pub fn trigintegrate(f: &Expr, x: &Expr, conds: &str) -> Option<Expr> {
    // _pat_sincos(x)
    let exclude = || vec![Pattern::Expr(x.clone())];
    let wa = wild_with("a", exclude(), vec![], &[]);
    let integer = || {
        vec![WildProperty::new("_integer_instance", |n: &Expr| {
            n.is_Integer()
        })]
    };
    let wn = wild_with("n", exclude(), integer(), &[]);
    let wm = wild_with("m", exclude(), integer(), &[]);
    let ax = ops::mul(&wa, x);
    let pat = ops::mul(&pow(&sin(&ax), &wn), &pow(&cos(&ax), &wm));

    let f = f.rewrite("sincos");
    let m = f.match_(&pat)?;
    let found = m;
    let get = |w: &Expr| found.get(w).expect("a wild of the pattern").clone();
    let (n, m) = (get(&wn).p(), get(&wm).p());

    if n.is_zero() && m.is_zero() {
        return Some(x.clone());
    }
    let a = get(&wa);
    let zz = if n.is_zero() { x.clone() } else { s::zero() };
    let with_condition = |fx: Expr| {
        if conds == "piecewise" {
            piecewise(vec![
                (fx, unequality(&a, &s::zero())),
                (zz.clone(), s::true_()),
            ])
        } else {
            fx
        }
    };
    let two = Int::from(2);
    let half = |n: Int| n.floor_div(&two).expect("two is not zero");

    if n.is_odd() || m.is_odd() {
        let u = dummy(Some("u"), &[]);
        let (mut n_, mut m_) = (n.is_odd(), m.is_odd());
        // take smallest n or m -- to choose simplest substitution
        if n_ && m_ {
            // Make sure to choose the positive one
            // otherwise an incorrect integral can occur.
            let (np, mp) = (n > Int::ZERO, m > Int::ZERO);
            n_ = match (np, mp) {
                (false, true) => false,
                (true, false) => true,
                // Both are negative so choose the smallest n or m
                // in absolute value for simplest substitution.
                (false, false) => n > m,
                // Both n and m are odd and positive
                (true, true) => n < m,
            };
            m_ = !n_;
        }
        //  n      m       u=C        (n-1)/2    m
        // S(x) * C(x) dx  --> -(1-u^2)       * u  du
        let co = ops::sub(&s::one(), &power(&u, &two));
        let (ff, uu) = if n_ {
            let p = ops::neg(&power(&co, &half(&n - &Int::ONE)));
            (ops::mul(&p, &power(&u, &m)), cos(&ops::mul(&a, x)))
        } else {
            debug_assert!(m_);
            let p = power(&co, &half(&m - &Int::ONE));
            (ops::mul(&power(&u, &n), &p), sin(&ops::mul(&a, x)))
        };
        let fi = integrate(&ff, &u); // XXX cyclic deps
        let fx = fi.subs(&u, &uu);
        return Some(with_condition(ops::div(&fx, &a)));
    }

    // n & m are both even
    let (sx, cx) = (sin(x), cos(x));
    let n_ = n.abs() > m.abs();
    let m_ = m.abs() > n.abs();
    let one = Int::ONE;
    // Rational(-1, m + 1)*cos(x)**(m + 1)*sin(x)**(n - 1) +
    // Rational(n - 1, m + 1)*rest(cos(x)**(m + 2)*sin(x)**(n - 2))
    let raise_m = |rest: &dyn Fn(&Expr) -> Expr| {
        let (m1, n1) = (&m + &one, &n - &one);
        let first = ops::mul(
            &ops::mul(&Expr::rational(-1, m1.clone()), &power(&cx, &m1)),
            &power(&sx, &n1),
        );
        let g = ops::mul(&power(&cx, &(&m + &two)), &power(&sx, &(&n - &two)));
        ops::add(&first, &ops::mul(&Expr::rational(n1, m1), &rest(&g)))
    };
    let raise_n = |rest: &dyn Fn(&Expr) -> Expr| {
        let (n1, m1) = (&n + &one, &m - &one);
        let first = ops::mul(
            &ops::mul(&Expr::rational(1, n1.clone()), &power(&cx, &m1)),
            &power(&sx, &n1),
        );
        let g = ops::mul(&power(&cx, &(&m - &two)), &power(&sx, &(&n + &two)));
        ops::add(&first, &ops::mul(&Expr::rational(m1, n1), &rest(&g)))
    };
    let again = |g: &Expr| {
        trigintegrate(g, x, "piecewise").expect("a product of powers of sin and cos")
    };
    // sum((-1)**i * binomial(k//2, i) * pow_integrate(l + 2*i, x))
    let binomial_sum = |k: &Int, l: &Int, pow_integrate: fn(&Int, &Expr) -> Expr| {
        let h = half(k.clone());
        let top = h
            .as_i64()
            .unwrap_or_else(|| crate::error::not_ported("trigintegrate of such a power"));
        let mut res = s::zero();
        for i in 0..=top {
            let b = call(C::Binomial, vec![int(h.clone()), int(i)]);
            let c = ops::mul(&power(&s::negative_one(), &Int::from(i)), &b);
            let p = pow_integrate(&(l + &Int::from(2 * i)), x);
            res = ops::add(&res, &ops::mul(&c, &p));
        }
        res
    };
    let res = if n_ {
        //  2k         2 k             i             2i
        // C   = (1 - S )  = sum(i, (-) * B(k, i) * S  )
        if m > Int::ZERO {
            binomial_sum(&m, &n, sin_pow_integrate)
        } else if m.is_zero() {
            sin_pow_integrate(&n, x)
        } else {
            // m < 0 , |n| > |m|
            raise_m(&again)
        }
    } else if m_ {
        //  2k         2 k            i             2i
        // S   = (1 - C ) = sum(i, (-) * B(k, i) * C  )
        if n > Int::ZERO {
            //      / /    /
            binomial_sum(&n, &m, cos_pow_integrate)
        } else if n.is_zero() {
            cos_pow_integrate(&m, x)
        } else {
            // n < 0 , |m| > |n|
            raise_n(&again)
        }
    } else if m == n {
        // Substitute sin(2*x)/2 for sin(x)*cos(x) and then Integrate.
        let sin2 = sin(&ops::mul(&int(2), x));
        integrate(&power(&ops::mul(&sin2, &s::half()), &m), x)
    } else if n < Int::ZERO {
        // m == -n: Same as the scheme described above.
        // the function argument to integrate in the end will
        // be 1, this cannot be integrated by trigintegrate.
        // Hence use sympy.integrals.integrate.
        raise_n(&|g| integrate(g, x))
    } else {
        raise_m(&|g| integrate(g, x))
    };
    let fx = ops::div(&res.subs(x, &ops::mul(&a, x)), &a);
    Some(with_condition(fx))
}

/// `_sin_pow_integrate(n, x)`.
fn sin_pow_integrate(n: &Int, x: &Expr) -> Expr {
    pow_integrate(n, x, true)
}

/// `_cos_pow_integrate(n, x)`.
fn cos_pow_integrate(n: &Int, x: &Expr) -> Expr {
    pow_integrate(n, x, false)
}

/// The integral of `sin(x)**n` or `cos(x)**n` by the reduction formula,
/// which raises or lowers `n` by 2.
fn pow_integrate(n: &Int, x: &Expr, of_sin: bool) -> Expr {
    let (f, g) = if of_sin {
        (sin(x), cos(x))
    } else {
        (cos(x), sin(x))
    };
    let (one, two) = (Int::ONE, Int::from(2));
    let sign = if of_sin { -1 } else { 1 };
    // Rational(c, d)*g*f**p + Rational(num, d)*pow_integrate(next)
    let step = |c: i64, d: Int, p: Int, num: Int, next: Int| {
        let first = ops::mul(&ops::mul(&Expr::rational(c, d.clone()), &g), &power(&f, &p));
        let rest = pow_integrate(&next, x, of_sin);
        ops::add(&first, &ops::mul(&Expr::rational(num, d), &rest))
    };
    if *n > Int::ZERO {
        if *n == one {
            // Recursion break
            return if of_sin { ops::neg(&g) } else { g };
        }
        // n > 0
        return step(sign, n.clone(), n - &one, n - &one, n - &two);
    }
    if *n < Int::ZERO {
        if *n == Int::NEG_ONE {
            // Make sure this does not come back here again.
            // Recursion breaks here or at n==0.
            return trigintegrate(&ops::div(&s::one(), &f), x, "piecewise")
                .expect("a power of sin or cos");
        }
        // n < 0
        return step(-sign, n + &one, n + &one, n + &two, n + &two);
    }
    // n == 0
    // Recursion break.
    x.clone()
}
