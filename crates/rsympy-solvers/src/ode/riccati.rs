//! `sympy.solvers.ode.riccati`: rational solutions of Riccati equations
//! `f'(x) = b0(x) + b1(x)*f(x) + b2(x)*f(x)**2` with rational coefficients.

use std::cell::RefCell;
use std::rc::Rc;

use rsympy_core::basic::{Pattern, atoms};
use rsympy_core::error::{ErrorKind, not_ported, raise};
use rsympy_core::expr::Expr;
use rsympy_core::functions;
use rsympy_core::parsing::Obj;
use rsympy_core::parsing::eval::{Args, sympify_expr};
use rsympy_core::py::PyDict;
use rsympy_core::simptools::{collect, count_ops};
use rsympy_core::symbol::dummy;
use rsympy_core::{ClassId as C, Tag, add::add, s};

use super::need_single::{Poly, cancel, cancel_extension, linsolve, together};
use super::ode::expand;
use super::single::{coeff, diff_n, dummy_named, eq, exp, integral, inv, sqrt};
use crate::deutils::{doit, expr_arg};

/// `riccati_normal(w, x, b1, b2)`: the solution `w` of a Riccati equation
/// turned into one of the equation's normal form.
pub fn riccati_normal(w: &Expr, x: &Expr, b1: &Expr, b2: &Expr) -> Expr {
    -b2 * w - b2.diff(x) / (Expr::integer(2) * b2) - b1 / 2
}

/// The part of [`riccati_inverse_normal`] that does not depend on the
/// solution.
fn inverse_normal_bp(x: &Expr, b1: &Expr, b2: &Expr) -> Expr {
    let two = Expr::integer(2);
    -b2.diff(x) / (&two * b2.powi(2)) - b1 / (two * b2)
}

/// `riccati_inverse_normal(y, x, b1, b2, bp)`: the opposite of
/// [`riccati_normal`].
pub fn riccati_inverse_normal(y: &Expr, x: &Expr, b1: &Expr, b2: &Expr, bp: Option<&Expr>) -> Expr {
    // bp is the expression which is independent of the solution
    // and hence, it need not be computed again
    let bp = bp.map_or_else(|| inverse_normal_bp(x, b1, b2), Expr::clone);
    // w(x) = -y(x)/b2(x) - b2'(x)/(2*b2(x)^2) - b1(x)/(2*b2(x))
    -y / b2 + bp
}

/// `a(x)` of the normal form `f'(x) + f(x)^2 = a(x)`.
fn normal_a(x: &Expr, b0: &Expr, b1: &Expr, b2: &Expr) -> Expr {
    let two = Expr::integer(2);
    let db2 = b2.diff(x);
    -b0 * b2 + b1.powi(2) / 4 - b1.diff(x) / 2
        + Expr::integer(3) * db2.powi(2) / (Expr::integer(4) * b2.powi(2))
        + b1 * db2 / (&two * b2)
        - diff_n(b2, x, 2) / (two * b2)
}

/// `riccati_reduced(eq, f, x)`: the normal form of the equation; `None` for
/// `False`, if it is not a Riccati equation. `fx` is `f(x)`.
pub fn riccati_reduced(eqn: &Expr, fx: &Expr, x: &Expr) -> Option<Expr> {
    // If equation is not a Riccati ODE, exit
    // Using the rational functions, find the expression for a(x)
    let [b0, b1, b2] = match_riccati(eqn, fx, x)?;
    let a = normal_a(x, &b0, &b1, &b2);
    // Normal form of Riccati ODE is f'(x) + f(x)^2 = a(x)
    Some(fx.diff(x) + fx.powi(2) - a)
}

/// `linsolve_dict(eq, syms)`: the solution of `linsolve` as a dict, empty
/// for none.
fn linsolve_dict(eqs: &[Expr], syms: &[Expr]) -> PyDict<Expr, Expr> {
    match linsolve(eqs, syms) {
        Some(sol) => syms.iter().cloned().zip(sol).collect(),
        None => PyDict::new(),
    }
}

/// `match_riccati(eq, f, x)`: `[b0, b1, b2]`; `None` for `(False, [])`.
/// `fx` is `f(x)`.
pub fn match_riccati(eqn: &Expr, fx: &Expr, x: &Expr) -> Option<[Expr; 3]> {
    let on_fx = |e: &Expr| collect(e, std::slice::from_ref(fx), None, false);
    // Group terms based on f(x)
    let mut eqn = eqn.clone();
    if eqn.is_cls(C::Equality) {
        eqn = eqn.arg(0) - eqn.arg(1);
    }
    let eqn = on_fx(&expand(&eqn));
    let df = fx.diff(x);
    let cf = coeff(&eqn, &df);

    // There must be an f(x).diff(x) term.
    // eq must be an Add object since we are using the expanded
    // equation and it must have atleast 2 terms (b2 != 0)
    if cf == s::zero() || !eqn.is_Add() {
        return None;
    }
    // Divide all coefficients by the coefficient of f(x).diff(x)
    // and add the terms again to get the same equation
    let terms = eqn.args().iter().map(|t| cancel(&(t / &cf))).collect();
    let eqn = on_fx(&add(terms));

    // Match the equation with the pattern
    let f2 = fx.powi(2);
    let b1 = -coeff(&eqn, fx);
    let b2 = -coeff(&eqn, &f2);
    let b0 = expand(&(df - &b1 * fx - &b2 * f2 - &eqn));
    let funcs = [b0, b1, b2];

    // Check if coefficients are not symbols and floats
    let odd = |e: &Expr| {
        atoms(e, &[Pattern::Tag(Tag::Symbol)]).len() > 1
            || !atoms(e, &[Pattern::Class(C::Float)]).is_empty()
    };
    if funcs.iter().any(odd) {
        return None;
    }

    // If b_0(x) contains f(x), it is not a Riccati ODE
    let xs = std::slice::from_ref(x);
    if !atoms(&funcs[0], &[Pattern::type_of(fx)]).is_empty()
        || funcs[2] == s::zero()
        || !funcs
            .iter()
            .all(|b| b.is_rational_function(xs) == Some(true))
    {
        return None;
    }
    Some(funcs)
}

/// The degree of a polynomial that is not zero.
fn degree(p: &Poly) -> i64 {
    p.degree()
        .unwrap_or_else(|| not_ported("the degree -oo of the zero polynomial"))
}

/// `val_at_inf(num, den, x)`.
fn val_at_inf(num: &Poly, den: &Poly) -> i64 {
    // Valuation of a rational function at oo = deg(denom) - deg(numer)
    degree(den) - degree(num)
}

/// `check_necessary_conds(val_inf, muls)`: the necessary conditions for a
/// rational solution.
pub fn check_necessary_conds(val_inf: i64, muls: &[i64]) -> bool {
    (val_inf >= 2 || (val_inf <= 0 && val_inf.rem_euclid(2) == 0))
        && muls
            .iter()
            .all(|&mul| mul == 1 || (mul.rem_euclid(2) == 0 && mul >= 2))
}

/// `inverse_transform_poly(num, den, x)`: `num/den` with `1/x` for `x`.
fn inverse_transform_poly(num: &Poly, den: &Poly, x: &Expr) -> (Poly, Poly) {
    // Declare for reuse
    let one = Poly::new(&s::one(), x);
    let xpoly = Poly::new(x, x);

    // Check if degree of numerator is same as denominator
    let pwr = val_at_inf(num, den);
    let (mut num, mut den) = (num.clone(), den.clone());
    if pwr >= 0 {
        // Denominator has greater degree. Substituting x with
        // 1/x would make the extra power go to the numerator
        if num.expr() != s::zero() {
            num = num.transform(&one, &xpoly).mul_expr(&x.powi(pwr));
            den = den.transform(&one, &xpoly);
        }
    } else {
        // Numerator has greater degree. Substituting x with
        // 1/x would make the extra power go to the denominator
        num = num.transform(&one, &xpoly);
        den = den.transform(&one, &xpoly).mul_expr(&x.powi(-pwr));
    }
    num.cancel(&den)
}

/// `limit_at_inf(num, den, x)`: the limit of `num/den` at `oo`.
fn limit_at_inf(num: &Poly, den: &Poly) -> Expr {
    // pwr = degree(num) - degree(den)
    let pwr = -val_at_inf(num, den);
    // Numerator has a greater degree than denominator
    // Limit at infinity would depend on the sign of the
    // leading coefficients of numerator and denominator
    if pwr > 0 {
        s::infinity() * functions::sign(&(num.lc() / den.lc()))
    // Degree of numerator is equal to that of denominator
    // Limit at infinity is just the ratio of leading coeffs
    } else if pwr == 0 {
        num.lc() / den.lc()
    // Degree of numerator is less than that of denominator
    // Limit at infinity is just 0
    } else {
        s::zero()
    }
}

/// The two roots `(1 +- sqrt(1 + 4*r))/2` that cases 1 and 6 choose from.
fn half_roots(r: &Expr) -> Vec<Vec<Expr>> {
    let one = s::one();
    if *r != Expr::rational(-1, 4) {
        let root = sqrt(&(&one + Expr::integer(4) * r));
        return vec![vec![(&one + &root) / 2], vec![(one - root) / 2]];
    }
    vec![vec![s::half()]]
}

/// `construct_c_case_1(num, den, x, pole)`
fn construct_c_case_1(num: &Poly, den: &Poly, x: &Expr, pole: &Expr) -> Vec<Vec<Expr>> {
    // Find the coefficient of 1/(x - pole)**2 in the
    // Laurent series expansion of a(x) about pole.
    let square = Poly::extension(&(x - pole).powi(2), x);
    let (num1, den1) = num.mul(&square).cancel(den);
    let r = num1.subs(x, pole) / den1.subs(x, pole);

    // If multiplicity is 2, the coefficient to be added
    // in the c-vector is c = (1 +- sqrt(1 + 4*r))/2
    half_roots(&r)
}

/// A Laurent series, `{power: coefficient}`.
type Series = PyDict<i64, Expr>;

fn at(ser: &Series, i: i64) -> Expr {
    match ser.get(&i) {
        Some(e) => e.clone(),
        None => raise(ErrorKind::KeyError, i.to_string()),
    }
}

/// `list[i]`, from the end for a negative index.
fn index(v: &[Expr], i: i64) -> usize {
    let n = if i < 0 { i + v.len() as i64 } else { i };
    usize::try_from(n)
        .ok()
        .filter(|n| *n < v.len())
        .unwrap_or_else(|| raise(ErrorKind::IndexError, "list index out of range"))
}

/// `[plus, minus]` if they differ. For equal ones SymPy returns the bare
/// vector, whose items `product` would then take for vectors.
fn both(plus: Vec<Expr>, minus: Vec<Expr>) -> Vec<Vec<Expr>> {
    if plus == minus {
        not_ported("riccati: equal coefficient vectors for both signs");
    }
    vec![plus, minus]
}

/// `construct_c_case_2(num, den, x, pole, mul)`
fn construct_c_case_2(num: &Poly, den: &Poly, x: &Expr, pole: &Expr, mul: i64) -> Vec<Vec<Expr>> {
    // Generate the coefficients using the recurrence
    // relation mentioned in (5.14) in the thesis (Pg 80)

    // r_i = mul/2
    let ri = mul / 2;

    // Find the Laurent series coefficients about the pole
    let ser = rational_laurent_series(num, den, x, pole, mul, 6);

    // Start with an empty memo to store the coefficients
    // This is for the plus case
    let mut cplus = vec![s::zero(); ri as usize];

    // Base Case
    let last = index(&cplus, ri - 1);
    cplus[last] = sqrt(&at(&ser, 2 * ri));

    // Iterate backwards to find all coefficients
    let two = Expr::integer(2);
    let mut s_ = ri - 1;
    let mut sm = s::zero();
    let range = (1..ri).rev();
    for i in range {
        s_ = i;
        sm = s::zero();
        for j in s_ + 1..ri {
            sm = sm + &cplus[index(&cplus, j - 1)] * &cplus[index(&cplus, ri + s_ - j - 1)];
        }
        if s_ != 1 {
            let i = index(&cplus, s_ - 1);
            cplus[i] = (at(&ser, ri + s_) - &sm) / (&two * &cplus[last]);
        }
    }

    // Memo for the minus case
    let mut cminus: Vec<Expr> = cplus.iter().map(|x| -x).collect();

    // Find the 0th coefficient in the recurrence
    let r = Expr::integer(ri);
    let first = |c: &[Expr]| (at(&ser, ri + s_) - &sm - &r * &c[last]) / (&two * &c[last]);
    cplus[0] = first(&cplus);
    cminus[0] = first(&cminus);

    // Add both the plus and minus cases' coefficients
    both(cplus, cminus)
}

/// `construct_c(num, den, x, poles, muls)`: the coefficients to choose from
/// for each pole.
fn construct_c(
    num: &Poly,
    den: &Poly,
    x: &Expr,
    poles: &[Expr],
    muls: &[i64],
) -> Vec<Vec<Vec<Expr>>> {
    poles
        .iter()
        .zip(muls)
        .map(|(pole, &mul)| match mul {
            // construct_c_case_3: if multiplicity is 1, the coefficient to be
            // added in the c-vector is 1 (no choice)
            1 => vec![vec![s::one()]],
            2 => construct_c_case_1(num, den, x, pole),
            _ => construct_c_case_2(num, den, x, pole, mul),
        })
        .collect()
}

/// `construct_d_case_4(ser, N)`
fn construct_d_case_4(ser: &Series, n: i64) -> Vec<Vec<Expr>> {
    // Initialize an empty vector
    let mut dplus = vec![s::zero(); (n + 2) as usize];
    let top = n as usize;
    // d_N = sqrt(a_{2*N})
    dplus[top] = sqrt(&at(ser, 2 * n));

    // Use the recurrence relations to find
    // the value of d_s
    let two = Expr::integer(2);
    let mut sm = s::zero();
    for s_ in (-1..n).rev() {
        sm = s::zero();
        for j in s_ + 1..n {
            sm = sm + &dplus[index(&dplus, j)] * &dplus[index(&dplus, n + s_ - j)];
        }
        if s_ != -1 {
            dplus[s_ as usize] = (at(ser, n + s_) - &sm) / (&two * &dplus[top]);
        }
    }

    // Coefficients for the case of d_N = -sqrt(a_{2*N})
    let mut dminus: Vec<Expr> = dplus.iter().map(|x| -x).collect();

    // The third equation in Eq 5.15 of the thesis is WRONG!
    // d_N must be replaced with N*d_N in that equation.
    // (s is -1 after the loop)
    let last = dplus.len() - 1;
    let end = |d: &[Expr]| (at(ser, n - 1) - Expr::integer(n) * &d[top] - &sm) / (&two * &d[top]);
    dplus[last] = end(&dplus);
    dminus[last] = end(&dminus);

    both(dplus, dminus)
}

/// `construct_d_case_5(ser)`
fn construct_d_case_5(ser: &Series) -> Vec<Vec<Expr>> {
    // d_0  = sqrt(a_0)
    let d0 = sqrt(&at(ser, 0));
    // d_(-1) = a_(-1)/(2*d_0)
    let last = at(ser, -1) / (Expr::integer(2) * &d0);
    let dplus = vec![d0, last];
    // Coefficients for the minus case are just the negative
    // of the coefficients for the positive case.
    let dminus = dplus.iter().map(|x| -x).collect();
    both(dplus, dminus)
}

/// `construct_d_case_6(num, den, x)`
fn construct_d_case_6(num: &Poly, den: &Poly, x: &Expr) -> Vec<Vec<Expr>> {
    // s_oo = lim x->0 1/x**2 * a(1/x) which is equivalent to
    // s_oo = lim x->oo x**2 * a(x)
    let s_inf = limit_at_inf(&Poly::new(&x.powi(2), x).mul(num), den);
    // d_(-1) = (1 +- sqrt(1 + 4*s_oo))/2
    half_roots(&s_inf)
}

/// `construct_d(num, den, x, val_inf)`: the coefficients to choose from at
/// `oo`.
fn construct_d(num: &Poly, den: &Poly, x: &Expr, val_inf: i64) -> Vec<Vec<Expr>> {
    let n = (-val_inf).div_euclid(2);
    // Multiplicity of oo as a pole
    let mul = (-val_inf).max(0);
    let ser = rational_laurent_series(num, den, x, &s::infinity(), mul, 1);

    match val_inf {
        ..0 => construct_d_case_4(&ser, n),
        0 => construct_d_case_5(&ser),
        _ => construct_d_case_6(num, den, x),
    }
}

/// `rational_laurent_series(num, den, x, r, m, n)`: the Laurent series of
/// `num/den` about `r`, a pole of multiplicity `m`, to at least `n` terms.
fn rational_laurent_series(num: &Poly, den: &Poly, x: &Expr, r: &Expr, m: i64, n: usize) -> Series {
    let one = Poly::extension(&s::one(), x);
    let (mut num, mut den) = (num.clone(), den.clone());
    let mut r = r.clone();

    if r == s::infinity() {
        // Series at x = oo is equal to first transforming
        // the function from x -> 1/x and finding the
        // series at x = 0
        (num, den) = inverse_transform_poly(&num, &den, x);
        r = s::zero();
    }

    if r.truthy() {
        // For an expansion about a non-zero point, a
        // transformation from x -> x + r must be made
        let shift = Poly::extension(&(x + &r), x);
        num = num.transform(&shift, &one);
        den = den.transform(&shift, &one);
    }

    // Remove the pole from the denominator if the series
    // expansion is about one of the poles
    (num, den) = num.mul_expr(&x.powi(m)).cancel(&den);

    // Equate coefficients for the first terms (base case)
    // (the degree -oo of a zero numerator is less than the other)
    let maxdegree = 1 + num.degree().unwrap_or(-1).max(degree(&den));
    let syms: Vec<Expr> = (0..maxdegree)
        .map(|i| dummy(Some(&format!("a{i}")), &[]))
        .collect();
    let reversed: Vec<Expr> = syms.iter().rev().cloned().collect();
    let diff = num.sub(&den.mul(&Poly::from_list(&reversed, x)));
    let mut coeff_diffs = diff.all_coeffs();
    coeff_diffs.reverse();
    coeff_diffs.truncate(maxdegree as usize);
    let Some(mut series) = linsolve(&coeff_diffs, &syms) else {
        raise(
            ErrorKind::ValueError,
            "not enough values to unpack (expected 1, got 0)",
        );
    };
    // Use the recursion relation for the rest
    let mut recursion = den.all_coeffs();
    recursion.reverse();
    let (div, rec_rhs) = recursion.split_first().expect("a coefficient");
    while series.len() < n {
        let terms = rec_rhs
            .iter()
            .enumerate()
            .map(|(n, c)| c * &series[index(&series, -1 - n as i64)]);
        let next_coeff = add(terms.collect()) / div;
        series.push(-next_coeff);
    }
    (0..).map(|i| m - i).zip(series).collect()
}

/// `compute_m_ybar(x, poles, choice, N)`: the degree `m` of the polynomial
/// solution, and the known part of the solution, for one choice of
/// coefficients.
pub(crate) fn compute_m_ybar(
    x: &Expr,
    poles: &[Expr],
    choice: &[&Vec<Expr>],
    n: i64,
) -> (Expr, Expr) {
    let end = choice.last().expect("the choice at oo");
    let mut m = Poly::extension(end.last().expect("a coefficient"), x);

    // Calculate the first (nested) summation for ybar
    // as given in Step 9 of the Thesis (Pg 82)
    let mut dybar = Vec::new();
    for (i, polei) in poles.iter().enumerate() {
        for (j, cij) in choice[i].iter().enumerate() {
            dybar.push(cij / (x - polei).powi(j as i64 + 1));
        }
        m = m.sub(&Poly::extension(&choice[i][0], x));
    }
    let mut ybar = add(dybar);

    // Calculate the second summation for ybar
    for i in 0..=n {
        ybar = ybar + &end[index(end, i)] * x.powi(i);
    }
    (m.expr(), ybar)
}

/// What `solve_aux_eq` finds.
enum AuxSolution {
    /// `m == 0`: what is left of the equation for `p(x) = 1`, 0 if that is a
    /// solution.
    One(Poly),
    /// The polynomial and its coefficients, none if it is no solution.
    Polynomial(Poly, PyDict<Expr, Expr>),
}

/// `solve_aux_eq(numa, dena, numy, deny, x, m)`: a polynomial solution of
/// degree `m` of the auxiliary equation.
fn solve_aux_eq(
    numa: &Poly,
    dena: &Poly,
    numy: &Poly,
    deny: &Poly,
    x: &Expr,
    m: usize,
) -> AuxSolution {
    // Assume that the solution is of the type
    // p(x) = C_0 + C_1*x + ... + C_{m-1}*x**(m-1) + x**m
    let psyms: Vec<Expr> = (0..m).map(|i| dummy(Some(&format!("C{i}")), &[])).collect();
    let psol = Poly::monic_over(&psyms, x);

    // Eq (5.16) in Thesis - Pg 81
    let inner = numy
        .diff()
        .mul(deny)
        .sub(&numy.mul(&deny.diff()))
        .add(&numy.pow(2));
    let mut auxeq = dena.mul(&inner).sub(&numa.mul(&deny.pow(2))).mul(&psol);
    if m >= 1 {
        let px = psol.diff();
        let two = numy.mul_expr(&Expr::integer(2));
        auxeq = auxeq.add(&px.mul(&two.mul(deny).mul(dena)));
        if m >= 2 {
            auxeq = auxeq.add(&px.diff().mul(&deny.pow(2).mul(dena)));
        }
    }
    if m != 0 {
        // m is a non-zero integer. Find the constant terms using undetermined coefficients
        let coeffs = linsolve_dict(&auxeq.all_coeffs(), &psyms);
        AuxSolution::Polynomial(psol, coeffs)
    } else {
        // m == 0 . Check if 1 (x**0) is a solution to the auxiliary equation
        AuxSolution::One(auxeq)
    }
}

/// `p, q = [Poly(e, x, extension=True) for e in e.together().as_numer_denom()]`
fn fraction_polys(e: &Expr, x: &Expr) -> (Poly, Poly) {
    let (n, d) = together(e).as_numer_denom();
    (Poly::extension(&n, x), Poly::extension(&d, x))
}

/// `remove_redundant_sols(sol1, sol2, x)`: the one of two solutions that is
/// a case of the other.
fn remove_redundant_sols(sol1: &Expr, sol2: &Expr, x: &Expr) -> Option<Expr> {
    // If y1 and y2 are redundant solutions, there is
    // some value of the arbitrary constant for which
    // they will be equal
    let symbols = |e: &Expr| atoms(e, &[Pattern::Tag(Tag::Symbol)]);
    let syms1 = symbols(sol1);
    let syms2 = symbols(sol2);
    let (num1, den1) = fraction_polys(sol1, x);
    let (num2, den2) = fraction_polys(sol2, x);
    // Cross multiply
    let e = num1.mul(&den2).sub(&den1.mul(&num2));
    // Check if there are any constants
    // (atoms of a Poly has its generator too, so there always is a symbol)
    let mut syms = symbols(&e.expr());
    if !syms.contains(x) {
        syms.push(x.clone());
    }
    // Find values of constants for which solutions are equal
    linsolve(&e.all_coeffs(), &syms)?;
    // Return the general solution over a particular solution
    if syms1.len() > syms2.len() {
        return Some(sol2.clone());
    }
    // If both have constants, return the lesser complex solution
    if syms1.len() == syms2.len() {
        // (count_ops of a set of symbols: its items and the set itself)
        let ops = |v: &[Expr]| v.iter().map(count_ops).sum::<i64>();
        return Some(if ops(&syms1) >= ops(&syms2) {
            sol1.clone()
        } else {
            sol2.clone()
        });
    }
    Some(sol1.clone())
}

/// `get_gen_sol_from_part_sol(part_sols, a, x)`: the general solution from
/// the particular ones; `None` for SymPy's empty list.
pub fn get_gen_sol_from_part_sol(part_sols: &[Expr], a: &Expr, x: &Expr) -> Option<Expr> {
    let one = s::one();
    match part_sols {
        // If no particular solutions are found, a general
        // solution cannot be found
        [] => None,

        // In case of a single particular solution, the general
        // solution can be found by using the substitution
        // y = y1 + 1/z and solving a Bernoulli ODE to find z.
        [y1] => {
            let i = exp(&integral(&(Expr::integer(2) * y1), x));
            let z = &i * integral(&(a / &i), x);
            let z = doit(&z);
            if *a == s::zero() || z == s::zero() {
                return Some(y1.clone());
            }
            Some(y1 + inv(&z))
        }

        // In case of 2 particular solutions, the general solution
        // can be found by solving a separable equation. This is
        // the most common case, i.e. most Riccati ODEs have 2
        // rational particular solutions.
        [y1, y2] => {
            let u = doit(&exp(&integral(&(y2 - y1), x)));
            // One of them already has a constant
            let has_constant = [y1, y2].iter().any(|y| y.has_cls(C::Dummy));
            let u = if has_constant {
                u
            } else {
                // Introduce a constant
                dummy_named("C1") * u
            };
            if u == one {
                return Some(y2.clone());
            }
            Some((y2 * &u - y1) / (u - one))
        }

        // In case of 3 particular solutions, a closed form
        // of the general solution can be obtained directly
        [y1, y2, y3, ..] => {
            let c1 = dummy_named("C1");
            let c = &c1 + &one;
            Some(&c * y2 * (y1 - y3) / (c1 * y1 + y2 - c * y3))
        }
    }
}

/// `itertools.product(*c)`
fn product(c: &[Vec<Vec<Expr>>]) -> Vec<Vec<&Vec<Expr>>> {
    c.iter().fold(vec![vec![]], |acc, pool| {
        let extend = |head: &Vec<_>| {
            let head = head.clone();
            pool.iter().map(move |v| {
                let mut all = head.clone();
                all.push(v);
                all
            })
        };
        acc.iter().flat_map(extend).collect()
    })
}

/// `solve_riccati(fx, x, b0, b1, b2, gensol)`: the rational solutions of the
/// equation, or with `gensol` the general solution made from them.
pub fn solve_riccati(
    fx: &Expr,
    x: &Expr,
    b0: &Expr,
    b1: &Expr,
    b2: &Expr,
    gensol: bool,
) -> Vec<Expr> {
    // Step 1 : Convert to Normal Form
    let a = normal_a(x, b0, b1, b2);
    let (num, den) = fraction_polys(&a, x);
    let (num, den) = num.cancel(&den);

    // Step 2
    let mut presol: Vec<Expr> = Vec::new();

    // Step 3 : a(x) is 0
    if num.is_zero() {
        presol.push(inv(&(x + dummy_named("C1"))));

    // Step 4 : a(x) is a non-zero constant
    } else if !num.free_symbols().contains(x) && !den.free_symbols().contains(x) {
        let root = sqrt(&a);
        presol.extend([root.clone(), -root]);
    }

    // Step 5 : Find poles and valuation at infinity
    let roots = den.roots();
    let poles: Vec<Expr> = roots.keys().cloned().collect();
    let muls: Vec<i64> = roots.values().map(|m| *m as i64).collect();
    let val_inf = if num.is_zero() {
        // -(-oo): the degree of 0 is -oo
        i64::MAX
    } else {
        val_at_inf(&num, &den)
    };

    if !poles.is_empty() {
        // Check necessary conditions (outlined in the module docstring)
        if !check_necessary_conds(val_inf, &muls) {
            raise(ErrorKind::ValueError, "Rational Solution doesn't exist");
        }

        // Step 6
        // Construct c-vectors for each singular point
        let mut c = construct_c(&num, &den, x, &poles, &muls);

        // Construct d vectors for each singular point
        c.push(construct_d(&num, &den, x, val_inf));

        // Step 7 : Iterate over all possible combinations and return solutions
        for choice in product(&c) {
            let (m, ybar) = compute_m_ybar(x, &poles, &choice, (-val_inf).div_euclid(2));
            let (numy, deny) = fraction_polys(&ybar, x);
            // Step 10 : Check if a valid solution exists. If yes, also check
            // if m is a non-negative integer
            if m.is_nonnegative() != Some(true) || m.is_integer() != Some(true) {
                continue;
            }
            let Some(m) = m.as_int().and_then(|m| m.as_i64()) else {
                not_ported("riccati: a degree that is no Integer");
            };
            // Step 11 : Find polynomial solutions of degree m for the auxiliary equation
            match solve_aux_eq(&num, &den, &numy, &deny, x, m as usize) {
                // Step 12 : If valid polynomial solution exists, append solution.
                // m == 0 case: p(x) = 1, so p'(x)/p(x) term need not be added
                AuxSolution::One(left) if left.is_zero() => presol.push(ybar),
                // m is a positive integer and there are valid coefficients
                AuxSolution::Polynomial(psol, coeffs) if !coeffs.is_empty() => {
                    // Substitute the valid coefficients to get p(x)
                    let psol = psol.xreplace(&coeffs);
                    // y(x) = ybar(x) + p'(x)/p(x)
                    presol.push(ybar + psol.diff().expr() / psol.expr());
                }
                _ => {}
            }
        }
    }

    // Remove redundant solutions from the list of existing solutions
    let mut remove: Vec<Expr> = Vec::new();
    for i in 0..presol.len() {
        for j in i + 1..presol.len() {
            remove.extend(remove_redundant_sols(&presol[i], &presol[j], x));
        }
    }
    presol.retain(|x| !remove.contains(x));

    // Step 15 : Inverse transform the solutions of the equation in normal form
    let bp = inverse_normal_bp(x, b1, b2);

    // If general solution is required, compute it from the particular solutions
    if gensol {
        presol = match get_gen_sol_from_part_sol(&presol, &a, x) {
            Some(sol) => vec![sol],
            // (-[]/b2 in riccati_inverse_normal)
            None => raise(ErrorKind::TypeError, "bad operand type for unary -: 'list'"),
        };
    }

    // Inverse transform the particular solutions
    presol
        .iter()
        .map(|y| {
            let w = riccati_inverse_normal(y, x, b1, b2, Some(&bp));
            eq(fx, &cancel_extension(&w))
        })
        .collect()
}

/// The functions of this module, by the name after `sympy.solvers.ode.riccati.`.
pub(crate) fn route(name: &str, mut args: Args) -> Result<Obj, Args> {
    // f(x) from the parameters `f`, a function class, and `x`
    let applied = |f: Option<Obj>, x: &Expr| match f {
        Some(Obj::UndefFunction(f)) => functions::call_undefined(&f, vec![x.clone()]),
        _ => not_ported("a Riccati equation of something that is no Function"),
    };
    // (a Python int is an Integer in the arithmetic that follows)
    let number = |o: Option<Obj>| sympify_expr(&o.expect("required"));
    let ints = |o: Option<Obj>| -> Vec<i64> {
        let Some(Obj::List(l)) = o else {
            not_ported(format!("{name} with something that is no list"));
        };
        let l = l.borrow();
        l.iter().map(int_arg).collect()
    };
    Ok(match name {
        "riccati_normal" => {
            let [w, x, b1, b2] = args.bind(["w", "x", "b1", "b2"], 4);
            let x = expr_arg(x, name);
            let [w, b1, b2] = [w, b1, b2].map(number);
            Obj::Expr(riccati_normal(&w, &x, &b1, &b2))
        }
        "riccati_inverse_normal" => {
            let [y, x, b1, b2, bp] = args.bind(["y", "x", "b1", "b2", "bp"], 4);
            let x = expr_arg(x, name);
            let [y, b1, b2] = [y, b1, b2].map(number);
            let bp = crate::deutils::optional_expr(bp);
            Obj::Expr(riccati_inverse_normal(&y, &x, &b1, &b2, bp.as_ref()))
        }
        "riccati_reduced" => {
            let [e, f, x] = args.bind(["eq", "f", "x"], 3);
            let (e, x) = (expr_arg(e, name), expr_arg(x, name));
            match riccati_reduced(&e, &applied(f, &x), &x) {
                Some(e) => Obj::Expr(e),
                None => Obj::Bool(false),
            }
        }
        "match_riccati" => {
            let [e, f, x] = args.bind(["eq", "f", "x"], 3);
            let (e, x) = (expr_arg(e, name), expr_arg(x, name));
            let funcs = match_riccati(&e, &applied(f, &x), &x);
            let found = Obj::Bool(funcs.is_some());
            let funcs = funcs.into_iter().flatten().map(Obj::Expr).collect();
            Obj::tuple(vec![found, Obj::list(funcs)])
        }
        "check_necessary_conds" => {
            let [val_inf, muls] = args.bind(["val_inf", "muls"], 2);
            let val_inf = int_arg(&val_inf.expect("required"));
            Obj::Bool(check_necessary_conds(val_inf, &ints(muls)))
        }
        "construct_c_case_3" => {
            let [] = args.bind([], 0);
            Obj::list(vec![Obj::list(vec![Obj::Int(1.into())])])
        }
        "construct_d_case_4" => {
            let [ser, n] = args.bind(["ser", "N"], 2);
            let n = int_arg(&n.expect("required"));
            vectors_obj(construct_d_case_4(&series_arg(ser), n))
        }
        "construct_d_case_5" => {
            let [ser] = args.bind(["ser"], 1);
            vectors_obj(construct_d_case_5(&series_arg(ser)))
        }
        "val_at_inf" => {
            let [num, den, _x] = args.bind(["num", "den", "x"], 3);
            Obj::Int(val_at_inf(&poly_arg(num), &poly_arg(den)).into())
        }
        "inverse_transform_poly" => {
            let [num, den, x] = args.bind(["num", "den", "x"], 3);
            let x = expr_arg(x, name);
            let (num, den) = inverse_transform_poly(&poly_arg(num), &poly_arg(den), &x);
            Obj::tuple(vec![Obj::Expr(num.node()), Obj::Expr(den.node())])
        }
        "limit_at_inf" => {
            let [num, den, _x] = args.bind(["num", "den", "x"], 3);
            let (num, den) = (poly_arg(num), poly_arg(den));
            match val_at_inf(&num, &den) {
                // (the int 0)
                1.. => Obj::Int(0.into()),
                _ => Obj::Expr(limit_at_inf(&num, &den)),
            }
        }
        "construct_c_case_1" => {
            let [num, den, x, pole] = args.bind(["num", "den", "x", "pole"], 4);
            let (x, pole) = (expr_arg(x, name), number(pole));
            vectors_obj(construct_c_case_1(
                &poly_arg(num),
                &poly_arg(den),
                &x,
                &pole,
            ))
        }
        "construct_c_case_2" => {
            let [num, den, x, pole, mul] = args.bind(["num", "den", "x", "pole", "mul"], 5);
            let (x, pole) = (expr_arg(x, name), number(pole));
            let mul = int_arg(&mul.expect("required"));
            let (num, den) = (poly_arg(num), poly_arg(den));
            vectors_obj(construct_c_case_2(&num, &den, &x, &pole, mul))
        }
        "construct_c" => {
            let [num, den, x, poles, muls] = args.bind(["num", "den", "x", "poles", "muls"], 5);
            let (num, den) = (poly_arg(num), poly_arg(den));
            let muls = ints(muls);
            let c = construct_c(&num, &den, &expr_arg(x, name), &exprs(poles), &muls);
            // (the one choice of a simple pole is a Python 1)
            let vectors = |(c, mul): (_, &_)| match mul {
                1 => Obj::list(vec![Obj::list(vec![Obj::Int(1.into())])]),
                _ => vectors_obj(c),
            };
            Obj::list(c.into_iter().zip(&muls).map(vectors).collect())
        }
        "construct_d" => {
            let [num, den, x, val_inf] = args.bind(["num", "den", "x", "val_inf"], 4);
            let (num, den) = (poly_arg(num), poly_arg(den));
            let val_inf = int_arg(&val_inf.expect("required"));
            vectors_obj(construct_d(&num, &den, &expr_arg(x, name), val_inf))
        }
        "construct_d_case_6" => {
            let [num, den, x] = args.bind(["num", "den", "x"], 3);
            let x = expr_arg(x, name);
            vectors_obj(construct_d_case_6(&poly_arg(num), &poly_arg(den), &x))
        }
        "rational_laurent_series" => {
            let [num, den, x, r, m, n] = args.bind(["num", "den", "x", "r", "m", "n"], 6);
            let (x, r) = (expr_arg(x, name), number(r));
            let [m, n] = [m, n].map(|o| int_arg(&o.expect("required")));
            let (num, den) = (poly_arg(num), poly_arg(den));
            let n = usize::try_from(n).unwrap_or(0);
            let ser = rational_laurent_series(&num, &den, &x, &r, m, n);
            let pair = |(k, v): (i64, Expr)| (Obj::Int(k.into()), Obj::Expr(v));
            Obj::Dict(Rc::new(RefCell::new(ser.into_iter().map(pair).collect())))
        }
        "get_gen_sol_from_part_sol" => {
            let [sols, a, x] = args.bind(["part_sols", "a", "x"], 3);
            let Some(Obj::List(sols)) = sols else {
                not_ported("get_gen_sol_from_part_sol with something that is no list");
            };
            let sols: Vec<Expr> = sols
                .borrow()
                .iter()
                .map(|o| expr_arg(Some(o.clone()), name))
                .collect();
            match get_gen_sol_from_part_sol(&sols, &expr_arg(a, name), &expr_arg(x, name)) {
                Some(e) => Obj::Expr(e),
                None => Obj::list(vec![]),
            }
        }
        "linsolve_dict" => {
            let [eqs, syms] = args.bind(["eq", "syms"], 2).map(exprs);
            dict_obj(linsolve_dict(&eqs, &syms))
        }
        "solve_aux_eq" => {
            let names = ["numa", "dena", "numy", "deny", "x", "m"];
            let [numa, dena, numy, deny, x, m] = args.bind(names, 6);
            let [numa, dena, numy, deny] = [numa, dena, numy, deny].map(poly_arg);
            let m = usize::try_from(int_arg(&m.expect("required")))
                .unwrap_or_else(|_| not_ported("solve_aux_eq of a negative degree"));
            Obj::tuple(
                match solve_aux_eq(&numa, &dena, &numy, &deny, &expr_arg(x, name), m) {
                    // (SymPy's Poly has the domain ZZ[] without generators)
                    AuxSolution::One(_) => not_ported("solve_aux_eq of degree 0"),
                    AuxSolution::Polynomial(psol, coeffs) => {
                        vec![Obj::Expr(psol.node()), dict_obj(coeffs), Obj::Bool(true)]
                    }
                },
            )
        }
        "remove_redundant_sols" => {
            let [sol1, sol2, x] = args.bind(["sol1", "sol2", "x"], 3);
            let [sol1, sol2, x] = [sol1, sol2, x].map(|o| expr_arg(o, name));
            remove_redundant_sols(&sol1, &sol2, &x).map_or(Obj::None, Obj::Expr)
        }
        "solve_riccati" => {
            let [fx, x, b0, b1, b2, gensol] = args.bind(["fx", "x", "b0", "b1", "b2", "gensol"], 5);
            let [fx, x, b0, b1, b2] = [fx, x, b0, b1, b2].map(|o| expr_arg(o, name));
            let gensol = gensol.is_some_and(|o| o.truthy());
            let sols = solve_riccati(&fx, &x, &b0, &b1, &b2, gensol);
            Obj::list(sols.into_iter().map(Obj::Expr).collect())
        }
        _ => return Err(args),
    })
}

/// The expressions in a list or tuple.
fn exprs(o: Option<Obj>) -> Vec<Expr> {
    let items = rsympy_core::parsing::dispatch::iterate(&o.expect("required"));
    items.iter().map(sympify_expr).collect()
}

fn dict_obj(d: PyDict<Expr, Expr>) -> Obj {
    Obj::dict(
        d.into_iter()
            .map(|(k, v)| (Obj::Expr(k), Obj::Expr(v)))
            .collect(),
    )
}

fn int_arg(o: &Obj) -> i64 {
    let n = match o {
        Obj::Expr(e) => e.as_int().cloned(),
        o => rsympy_core::parsing::eval::index(o),
    };
    n.and_then(|i| i.as_i64())
        .unwrap_or_else(|| not_ported("riccati: an int of this type or size"))
}

fn poly_arg(o: Option<Obj>) -> Poly {
    o.as_ref()
        .and_then(Poly::from_obj)
        .unwrap_or_else(|| not_ported("riccati: something that is no Poly"))
}

/// A Laurent series from a dict.
fn series_arg(o: Option<Obj>) -> Series {
    let Some(Obj::Dict(d)) = o else {
        not_ported("a Laurent series that is no dict");
    };
    let d = d.borrow();
    d.iter()
        .map(|(k, v)| (int_arg(k), expr_arg(Some(v.clone()), "a series")))
        .collect()
}

fn vectors_obj(v: Vec<Vec<Expr>>) -> Obj {
    let list = |v: Vec<Expr>| Obj::list(v.into_iter().map(Obj::Expr).collect());
    Obj::list(v.into_iter().map(list).collect())
}
