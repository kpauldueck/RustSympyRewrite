//! What this package calls in others that are not ported yet. Each function
//! is one SymPy function: connect it here when it lands.

use rsympy_num::{Int, Rational};

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::{ctx, solver_calls, symbol};

/// `simplify(e)`.
pub fn simplify(e: &Expr) -> Expr {
    crate::simplify::simplify(e)
}

/// `trigsimp(e)`.
pub fn trigsimp(e: &Expr) -> Expr {
    crate::trigsimp::trigsimp(e)
}

/// `factor(e)`.
pub fn factor(e: &Expr) -> Expr {
    crate::polys::polytools::factor(e)
}

/// `_symbol(s, real=True)` for a string.
pub(crate) fn real_symbol(name: &str) -> Expr {
    symbol::symbol_with(name, &[(Fact::Real, true)])
}

/// `total_degree(f)` (sympy.polys.polytools).
pub(crate) fn total_degree(f: &Expr) -> i64 {
    crate::polys::polytools::total_degree(f, &[])
}

/// `gcd(a, b)` (sympy.polys.polytools) of two Integers.
pub(crate) fn gcd(a: &Expr, b: &Expr) -> Expr {
    match (a.as_int(), b.as_int()) {
        (Some(a), Some(b)) => Expr::integer(a.gcd(b)),
        _ => not_ported("polys: gcd of other than integers"),
    }
}

/// `core(n, 2)` (sympy.ntheory.factor_): the squarefree part.
pub(crate) fn core2(n: &Expr) -> Expr {
    let Some(n) = n.as_int() else {
        raise(ErrorKind::ValueError, format!("{n} is not an integer"));
    };
    if !n.is_positive() {
        raise(ErrorKind::ValueError, "n must be a positive integer");
    }
    let factors =
        ctx::with_nt(|nt| rsympy_ntheory::factorint(nt, n, &rsympy_ntheory::FactorOpts::default()));
    let y = factors
        .iter()
        .filter(|(_, e)| e % 2 == 1)
        .fold(Int::from(1), |y, (p, _)| &y * p);
    Expr::integer(y)
}

/// `Rational(x).limit_denominator(10**12)`.
pub(crate) fn rational_limit_denominator(x: &Expr) -> Expr {
    let r = if x.is_Float() {
        crate::numbers::float_to_rational(x)
    } else {
        x.clone()
    };
    let Some(r) = r.as_rational() else {
        raise(ErrorKind::TypeError, format!("invalid input: {x}"));
    };
    Expr::from_rational(&limit_denominator(&r, &Int::from(10i64.pow(12))))
}

/// `fractions.Fraction.limit_denominator(max_denominator)`.
fn limit_denominator(r: &Rational, max: &Int) -> Rational {
    if r.denom() <= max {
        return r.clone();
    }
    let div = |a: &Int, b: &Int| a.floor_div(b).expect("a positive denominator");
    let (mut p0, mut q0) = (Int::from(0), Int::from(1));
    let (mut p1, mut q1) = (Int::from(1), Int::from(0));
    let (mut n, mut d) = (r.numer().clone(), r.denom().clone());
    loop {
        let a = div(&n, &d);
        let q2 = &q0 + &(&a * &q1);
        if q2 > *max {
            break;
        }
        let p2 = &p0 + &(&a * &p1);
        (p0, q0, p1, q1) = (p1, q1, p2, q2);
        let rest = &n - &(&a * &d);
        (n, d) = (d, rest);
    }
    let k = div(&(max - &q0), &q1);
    // if 2*d*(q0+k*q1) <= self._denominator:
    let q = &q0 + &(&k * &q1);
    let fraction = |p: Int, q: Int| Rational::new(p, q).expect("a positive denominator");
    if &(&Int::from(2) * &d) * &q <= *r.denom() {
        fraction(p1, q1)
    } else {
        fraction(&p0 + &(&k * &p1), q)
    }
}

/// `solve(f, t)` (sympy.solvers) for the real symbol `t`.
pub(crate) fn solve_linear(f: &Expr, t: &Expr) -> Vec<Expr> {
    match crate::sets::arith::rational_coeffs(f, t).as_deref() {
        Some([] | [_]) => vec![],
        Some([b, a]) => vec![Expr::from_rational(
            &(-b.clone()).div(a).expect("the leading coefficient"),
        )],
        _ => solver_calls::solve_one(f, t),
    }
}

/// `solveset(f, x, S.Reals)`.
pub(crate) fn solveset_reals(f: &Expr, x: &Expr) -> Expr {
    solver_calls::solveset(f, Some(x), Some(&crate::sets::reals()))
}

/// `solveset(f, x)`; without `x` the one free symbol.
pub(crate) fn solveset(f: &Expr, x: Option<&Expr>) -> Expr {
    solver_calls::solveset(f, x, None)
}

/// `solveset(f, x, S.Integers)`.
pub(crate) fn solveset_integers(f: &Expr, x: &Expr) -> Expr {
    solver_calls::solveset(f, Some(x), Some(&crate::sets::integers()))
}

pub(crate) use crate::solver_calls::{diophantine, nonlinsolve};

/// `integrate(f, *limits)`: a limit is a symbol, or a Tuple with bounds.
pub(crate) fn integrate(f: &Expr, limits: &[Expr]) -> Expr {
    let limits: Vec<_> = limits
        .iter()
        .cloned()
        .map(crate::concrete::Limit::Expr)
        .collect();
    crate::integrals::engine::integrate(f, &limits, &Default::default())
}

/// `obj.arbitrary_point(t).args` of a curve, ellipse or segment
/// (sympy.geometry).
pub(crate) fn arbitrary_point(obj: &Expr, t: &Expr) -> Vec<Expr> {
    crate::geometry::entity::arbitrary_point(obj, t)
        .args()
        .to_vec()
}

/// `polygon.sides` (sympy.geometry).
pub(crate) fn polygon_sides(obj: &Expr) -> Vec<Expr> {
    crate::geometry::polygon::sides(obj)
}

/// `Matrix(definition).jacobian(variables).det()`.
pub(crate) fn jacobian_det(definition: &[Expr], variables: &[Expr]) -> Expr {
    use crate::matrices::{Mat, MatClass};
    let column = |v: &[Expr]| Mat::new(MatClass::Dense, v.len(), 1, v.to_vec());
    column(definition)
        .jacobian(&column(variables))
        .det("bareiss")
}
