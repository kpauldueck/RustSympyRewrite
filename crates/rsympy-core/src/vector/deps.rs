//! What this package calls in others that are not ported yet. Each function
//! is one SymPy function: connect it here when it lands.

use rsympy_num::{Int, Rational};

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::functions::Hints;
use crate::generated::{ClassId as C, Tag};
use crate::{ctx, symbol};

/// `simplify(e)`.
pub fn simplify(e: &Expr) -> Expr {
    // What SymPy's `simplify` gives back before it does anything:
    // numbers (`expr.is_zero`, `collect_abs(signsimp(expr))`) and atoms.
    if e.is_a(Tag::Expr) {
        if e.is_zero() == Some(true) {
            return if e.is_Number() {
                e.clone()
            } else {
                crate::numbers::s::zero()
            };
        }
        if e.args().is_empty() {
            return e.clone();
        }
    }
    not_ported("simplify")
}

/// `trigsimp(e)`.
pub fn trigsimp(e: &Expr) -> Expr {
    // `futrig` rewrites nothing without a trigonometric or hyperbolic
    // function anywhere in the tree (those of a coordinate system count).
    let trig = |x: &Expr| {
        x.is_a(Tag::TrigonometricFunction)
            || x.is_a(Tag::HyperbolicFunction)
            || x.is_a(Tag::InverseTrigonometricFunction)
            || x.is_cls(C::Exp)
    };
    if crate::traversal::iterargs(e).any(|x| trig(&x)) && !rotated(e) {
        not_ported("trigsimp");
    }
    e.clone()
}

/// A sum of `±c*cos(q)`, `±c*sin(q)` and `±c`, each `c` a symbol of its own
/// (or a lone `±cos(q)` or `±sin(q)`), each function once and all of one symbol `q` that is no `c`:
/// what a rotation about a base vector makes of coordinates. No rule of
/// `futrig` applies: those for a term need a power or a product of
/// functions, those for a sum (`TR10i`, `TR12i`, `TRmorrie`, ...) a factor
/// that two terms share.
fn rotated(e: &Expr) -> bool {
    use crate::generated::ClassId as C;
    let mut angle: Option<Expr> = None;
    let mut coefficients: Vec<Expr> = Vec::new();
    let mut functions: Vec<C> = Vec::new();
    let terms = e.add_args();
    for t in &terms {
        let mut trig = 0;
        let mut symbols = 0;
        for f in t.mul_args() {
            match f.cls() {
                C::NegativeOne => {}
                C::Symbol | C::BaseScalar => {
                    symbols += 1;
                    if coefficients.contains(&f) {
                        return false;
                    }
                    coefficients.push(f);
                }
                C::Sin | C::Cos if f.arg(0).is_cls(C::Symbol) => {
                    trig += 1;
                    if functions.contains(&f.cls()) {
                        return false;
                    }
                    functions.push(f.cls());
                    if angle.get_or_insert_with(|| f.arg(0).clone()) != f.arg(0) {
                        return false;
                    }
                }
                _ => return false,
            }
        }
        if trig > 1 || symbols > 1 || symbols == 0 && terms.len() > 1 {
            return false;
        }
    }
    angle.is_none_or(|q| !coefficients.contains(&q))
}

/// `factor(e)`.
pub fn factor(_e: &Expr) -> Expr {
    not_ported("factor")
}

/// `_symbol(s, real=True)` for a string.
pub(crate) fn real_symbol(name: &str) -> Expr {
    symbol::symbol_with(name, &[(Fact::Real, true)])
}

/// `total_degree(f)` (sympy.polys.polytools), for a polynomial in symbols
/// with rational coefficients. (A `Poly` of anything else has other
/// generators and domains: not here.)
pub(crate) fn total_degree(f: &Expr) -> i64 {
    if f.is_a(Tag::Number) {
        return 0;
    }
    // A Float's sums can cancel in one order and not in another, so only
    // expressions that are expanded already may have them.
    if !monomials_with_floats(f) {
        check_polynomial(f);
    }
    let e = f.expand(true, &Hints::default());
    e.add_args().iter().map(degree).max().unwrap_or(0)
}

fn unsupported(f: &Expr) -> ! {
    not_ported(format!("polys: total_degree of a {}", f.class_name()))
}

fn exponent(e: &Expr) -> Option<i64> {
    e.as_int().and_then(Int::as_i64).filter(|n| *n > 0)
}

fn check_polynomial(f: &Expr) {
    match f.cls() {
        C::Symbol | C::Dummy => {}
        C::Add | C::Mul => f.args().iter().for_each(check_polynomial),
        C::Pow if exponent(f.arg(1)).is_some() => check_polynomial(f.arg(0)),
        _ if f.is_Rational() => {}
        _ => unsupported(f),
    }
}

/// Is `f` a sum of different products of numbers and powers of symbols?
fn monomials_with_floats(f: &Expr) -> bool {
    f.add_args().iter().all(|t| {
        t.mul_args().iter().all(|x| {
            x.is_Rational()
                || x.is_Float()
                || x.is_Symbol()
                || x.is_Pow() && x.arg(0).is_Symbol() && exponent(x.arg(1)).is_some()
        })
    })
}

fn degree(term: &Expr) -> i64 {
    let of = |x: &Expr| match x.cls() {
        C::Symbol | C::Dummy => 1,
        C::Pow if x.arg(0).is_Symbol() => exponent(x.arg(1)).unwrap_or_else(|| unsupported(x)),
        _ if x.is_a(Tag::Number) => 0,
        _ => unsupported(x),
    };
    term.mul_args().iter().map(of).sum()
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

/// `solve(f, t)` (sympy.solvers) for `f` linear in the real symbol `t`
/// with rational coefficients.
pub(crate) fn solve_linear(f: &Expr, t: &Expr) -> Vec<Expr> {
    let Some(c) = crate::sets::arith::rational_coeffs(f, t) else {
        not_ported("solvers: solve");
    };
    match c.as_slice() {
        [] | [_] => vec![],
        [b, a] => vec![Expr::from_rational(
            &(-b.clone()).div(a).expect("the leading coefficient"),
        )],
        _ => not_ported("solvers: solve"),
    }
}

/// `solveset(f, x, S.Reals)`.
pub(crate) fn solveset_reals(_f: &Expr, _x: &Expr) -> Expr {
    not_ported("solvers: solveset")
}

/// `solveset(f, x)`; without `x` the one free symbol.
pub(crate) fn solveset(_f: &Expr, _x: Option<&Expr>) -> Expr {
    not_ported("solvers: solveset")
}

/// `solveset(f, x, S.Integers)`.
pub(crate) fn solveset_integers(_f: &Expr, _x: &Expr) -> Expr {
    not_ported("solvers: solveset")
}

/// `nonlinsolve(system, symbols)`.
pub(crate) fn nonlinsolve(_system: &[Expr], _symbols: &[Expr]) -> Expr {
    not_ported("solvers: nonlinsolve")
}

/// `diophantine(eq)`: the solutions, each a tuple.
pub(crate) fn diophantine(_eq: &Expr) -> Vec<Vec<Expr>> {
    not_ported("solvers: diophantine")
}

/// `integrate(f, *limits)`: a limit is a symbol, or a Tuple with bounds.
pub(crate) fn integrate(_f: &Expr, _limits: &[Expr]) -> Expr {
    not_ported("integrals: integrate")
}

/// `obj.arbitrary_point(t).args` of a curve, ellipse or segment
/// (sympy.geometry).
pub(crate) fn arbitrary_point(obj: &Expr, _t: &Expr) -> Vec<Expr> {
    not_ported(format!("geometry: {}.arbitrary_point", obj.class_name()))
}

/// `polygon.sides` (sympy.geometry).
pub(crate) fn polygon_sides(_obj: &Expr) -> Vec<Expr> {
    not_ported("geometry: Polygon.sides")
}

/// `Matrix(definition).jacobian(variables).det()`.
pub(crate) fn jacobian_det(_definition: &[Expr], _variables: &[Expr]) -> Expr {
    not_ported("matrices: det")
}
