//! What `sympy.geometry` needs of packages that other teams port:
//! `simplify`, `solve`, matrices, ... One thin wrapper each, to be connected
//! when they land.
//!
//! Until then each answers the cases whose answer is known without the
//! package, and raises `NotPortedYet` for the others.

use rsympy_num::{Int, Rational};

use crate::basic::Pattern;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;

/// `sqrt(x)`.
pub(crate) fn sqrt(x: &Expr) -> Expr {
    crate::power::pow(x, &s::half())
}

// ---------------------------------------------------------------------------
// simplify

/// `sqrt(n)` for an integer `n > 1` (square free, as `sqrt` leaves it), or
/// `pi`: a number that no other term of a sum combines with.
fn is_surd(e: &Expr) -> bool {
    e.is_cls(C::Pi) || e.is_Pow() && e.arg(1).is_cls(C::Half) && e.arg(0).is_Integer()
}

/// The variables of a product of a Rational, at most one surd and powers of
/// distinct Symbols, each to an integer power of at least `least`. `None`:
/// something else.
fn monomial_symbols(e: &Expr, least: i64) -> Option<Vec<Expr>> {
    let mut vars = Vec::new();
    let mut surds = 0;
    for (i, a) in e.mul_args().iter().enumerate() {
        let (b, x) = if a.is_Pow() && (a.arg(0).is_Symbol() || a.arg(0).is_cls(C::Abs)) {
            (a.arg(0), a.arg(1).as_int()?.as_i64()?)
        } else {
            (a, 1)
        };
        if a.is_Rational() && i == 0 {
            continue;
        } else if is_surd(a) {
            surds += 1;
        } else if b.is_Symbol() && b.is_commutative() == Some(true) && x >= least
            // Abs(y) in a product
            || b.is_cls(C::Abs) && b.arg(0).is_Symbol() && least < 1
        {
            vars.push(b.clone());
        } else {
            return None;
        }
    }
    (surds <= 1 && (surds == 0 || vars.is_empty() || least < 1)).then_some(vars)
}

/// Whether `simplify(e)` is `e`: a monomial, or a sum of monomials with no
/// variable in common and of surds, with rational coefficients. (Checked on
/// thousands of random ones against SymPy: `oracle/gen_diff_geometry.py`.)
fn is_simple(e: &Expr) -> bool {
    if !e.is_Add() {
        return monomial_symbols(e, -1000).is_some();
    }
    let mut seen: Vec<Expr> = Vec::new();
    e.args().iter().all(|t| {
        monomial_symbols(t, 1).is_some_and(|vars| {
            let new = vars.iter().all(|v| !seen.contains(v));
            seen.extend(vars);
            new
        })
    })
}

/// `simplify(e)`.
pub(crate) fn simplify(e: &Expr) -> Expr {
    if e.is_zero() == Some(true) {
        return if e.is_Number() { e.clone() } else { s::zero() };
    }
    if e.args().is_empty() || is_simple(e) {
        return e.clone();
    }
    if e.is_a(crate::generated::Tag::Relational) {
        return crate::relational::simplify(e);
    }
    if e.is_number() && !e.has_cls(C::Float) {
        // (surds that cancel)
        let v = e.expand(true, &crate::functions::Hints::default());
        if v.is_Rational() {
            return v;
        }
    }
    not_ported("simplify: geometry")
}

// ---------------------------------------------------------------------------
// nsimplify

/// `nsimplify(f, rational=True)` of a Float: `_real_to_rational`.
///
/// It first asks mpmath's `identify`, which finds a fraction with parts of at
/// most 1000 (and products of powers of 2, 3, 5 and 7) within the tolerance;
/// else it reads the printed digits. The first is only answered here where it
/// is clear.
pub(crate) fn nsimplify_rational(f: &Expr) -> Expr {
    let Some((m, prec)) = f.as_float() else {
        return f.clone();
    };
    if m.man.is_zero() {
        if *m == rsympy_mpf::FZERO {
            return s::zero();
        }
        return s::complex_infinity();
    }
    let Ok((p, q)) = rsympy_mpf::to_rational(m) else {
        not_ported("nsimplify: geometry");
    };
    let exact = Rational::new(p, q).expect("a nonzero denominator");
    let x = exact.abs();
    // the digits: r = Rational(str(fl/d))*d
    let fl = ops::abs(f);
    let approx = x.to_f64();
    if !approx.is_finite() || approx == 0.0 {
        not_ported("nsimplify: a Float out of range");
    }
    let k = (approx.ln() / std::f64::consts::LN_10).trunc() as i64;
    let d = Expr::integer(10).powi(k);
    let text = ops::div(&fl, &d).to_string();
    let digits = parse_decimal(&text);
    let d = d.as_rational().expect("a power of ten");
    let printed = &digits * &d;
    let sign =
        |r: &Rational| Expr::from_rational(&if exact.is_negative() { -r } else { r.clone() });
    // identify
    let dps = rsympy_mpf::prec_to_dps(prec).min(15);
    let tol = Rational::from(10).pow(-dps).expect("not zero");
    let four = Rational::from(4);
    for (p, q) in convergents(&x) {
        if p.is_zero() {
            continue;
        }
        let r = Rational::new(p.clone(), q.clone()).expect("a nonzero denominator");
        if r == printed {
            break;
        }
        let err = (&x - &r).abs();
        let small = p <= Int::from(1000) && q <= Int::from(1000);
        let e = &err * &Rational::from_int(q.clone());
        if small && &e * &four < tol {
            return sign(&r);
        }
        let relative = err.div(&x).expect("not zero");
        if small && e < &tol * &four || relative < &tol * &four {
            not_ported("nsimplify: a Float close to a fraction");
        }
    }
    sign(&printed)
}

/// `Rational(text)` for the digits a Float prints.
fn parse_decimal(text: &str) -> Rational {
    let (m, e) = text.split_once('e').unwrap_or((text, "0"));
    let (i, f) = m.split_once('.').unwrap_or((m, ""));
    let parsed: Option<(Int, i64)> = format!("{i}{f}").parse().ok().zip(e.parse().ok());
    let Some((n, e)) = parsed else {
        not_ported("nsimplify: geometry");
    };
    let ten = Rational::from(10).pow(e - f.len() as i64).expect("ten");
    &Rational::from_int(n) * &ten
}

/// The convergents `p/q` of `x` with `q` up to five million.
fn convergents(x: &Rational) -> Vec<(Int, Int)> {
    let (mut p0, mut q0, mut p1, mut q1) = (Int::ZERO, Int::ONE, Int::ONE, Int::ZERO);
    let mut x = x.clone();
    let mut out = Vec::new();
    loop {
        let a = x.floor();
        let (p, q) = (&(&a * &p1) + &p0, &(&a * &q1) + &q0);
        if q > Int::from(5_000_000) {
            return out;
        }
        out.push((p.clone(), q.clone()));
        (p0, q0, p1, q1) = (p1, q1, p, q);
        let rest = &x - &Rational::from_int(a);
        match rest.recip() {
            Ok(r) => x = r,
            Err(_) => return out,
        }
    }
}

/// `e.xreplace({f: simplify(nsimplify(f, rational=True)) for f in
/// e.atoms(Float)})`.
pub(crate) fn rationalize(e: &Expr) -> Expr {
    let floats = crate::basic::atoms(e, &[Pattern::Class(C::Float)]);
    if floats.is_empty() {
        return e.clone();
    }
    let rule = floats
        .into_iter()
        .map(|f| {
            let r = nsimplify_rational(&f);
            (f, r)
        })
        .collect();
    e.xreplace(&rule)
}

// ---------------------------------------------------------------------------
// Expr.equals

/// Whether `e`, expanded, is the zero polynomial; `None` when it is no
/// polynomial in its symbols with rational coefficients.
fn is_zero_polynomial(e: &Expr) -> Option<bool> {
    let e = e.expand(true, &crate::functions::Hints::default());
    if e.is_Rational() {
        return Some(!e.truthy());
    }
    let known = |t: &Expr| {
        t.mul_args().iter().enumerate().all(|(i, a)| {
            let b = if a.is_Pow() && a.arg(1).as_int().is_some_and(Int::is_positive) {
                a.arg(0)
            } else {
                a
            };
            i == 0 && a.is_Rational() || b.is_Symbol() && b.is_commutative() == Some(true)
        })
    };
    e.add_args().iter().all(known).then_some(false)
}

/// `expr.equals(other)` of two `Expr`s.
pub(crate) fn expr_equals(a: &Expr, b: &Expr) -> Option<bool> {
    if a == b {
        return Some(true);
    }
    let diff = ops::sub(a, b);
    if diff.is_Atom() {
        return Some(diff.is_zero() == Some(true));
    }
    if let Some(zero) = is_zero_polynomial(&diff) {
        return Some(zero);
    }
    if diff.is_number() && is_nonzero_number(&diff) {
        return Some(false);
    }
    not_ported("Expr.equals: geometry")
}

/// Whether the number `e` is clearly not zero.
fn is_nonzero_number(e: &Expr) -> bool {
    let v = crate::evalf::evalf(e, 15);
    v.is_Float() && ops::gt(&ops::abs(&v), &Expr::rational(1, 1_000_000_000i64)).truthy()
}

// ---------------------------------------------------------------------------
// matrices

type Rows = Vec<Vec<Expr>>;

/// `lambda x: abs(x.n(2)) < 1e-12 if x.is_number else x.is_zero`.
fn affine_zero(x: &Expr) -> Option<bool> {
    if x.is_Rational() {
        let r = x.as_rational().expect("a Rational").abs();
        if r.is_zero() {
            return Some(true);
        }
        if r > Rational::from(10).pow(-11).expect("ten") {
            return Some(false);
        }
    }
    if x.is_number() {
        let v = ops::abs(&crate::evalf::evalf(x, 2));
        return Some(ops::lt(&v, &crate::numbers::float_from_f64(1e-12)).truthy());
    }
    x.is_zero()
}

/// `Matrix(rows).rank(iszerofunc)`: the number of pivots, in which what
/// `iszerofunc` cannot decide counts as SymPy finds it after `simplify`.
fn rank_with(mut m: Rows, iszero: fn(&Expr) -> Option<bool>) -> usize {
    let zero = |x: &Expr| {
        iszero(x).unwrap_or_else(|| {
            is_zero_polynomial(x).unwrap_or_else(|| not_ported("Matrix.rank: geometry"))
        })
    };
    let cols = m.first().map_or(0, Vec::len);
    let mut row = 0;
    for col in 0..cols {
        let Some(p) = (row..m.len()).find(|&i| !zero(&m[i][col])) else {
            continue;
        };
        m.swap(row, p);
        for i in row + 1..m.len() {
            if !zero(&m[i][col]) {
                cross_cancel(&mut m, i, row, col);
            }
        }
        row += 1;
    }
    row
}

/// `mat[i] = pivot*mat[i] - val*mat[j]`, for the pivot of row `j`.
fn cross_cancel(m: &mut Rows, i: usize, j: usize, col: usize) {
    let (a, b) = (m[j][col].clone(), m[i][col].clone());
    let expand = |e: Expr| e.expand(true, &crate::functions::Hints::default());
    let row = (0..m[i].len())
        .map(|k| expand(ops::sub(&ops::mul(&a, &m[i][k]), &ops::mul(&b, &m[j][k]))))
        .collect();
    m[i] = row;
}

/// The rank `Point.affine_rank` asks for.
pub(crate) fn affine_rank(rows: Rows) -> usize {
    rank_with(rows, affine_zero)
}

/// `Matrix(rows).rank()`.
pub(crate) fn rank(rows: Rows) -> usize {
    rank_with(rows, |x| x.is_zero())
}

/// `Matrix(rows).rref(simplify=True)`: the rows and the pivots.
pub(crate) fn rref(mut m: Rows) -> (Rows, Vec<usize>) {
    let zero = |x: &Expr| {
        x.is_zero().unwrap_or_else(|| {
            is_zero_polynomial(x).unwrap_or_else(|| not_ported("Matrix.rref: geometry"))
        })
    };
    let cols = m.first().map_or(0, Vec::len);
    let mut pivots = Vec::new();
    for col in 0..cols {
        let row = pivots.len();
        let Some(p) = (row..m.len()).find(|&i| !zero(&m[i][col])) else {
            continue;
        };
        m.swap(row, p);
        for i in 0..m.len() {
            if i != row && !zero(&m[i][col]) {
                cross_cancel(&mut m, i, row, col);
            }
        }
        pivots.push(col);
    }
    for (i, &j) in pivots.iter().enumerate() {
        let pivot = m[i][j].clone();
        for x in &mut m[i][j..] {
            *x = ops::div(x, &pivot);
        }
    }
    (m, pivots)
}

/// `Matrix(a).cross(Matrix(b))`.
pub(crate) fn cross(a: &[Expr], b: &[Expr]) -> [Expr; 3] {
    let minor = |i: usize, j: usize| ops::sub(&ops::mul(&a[i], &b[j]), &ops::mul(&a[j], &b[i]));
    [minor(1, 2), minor(2, 0), minor(0, 1)]
}

/// `Matrix(a).dot(Matrix(b))`.
pub(crate) fn matrix_dot(a: &[Expr], b: &[Expr]) -> Expr {
    crate::add::add(a.iter().zip(b).map(|(x, y)| ops::mul(x, y)).collect())
}

/// `m.is_zero_matrix`.
pub(crate) fn is_zero_matrix(m: &[Expr]) -> Option<bool> {
    let zeros: Vec<Option<bool>> = m.iter().map(Expr::is_zero).collect();
    if zeros.contains(&Some(false)) {
        Some(false)
    } else if zeros.contains(&None) {
        None
    } else {
        Some(true)
    }
}

// ---------------------------------------------------------------------------
// solve

/// The solution of equations (`== 0`) that are linear in `syms`, with
/// rational coefficients: `None` if there is none.
pub(crate) fn solve_linear(eqs: &[Expr], syms: &[Expr]) -> Option<Vec<Expr>> {
    let unknown = || -> ! { not_ported("solve: geometry") };
    let mut rows: Rows = Vec::new();
    for eq in eqs {
        let eq = eq.expand(true, &crate::functions::Hints::default());
        let mut c = crate::linear::linear_coeffs(&eq, syms).unwrap_or_else(|| unknown());
        let b = ops::neg(&c.pop().expect("the constant term"));
        if !c.iter().all(Expr::is_Rational) || !is_simple(&b) {
            unknown();
        }
        c.push(b);
        rows.push(c);
    }
    let n = syms.len();
    let (rows, pivots) = rref(rows);
    if pivots.contains(&n) {
        // (a constant that could be zero: conditions on its symbols)
        let rhs: Vec<&Expr> = rows.iter().map(|r| &r[n]).collect();
        if rhs.iter().any(|b| !b.free_symbols().is_empty()) {
            unknown();
        }
        return None;
    }
    if pivots.len() < n {
        if pivots.is_empty() && n == 1 {
            // solve(0, t) and solve([0, 0], t) are []
            return None;
        }
        unknown();
    }
    let expand = |e: &Expr| e.expand(true, &crate::functions::Hints::default());
    Some((0..n).map(|i| expand(&rows[i][n])).collect())
}

/// `solve(eqs, *symbols, dict=True)`: each solution's `(symbol, value)`s. A
/// point stands for its coordinates.
pub(crate) fn solve_dict(eqs: &[Expr], symbols: &[Expr]) -> Vec<Vec<(Expr, Expr)>> {
    let eqs: Vec<Expr> = eqs
        .iter()
        .flat_map(|e| match super::point::is_point(e) {
            true => e.args().to_vec(),
            false => vec![e.clone()],
        })
        .collect();
    solve_linear(&eqs, symbols)
        .map(|v| symbols.iter().cloned().zip(v).collect())
        .into_iter()
        .collect()
}

/// `cancel(a/b).is_constant()` for two linear forms: whether one is a
/// multiple of the other.
pub(crate) fn is_proportional(a: &Expr, b: &Expr) -> bool {
    let coefficients = |e: &Expr| -> Vec<(Expr, Rational)> {
        let e = e.expand(true, &crate::functions::Hints::default());
        e.add_args()
            .iter()
            .map(|t| {
                let (c, x) = t.as_coeff_Mul(false);
                match c.as_rational() {
                    Some(r) if x.is_Symbol() || x.is_cls(C::One) => (x, r),
                    _ => not_ported("cancel: geometry"),
                }
            })
            .collect()
    };
    let (a, b) = (coefficients(a), coefficients(b));
    let find = |v: &[(Expr, Rational)], x: &Expr| {
        v.iter()
            .find(|(y, _)| y == x)
            .map_or(Rational::from(0), |(_, r)| r.clone())
    };
    let Some((x, lead)) = b.iter().find(|(_, r)| !r.is_zero()) else {
        raise(ErrorKind::ZeroDivisionError, "cancel of a quotient by zero");
    };
    let ratio = find(&a, x).div(lead).expect("not zero");
    a.iter()
        .chain(&b)
        .all(|(x, _)| find(&a, x) == &find(&b, x) * &ratio)
}

/// `cancel(e)`.
pub(crate) fn cancel(e: &Expr) -> Expr {
    if e.is_Atom() {
        return e.clone();
    }
    not_ported("cancel: geometry")
}

/// Whether `trigsimp(simplify(e))` is 0.
pub(crate) fn simplifies_to_zero(e: &Expr) -> bool {
    if e.is_zero() == Some(true) {
        return true;
    }
    if let Some(zero) = is_zero_polynomial(e) {
        return zero;
    }
    if e.is_number() && is_nonzero_number(e) {
        return false;
    }
    if e.has_cls(C::Float) {
        not_ported("simplify: geometry");
    }
    let expand = |e: &Expr| e.expand(true, &crate::functions::Hints::default());
    let v = expand(e);
    if v.is_Rational() {
        return !v.truthy();
    }
    // sin(t)**2 as 1 - cos(t)**2
    let squares: Vec<(Expr, Expr)> = crate::basic::atoms(e, &[Pattern::Class(C::Sin)])
        .into_iter()
        .map(|s| {
            let c = crate::functions::cos(s.arg(0));
            (s.powi(2), Expr::integer(1) - c.powi(2))
        })
        .collect();
    let v = expand(&v.xreplace(&squares.into_iter().collect()));
    if v.is_cls(C::Zero) || !is_zero_at_a_point(&v) {
        return v.is_cls(C::Zero);
    }
    not_ported("simplify: geometry")
}

/// Whether `e` could be zero for all values of its symbols: it is close to
/// zero for some, or no values are known to be allowed.
fn is_zero_at_a_point(e: &Expr) -> bool {
    use crate::Fact;
    let mut rule = Vec::new();
    for (v, p) in e.free_symbols().into_iter().zip([7i64, 11, 17, 23, 31, 41]) {
        let excluded = [
            Fact::Negative,
            Fact::Nonpositive,
            Fact::Integer,
            Fact::Irrational,
            Fact::Imaginary,
            Fact::Infinite,
        ];
        if excluded.iter().any(|f| v.is(*f) == Some(true)) || v.is(Fact::Rational) == Some(false) {
            return true;
        }
        rule.push((v, Expr::rational(p, 10)));
    }
    let v = e.xreplace(&rule.into_iter().collect());
    !(v.is_number() && is_nonzero_number(&v))
}

/// `trigsimp(e)`.
pub(crate) fn trigsimp(e: &Expr) -> Expr {
    if e.args().is_empty() {
        return e.clone();
    }
    not_ported("trigsimp: geometry")
}

/// `solve(eqs, symbols, set=True)[1]`: the solutions, a value for each symbol,
/// in any order.
pub(crate) fn solve_set(eqs: &[Expr], symbols: &[Expr]) -> Vec<Vec<Expr>> {
    if let ([e, o], [x, y]) = (eqs, symbols)
        && let Some(points) = super::conic::intersect(e, o, x, y)
    {
        return points;
    }
    not_ported("solve: geometry")
}

/// `solve(eqs, symbols)` for two or more equations: a list of tuples.
pub(crate) fn solve_tuples(_eqs: &[Expr], _symbols: &[Expr]) -> Vec<Vec<Expr>> {
    not_ported("solve: geometry")
}

/// `solve(eq, symbol)`: the list of solutions.
pub(crate) fn solve_one(_eq: &Expr, _symbol: &Expr) -> Vec<Expr> {
    not_ported("solve: geometry")
}

/// `Poly(eq, x).real_roots()`; `None` where that raises `DomainError`,
/// `PolynomialError` or `NotImplementedError`.
pub(crate) fn real_roots(_eq: &Expr, _x: &Expr) -> Option<Vec<Expr>> {
    not_ported("Poly.real_roots: geometry")
}

/// `polyutils._nsort(roots, separated=True)[0]`: the real roots, sorted.
pub(crate) fn nsort_real(_roots: Vec<Expr>) -> Vec<Expr> {
    not_ported("_nsort: geometry")
}

/// `elliptic_e(m)`.
pub(crate) fn elliptic_e(_m: &Expr) -> Expr {
    not_ported("elliptic_e: geometry")
}

/// `integrate(f, (x, a, b))`.
pub(crate) fn integrate(_f: &Expr, _limits: &Expr) -> Expr {
    not_ported("integrate: geometry")
}
