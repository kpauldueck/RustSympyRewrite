//! What `sympy.geometry` needs of packages that other teams port:
//! `simplify`, `solve`, matrices, ... One thin wrapper each, to be connected
//! when they land.
//!
//! Until then each answers the cases whose answer is known without the
//! package, and raises `NotPortedYet` for the others.

use rsympy_num::{Int, Rational};

use crate::basic::Pattern;
use crate::error::{ErrorKind, catch_any, not_ported};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::matrices::reductions::{ISZERO, SIMPLIFY};
use crate::matrices::{Mat, MatClass};
use crate::numbers::s;
use crate::ops;
use crate::solver_calls;
pub(crate) use crate::solver_calls::{nsort_real, solve_one, solve_tuples};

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

/// Whether `e` is a Rational times `tan(c)` for a Rational `c`, or one
/// times pi below `pi/4` (from there on `simplify` turns it around).
fn is_tangent(e: &Expr) -> bool {
    let (_, t) = e.as_coeff_Mul(true);
    if !t.is_cls(C::Tan) {
        return false;
    }
    let (c, x) = t.arg(0).as_coeff_Mul(true);
    match c.as_rational() {
        Some(_) if x.is_cls(C::One) => true,
        Some(c) if x.is_cls(C::Pi) => {
            !c.is_negative() && &c * &Rational::from(4) < Rational::from(1)
        }
        _ => false,
    }
}

/// Whether `simplify(e)` is `e`: a monomial, or a sum of monomials with no
/// variable in common and of surds, with rational coefficients. (Checked on
/// thousands of random ones against SymPy: `oracle/gen_diff_geometry.py`.)
fn is_simple(e: &Expr) -> bool {
    if !e.is_Add() {
        return monomial_symbols(e, -1000).is_some() || is_tangent(e);
    }
    if let Some(i) = e.args().iter().position(is_tangent) {
        // one of these, and numbers
        return e
            .args()
            .iter()
            .enumerate()
            .all(|(j, t)| i == j || monomial_symbols(t, 1).is_some_and(|v| v.is_empty()));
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
    crate::simplify::simplify(e)
}

// ---------------------------------------------------------------------------
// nsimplify

/// `nsimplify(f, rational=True)` of a Float: `_real_to_rational`.
///
/// It first asks mpmath's `identify`, and takes the answer if it is a
/// fraction; else it reads the printed digits.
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
    // the digits: r = Rational(str(fl/d))*d
    let fl = ops::abs(f);
    let positive = rsympy_mpf::mpf_abs(m, prec, rsympy_mpf::Rnd::Nearest);
    let approx = rsympy_mpf::to_float(&positive, false, rsympy_mpf::Rnd::Nearest).unwrap_or(0.0);
    if !(1e-20..=1e20).contains(&approx) {
        not_ported("nsimplify: a Float out of range");
    }
    let sign = |r: Expr| if m.sign == 1 { ops::neg(&r) } else { r };
    let dps = rsympy_mpf::prec_to_dps(prec).min(15);
    let tol = rsympy_mpf::from_float(
        format!("1e-{dps}").parse().expect("a float"),
        53,
        rsympy_mpf::Rnd::Nearest,
    );
    if let Some(text) = super::identify::identify(&positive, &tol) {
        let r = crate::sympify::sympify_str(&text, true);
        if r.is_Rational() && r.truthy() {
            return sign(r);
        }
    }
    // the digits: r = Rational(str(fl/d))*d
    let k = (approx.ln() / std::f64::consts::LN_10).trunc() as i64;
    let d = Expr::integer(10).powi(k);
    let digits = parse_decimal(&ops::div(&fl, &d).to_string());
    let d = d.as_rational().expect("a power of ten");
    sign(Expr::from_rational(&(&digits * &d)))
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
    crate::simplify::constant::equals(a, b)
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

/// `Matrix(rows)`.
fn matrix(rows: Rows) -> Mat {
    let (n, m) = (rows.len(), rows.first().map_or(0, Vec::len));
    Mat::new(MatClass::Dense, n, m, rows.into_iter().flatten().collect())
}

/// The rank `Point.affine_rank` asks for.
pub(crate) fn affine_rank(rows: Rows) -> usize {
    matrix(rows).rank(&affine_zero, SIMPLIFY)
}

/// `Matrix(rows).rank()`.
pub(crate) fn rank(rows: Rows) -> usize {
    matrix(rows).rank(ISZERO, SIMPLIFY)
}

/// `Matrix(rows).rref()`: the rows and the pivots.
pub(crate) fn rref(rows: Rows) -> (Rows, Vec<usize>) {
    let (m, pivots) = matrix(rows).rref(ISZERO, SIMPLIFY, true);
    (m.tolist(), pivots)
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

/// `solve(eqs, *syms, dict=True)[0]`, a value for each symbol; `None` if
/// there is no solution.
pub(crate) fn solve_linear(eqs: &[Expr], syms: &[Expr]) -> Option<Vec<Expr>> {
    solve_simple(eqs, syms).unwrap_or_else(|| first_solution(eqs, syms))
}

/// `solve(eq, t)`.
pub(crate) fn solve_single(eq: &Expr, t: &Expr) -> Vec<Expr> {
    match solve_simple(std::slice::from_ref(eq), std::slice::from_ref(t)) {
        Some(v) => v.unwrap_or_default(),
        None => solve_one(eq, t),
    }
}

fn first_solution(eqs: &[Expr], syms: &[Expr]) -> Option<Vec<Expr>> {
    let sol = solver_calls::solve_dicts(eqs, syms).into_iter().next()?;
    let value = |x: &Expr| sol.iter().find(|(k, _)| k == x).map(|(_, v)| v.clone());
    let values: Option<Vec<Expr>> = syms.iter().map(value).collect();
    Some(values.unwrap_or_else(|| not_ported("solve: a symbol without a value")))
}

/// [`solve_linear`] without the solvers, for equations that are linear in
/// `syms` with rational coefficients; `None` for others.
fn solve_simple(eqs: &[Expr], syms: &[Expr]) -> Option<Option<Vec<Expr>>> {
    if let [t] = syms
        && let Some(v) = super::conic::solve_quadratics(eqs, t)
    {
        return Some(v.map(|v| vec![v]));
    }
    let mut rows: Rows = Vec::new();
    for eq in eqs {
        let eq = eq.expand(true, &crate::functions::Hints::default());
        let mut c = crate::linear::linear_coeffs(&eq, syms)?;
        let b = ops::neg(&c.pop().expect("the constant term"));
        if !c.iter().all(Expr::is_Rational) || !is_simple(&b) {
            return None;
        }
        c.push(b);
        rows.push(c);
    }
    let n = syms.len();
    // (a constant that could be zero: conditions on its symbols)
    let numbers = rows.iter().all(|r| r[n].free_symbols().is_empty());
    let (rows, pivots) = rref(rows);
    if pivots.contains(&n) {
        if !numbers {
            return None;
        }
        return Some(None);
    }
    if pivots.len() < n {
        if pivots.is_empty() && n == 1 {
            // solve(0, t) and solve([0, 0], t) are []
            return Some(None);
        }
        return None;
    }
    let expand = |e: &Expr| e.expand(true, &crate::functions::Hints::default());
    Some(Some((0..n).map(|i| expand(&rows[i][n])).collect()))
}

/// [`solve_linear`] for equations with Floats: `solve` makes them fractions
/// first, and the solution's numbers Floats again.
pub(crate) fn solve_floats(eqs: &[Expr], syms: &[Expr]) -> Option<Vec<Expr>> {
    if !eqs.iter().any(|e| e.has_cls(C::Float)) {
        return solve_linear(eqs, syms);
    }
    let rational: Vec<Expr> = eqs.iter().map(rationalize).collect();
    match solve_simple(&rational, syms) {
        Some(None) => None,
        Some(Some(v)) if v.iter().all(Expr::is_Number) => {
            let nfloat = |v: &Expr| crate::numbers::float_of_number(v, rsympy_mpf::dps_to_prec(15));
            Some(v.iter().map(nfloat).collect())
        }
        _ => first_solution(eqs, syms),
    }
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
    match solve_simple(&eqs, symbols) {
        Some(None) => vec![],
        Some(Some(v)) => vec![symbols.iter().cloned().zip(v).collect()],
        None => solver_calls::solve_dicts(&eqs, symbols),
    }
}

/// `cancel(a/b).is_constant()` for two linear forms: whether one is a
/// multiple of the other.
pub(crate) fn is_proportional(a: &Expr, b: &Expr) -> bool {
    let q = cancel(&ops::div(a, b));
    crate::simplify::constant::is_constant(&q, &[]) == Some(true)
}

/// `cancel(e)`.
pub(crate) fn cancel(e: &Expr) -> Expr {
    crate::polyhooks::cancel(e)
}

/// `trigsimp(simplify(e)) is S.Zero`.
pub(crate) fn simplifies_to_zero(e: &Expr) -> bool {
    trigsimp(&simplify(e)).is_cls(C::Zero)
}

/// `trigsimp(e)`.
pub(crate) fn trigsimp(e: &Expr) -> Expr {
    crate::trigsimp::trigsimp(e)
}

/// `solve(eqs, symbols, set=True)[1]`: the solutions, a value for each symbol,
/// in any order.
pub(crate) fn solve_set(eqs: &[Expr], symbols: &[Expr]) -> Vec<Vec<Expr>> {
    if let ([e, o], [x, y]) = (eqs, symbols)
        && let Some(points) = super::conic::intersect(e, o, x, y)
    {
        return points;
    }
    solver_calls::solve_set(eqs, symbols)
}

/// `Poly(eq, x).real_roots()`; `None` where that raises `DomainError`,
/// `PolynomialError` or `NotImplementedError`.
pub(crate) fn real_roots(eq: &Expr, x: &Expr) -> Option<Vec<Expr>> {
    let kinds = [
        ErrorKind::DomainError,
        ErrorKind::PolynomialError,
        ErrorKind::NotImplementedError,
    ];
    catch_any(&kinds, || solver_calls::real_roots(eq, x)).ok()
}

/// `elliptic_e(m)`.
pub(crate) fn elliptic_e(m: &Expr) -> Expr {
    crate::functions::call(C::EllipticE, vec![m.clone()])
}

/// `integrate(f, (x, a, b))`.
pub(crate) fn integrate(f: &Expr, limits: &Expr) -> Expr {
    crate::polyhooks::integrate(f, limits)
}
