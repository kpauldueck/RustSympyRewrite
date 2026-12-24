//! `sympy.series.formal`: formal power series, whose coefficients have a
//! formula.
//!
//! [`compute`] finds the formula (`compute_fps`), [`product`] has the
//! products, compositions and inverses, which only truncate. The args of a
//! `FormalPowerSeries` are `(f, x, x0, dir, Tuple(ak, xk, ind))`: the
//! sequences of the coefficients and of the powers of `x`, and the terms
//! outside of them.

pub mod compute;
pub mod product;

use super::outside::{limit_at_zero, simplify};
use super::sequences::{self, Limits};
use super::series_class::{self, count, formula_from};
use crate::add::add as new_add;
use crate::basic::{Pattern, has};
use crate::construct;
use crate::containers;
use crate::error::{ErrorKind, catch, not_ported, raise, reraise};
use crate::expr::Expr;
use crate::exprtools::{py_ge, py_lt};
use crate::functions::factorials::factorial;
use crate::functions::piecewise::piecewise;
use crate::functions::{Head, call};
use crate::generated::ClassId as C;
use crate::numbers::{self, s};
use crate::ops;
use crate::polyhooks;
use crate::simptools::collect;
use crate::symbol;

/// The head of `Coeff(p, x, n)`: the coefficient of `x**n` in the
/// polynomial `p`.
pub struct CoeffHead;

impl Head for CoeffHead {
    fn class_id(&self) -> C {
        C::Coeff
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let [p, x, n] = args else {
            raise(ErrorKind::TypeError, "Coeff.eval() takes 4 arguments")
        };
        if p.is_polynomial(std::slice::from_ref(x)) != Some(true) || n.is_integer() != Some(true) {
            return None;
        }
        let Some(n) = n.as_int().and_then(|n| n.as_i64()) else {
            not_ported("Expr.coeff(x, n) with a symbolic n")
        };
        Some(p.coeff(x, n, false))
    }
}

/// `isinstance(e, FormalPowerSeries)`.
pub fn is_formal(e: &Expr) -> bool {
    e.is_cls(C::FormalPowerSeries) || is_finite_formal(e)
}

/// `isinstance(e, FiniteFormalPowerSeries)`.
pub fn is_finite_formal(e: &Expr) -> bool {
    matches!(
        e.cls(),
        C::FiniteFormalPowerSeries
            | C::FormalPowerSeriesProduct
            | C::FormalPowerSeriesCompose
            | C::FormalPowerSeriesInverse
    )
}

/// `sequence(formula, (k, start, stop))`.
fn formula(f: &Expr, k: &Expr, start: Expr, stop: Expr) -> Expr {
    sequences::sequence(f, Limits::Full(k.clone(), start, stop))
}

/// `FormalPowerSeries(f, x, x0, dir, (ak, xk, ind))`.
pub fn new(f: Expr, x: &Expr, x0: &Expr, dir: &Expr, [ak, xk, ind]: [Expr; 3]) -> Expr {
    let coefficients = containers::tuple(vec![ak, xk, ind]);
    from_args(vec![f, x.clone(), x0.clone(), dir.clone(), coefficients])
}

/// `FormalPowerSeries(*args)`.
pub fn from_args(args: Vec<Expr>) -> Expr {
    let e = construct::raw(C::FormalPowerSeries, args);
    // __init__ makes sequences of the formula of ak
    let ak = parts(&e).0;
    if !ak.is_cls(C::SeqFormula) {
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'formula'", ak.class_name()),
        );
    }
    e
}

// ---------------------------------------------------------------------------
// properties

/// `self.args[i]`, which a finite series may not have.
fn part(e: &Expr, i: usize) -> &Expr {
    e.args()
        .get(i)
        .unwrap_or_else(|| raise(ErrorKind::IndexError, "tuple index out of range"))
}

/// `series.function`.
pub fn function(e: &Expr) -> Expr {
    if is_finite_formal(e) {
        product::function(e)
    } else {
        part(e, 0).clone()
    }
}

/// `series.x`.
pub fn x(e: &Expr) -> &Expr {
    part(e, 1)
}

/// `series.x0`.
pub fn x0(e: &Expr) -> &Expr {
    part(e, 2)
}

/// `series.dir`.
pub fn dir(e: &Expr) -> &Expr {
    part(e, 3)
}

/// `series.ak`, `series.xk` and `series.ind`.
pub fn parts(e: &Expr) -> (&Expr, &Expr, &Expr) {
    let p = part(e, 4);
    (part(p, 0), part(p, 1), part(p, 2))
}

/// `ak.variables[0]` and `ak.formula`.
fn variable_and_formula(ak: &Expr) -> (Expr, Expr) {
    let k = sequences::variables(ak).swap_remove(0);
    (k, sequences::generator(ak))
}

/// `series.ak_seq`: the coefficients from 1 on.
pub fn ak_seq(e: &Expr) -> Expr {
    let (k, f) = variable_and_formula(parts(e).0);
    formula(&f, &k, s::one(), s::infinity())
}

/// `series.fact_seq`: the factorials.
pub fn fact_seq(e: &Expr) -> Expr {
    let (k, _) = variable_and_formula(parts(e).0);
    formula_from(&factorial(&k), &k, 1)
}

/// `series.bell_coeff_seq`: the coefficients times the factorials.
pub fn bell_coeff_seq(e: &Expr) -> Expr {
    ops::mul(&ak_seq(e), &fact_seq(e))
}

/// `series.sign_seq`: -1, 1, -1, ...
pub fn sign_seq(e: &Expr) -> Expr {
    let (k, _) = variable_and_formula(parts(e).0);
    let signs = containers::tuple(vec![s::negative_one(), s::one()]);
    formula(&signs, &k, s::one(), s::infinity())
}

/// `series.infinite`: with a `Sum`.
pub fn infinite(e: &Expr) -> Expr {
    if is_finite_formal(e) {
        raise(
            ErrorKind::NotImplementedError,
            "No infinite version for an object of FiniteFormalPowerSeries class.",
        );
    }
    let (ak, xk, ind) = parts(e);
    let (k, f) = variable_and_formula(ak);
    let limits = containers::tuple(vec![k, sequences::start(ak), sequences::stop(ak)]);
    let product = ops::mul(&f, &sequences::generator(xk));
    ops::add(ind, &crate::concrete::sum(&product, &[limits.into()]))
}

/// `series._get_pow_x(term)`: the exponent of `x`.
fn pow_x(e: &Expr, term: &Expr) -> Expr {
    let x = x(e);
    let (_, dependent) = term.as_independent(&[Pattern::Expr(x.clone())], None);
    let (base, exp) = dependent.as_base_exp();
    if base.has(x) { exp } else { s::zero() }
}

fn patterns(symbols: &[Expr]) -> Vec<Pattern> {
    symbols.iter().cloned().map(Pattern::Expr).collect()
}

/// The exponent without its terms in the free symbols of the series.
fn constant_pow_x(e: &Expr, term: &Expr, sym: &[Pattern]) -> Expr {
    let p = pow_x(e, term);
    if has(&p, sym) {
        p.as_coeff_add_deps(sym).0
    } else {
        p
    }
}

// ---------------------------------------------------------------------------
// terms

/// `series._eval_term(pt)`.
pub fn eval_term(e: &Expr, pt: &Expr) -> Expr {
    if is_finite_formal(e) {
        raise(
            ErrorKind::NotImplementedError,
            "By the current logic, one can get terms upto a certain order, instead of getting \
             term by term.",
        );
    }
    let (ak, xk, ind) = parts(e);
    let coefficients = catch(|| {
        let power = sequences::coeff(xk, pt);
        // Simplify the coefficients
        (power, simplify(&sequences::coeff(ak, pt)))
    });
    let mut term = match coefficients {
        Ok((power, a)) => ops::mul(&a, &power),
        Err(err) if err.kind == ErrorKind::IndexError => s::zero(),
        Err(err) => reraise(err),
    };
    if ind.truthy() {
        let sym = patterns(&e.free_symbols());
        let zero = numbers::py_eq(pt, &s::zero());
        let mut here = s::zero();
        for t in ind.add_args() {
            let p = constant_pow_x(e, &t, &sym);
            if zero && py_lt(&p, &s::one()) || py_ge(&p, pt) && py_lt(&p, &ops::add(pt, &s::one()))
            {
                here = ops::add(&here, &t);
            }
        }
        term = ops::add(&term, &here);
    }
    collect(&term, &[x(e).clone()], None, false)
}

/// `series.zero_coeff()`.
pub fn zero_coeff(e: &Expr) -> Expr {
    eval_term(e, &s::zero())
}

/// `series.polynomial(n)`: the terms of degree below `n`.
pub fn polynomial(e: &Expr, n: &Expr) -> Expr {
    if is_finite_formal(e) {
        return product::eval_terms(e, n);
    }
    let sym = patterns(&e.free_symbols());
    let mut out = Vec::new();
    for (i, t) in series_class::terms(e).enumerate() {
        let p = constant_pow_x(e, &t, &sym);
        if py_ge(&p, n)
            || p.is_integer() == Some(true)
                && numbers::py_eq(&Expr::integer(i as i64), &ops::add(n, &s::one()))
        {
            break;
        }
        if !t.is_cls(C::Zero) {
            out.push(t);
        }
    }
    new_add(out)
}

/// `series.truncate(n)`: [`polynomial`] and the order of the rest.
pub fn truncate(e: &Expr, n: &Expr) -> Expr {
    let finite = is_finite_formal(e);
    let main = if finite { part(e, 0) } else { e };
    let power = sequences::coeff(parts(main).1, n);
    let mut at = x0(main).clone();
    if !finite && at.is_cls(C::NegativeInfinity) {
        at = s::infinity();
    }
    let polynomial = polynomial(e, n);
    let point = containers::tuple(vec![x(main).clone(), at]);
    ops::add(&polynomial, &crate::order::order(&power, &[point]))
}

// ---------------------------------------------------------------------------
// calculus

/// The coefficients with `term(t, exponent)` for each term `t`: how
/// `_eval_derivative` and `integrate` change the pieces of a formula that
/// has `x` itself.
fn map_pieces(e: &Expr, f: &Expr, term: impl Fn(&Expr, &Expr) -> Expr) -> Expr {
    let xk = pow_x(e, &sequences::generator(parts(e).1));
    let pieces = f.args().iter().map(|piece| {
        if !piece.is_cls(C::ExprCondPair) {
            raise(ErrorKind::TypeError, "cannot unpack non-iterable object");
        }
        let terms = piece.arg(0).add_args();
        let sum = terms.iter().fold(s::zero(), |sum, t| {
            ops::add(&sum, &term(t, &ops::add(&xk, &pow_x(e, t))))
        });
        (sum, piece.arg(1).clone())
    });
    piecewise(pieces.collect())
}

fn no_calculus() -> ! {
    raise(ErrorKind::NotImplementedError, "")
}

/// `series._eval_derivative(v)`.
pub fn eval_derivative(e: &Expr, v: &Expr) -> Expr {
    if is_finite_formal(e) {
        no_calculus();
    }
    let f = function(e).diff(v);
    let (ak, xk, ind) = parts(e);
    let ind = ind.diff(v);
    let (k, a) = variable_and_formula(ak);
    let a = if a.has(v) {
        map_pieces(e, &a, ops::mul)
    } else {
        ops::mul(&a, &pow_x(e, &sequences::generator(xk)))
    };
    let next = a.subs(&k, &ops::add(&k, &s::one()));
    let start = ops::sub(&sequences::start(ak), &s::one());
    let ak = formula(&next, &k, start, sequences::stop(ak));
    new(f, x(e), x0(e), dir(e), [ak, xk.clone(), ind])
}

/// `series.integrate(v)`.
pub fn integrate(e: &Expr, v: &Expr) -> Expr {
    if is_finite_formal(e) {
        no_calculus();
    }
    let f = polyhooks::integrate(&function(e), v);
    let (ak, xk, ind) = parts(e);
    let ind = polyhooks::integrate(ind, v);
    // constant of integration
    let ind = ops::add(&ind, &limit_at_zero(&ops::sub(&f, &ind), v));
    let (k, a) = variable_and_formula(ak);
    let a = if a.has(v) {
        map_pieces(e, &a, |t, p| ops::div(t, &ops::add(p, &s::one())))
    } else {
        let p = pow_x(e, &sequences::generator(xk));
        ops::div(&a, &ops::add(&p, &s::one()))
    };
    let previous = a.subs(&k, &ops::sub(&k, &s::one()));
    let start = ops::add(&sequences::start(ak), &s::one());
    let ak = formula(&previous, &k, start, sequences::stop(ak));
    new(f, x(e), x0(e), dir(e), [ak, xk.clone(), ind])
}

// ---------------------------------------------------------------------------
// operations

/// The ValueErrors for a second series of another kind.
pub(super) fn check_same_point(a: &Expr, b: &Expr) {
    let fail = |msg: &str| -> ! { raise(ErrorKind::ValueError, msg) };
    if !numbers::py_eq(dir(a), dir(b)) {
        fail("Both series should be calculated from the same direction.");
    }
    if !numbers::py_eq(x0(a), x0(b)) {
        fail("Both series should be calculated about the same point.");
    }
}

/// `Add(*[z[0]*z[1] for z in zip(ak[0:count], xk[from:to])])`.
fn first_terms(ak: &Expr, xk: &Expr, from: &Expr, to: &Expr) -> Expr {
    let a = sequences::slice(ak, None, Some(&ops::sub(to, from)), None);
    let powers = sequences::slice(xk, Some(from), Some(to), None);
    new_add(a.iter().zip(&powers).map(|(a, p)| ops::mul(a, p)).collect())
}

/// The terms of `a` or `b` before the start of the other one, which their
/// sum as sequences leaves out.
fn terms_before_overlap(a: &Expr, b: &Expr, xk: &Expr) -> Expr {
    let (sa, sb) = (sequences::start(a), sequences::start(b));
    if crate::exprtools::py_gt(&sa, &sb) {
        first_terms(b, xk, &sb, &sa)
    } else {
        first_terms(a, xk, &sa, &sb)
    }
}

/// `a.__add__(b)`.
pub(super) fn add(a: &Expr, b: &Expr) -> Expr {
    if is_formal(b) {
        check_same_point(a, b);
        let (x, y) = (x(a), x(b));
        let f = ops::add(&function(a), &function(b).subs(y, x));
        if !f.free_symbols().contains(x) {
            return f;
        }
        let ((ak, xk, ind), (bk, _, jnd)) = (parts(a), parts(b));
        let sum = ops::add(ak, bk);
        let save = terms_before_overlap(ak, bk, xk);
        let ind = ops::add(&ops::add(ind, jnd), &save);
        return new(f, x, x0(a), dir(a), [sum, xk.clone(), ind]);
    }
    if !b.has(x(a)) {
        let f = ops::add(&function(a), b);
        let (ak, xk, ind) = parts(a);
        let ind = ops::add(ind, b);
        return new(f, x(a), x0(a), dir(a), [ak.clone(), xk.clone(), ind]);
    }
    new_add(vec![a.clone(), b.clone()])
}

/// `-a`.
pub(super) fn neg(a: &Expr) -> Expr {
    let f = ops::neg(&function(a));
    let (x, x0, dir) = (x(a), x0(a), dir(a));
    let (ak, xk, ind) = parts(a);
    new(f, x, x0, dir, [ops::neg(ak), xk.clone(), ops::neg(ind)])
}

/// `a.__mul__(b)`.
pub(super) fn mul(a: &Expr, b: &Expr) -> Expr {
    if b.has(x(a)) {
        return crate::mul::mul(vec![a.clone(), b.clone()]);
    }
    let f = ops::mul(&function(a), b);
    let (ak, xk, ind) = parts(a);
    let (ak, ind) = (sequences::coeff_mul(ak, b), ops::mul(ind, b));
    new(f, x(a), x0(a), dir(a), [ak, xk.clone(), ind])
}

/// `series.coeff_bell(n)`: the sequence of the Bell polynomials
/// `bell(n, j, coefficients)`.
pub fn coeff_bell(e: &Expr, n: &Expr) -> Expr {
    let last = count(n).as_i64().unwrap_or(i64::MAX);
    let coefficients = bell_coeff_seq(e);
    let inner = (1..=last).map(|j| {
        let to = ops::add(&ops::sub(n, &Expr::integer(j)), &s::one());
        let symbols = sequences::slice(&coefficients, None, Some(&to), None);
        call(
            C::Bell,
            vec![n.clone(), Expr::integer(j), containers::tuple(symbols)],
        )
    });
    let inner = containers::tuple(inner.collect());
    let k = symbol::dummy(Some("k"), &[]);
    formula(&inner, &k, s::one(), s::infinity())
}
