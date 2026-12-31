//! `sympy.core.exprtools` (`factor_terms`, `gcd_terms`, `Factors`, `Term`,
//! `decompose_power`, `_monotonic_sign`, `_mask_nc`, `factor_nc`) and the
//! core-hosted `sympy.simplify.radsimp` helpers `fraction`, `numer` and
//! `denom`.
//!
//! Ported from `sympy/core/exprtools.py`. Calls to `xreplace`, `subs` and
//! `is_polynomial` go through [`via`], which picks the matching form of
//! the subs unit's methods.

use rsympy_num::InOrder;
use std::sync::LazyLock;

use rsympy_num::Int;

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::generated::{ClassId as C, Tag};
use crate::mul::keep_coeff;
use crate::numbers::s;
use crate::ops;
use crate::py::PyDict;

/// `_eps`: `Dummy(positive=True)`, made once when SymPy imports exprtools.
/// Its index only has to differ from every other Dummy's.
static EPS: LazyLock<Expr> = LazyLock::new(|| {
    crate::symbol::dummy_with_index("Dummy_0", u64::MAX, &[(Fact::Positive, true)])
});

/// `_eps`, the positive Dummy `_monotonic_sign` uses for "just above 0".
pub fn eps() -> Expr {
    EPS.clone()
}

/// Thin adapters from the `(old, new)` lists exprtools builds to the subs
/// unit's `xreplace`/`subs`, keeping SymPy's distinction between a dict
/// argument (`subs` sorts it) and a list argument (`subs` keeps its order).
pub(crate) mod via {
    use super::*;
    use crate::basic::{SubsArgs, subs as basic_subs, xreplace as basic_xreplace};

    /// `e.xreplace(dict(rule))`.
    pub fn xreplace(e: &Expr, rule: &[(Expr, Expr)]) -> Expr {
        let d: PyDict<Expr, Expr> = rule.iter().cloned().collect();
        basic_xreplace(e, &d)
    }

    /// `e.subs(d)` for a dict `d` built from `pairs` in order.
    pub fn subs_dict(e: &Expr, pairs: &[(Expr, Expr)]) -> Expr {
        let d: PyDict<Expr, Expr> = pairs.iter().cloned().collect();
        basic_subs(e, SubsArgs::Unordered(d.into_iter().collect()), false)
    }

    /// `e.subs(list_of_pairs)`.
    pub fn subs_list(e: &Expr, pairs: &[(Expr, Expr)]) -> Expr {
        basic_subs(e, SubsArgs::Sequence(pairs.to_vec()), false)
    }

    /// `e.subs(old, new)`.
    pub fn subs(e: &Expr, old: &Expr, new: &Expr) -> Expr {
        e.subs(old, new)
    }

    /// `bool(e.is_polynomial())`: `None` is falsy.
    pub fn is_polynomial(e: &Expr) -> bool {
        e.is_polynomial(&[]) == Some(true)
    }
}

// ---------------------------------------------------------------------------
// Python comparisons

fn is_float_nan(e: &Expr) -> bool {
    e.as_float().is_some_and(|(m, _)| *m == rsympy_mpf::FNAN)
}

/// Whether `a <= b` or `a >= b` involves a NaN Float, which `Float._Frel`
/// compares as false against a Rational or a Float (`mpf_le`/`mpf_ge`).
fn nan_float_comparison(a: &Expr, b: &Expr) -> bool {
    if !(is_float_nan(a) || is_float_nan(b)) {
        return false;
    }
    let plain = |e: &Expr| e.is_Rational() || e.is_Float();
    if !(plain(a) && plain(b)) {
        not_ported("comparison of a NaN Float with a non-Rational");
    }
    true
}

/// `bool(a < b)` for SymPy objects.
pub(crate) fn py_lt(a: &Expr, b: &Expr) -> bool {
    crate::relational::lt(a, b).truthy()
}

/// `bool(a > b)`: `a.__gt__(b)`, which decides as `b < a` does.
pub(crate) fn py_gt(a: &Expr, b: &Expr) -> bool {
    crate::relational::lt(b, a).truthy()
}

/// `bool(a <= b)`: `not (b < a)`, but false for a NaN Float.
pub(crate) fn py_le(a: &Expr, b: &Expr) -> bool {
    if nan_float_comparison(a, b) {
        return false;
    }
    !py_lt(b, a)
}

/// `bool(a >= b)`: `not (a < b)`, but false for a NaN Float.
pub(crate) fn py_ge(a: &Expr, b: &Expr) -> bool {
    if nan_float_comparison(a, b) {
        return false;
    }
    !py_lt(a, b)
}

// ---------------------------------------------------------------------------
// Exponents: Python ints or SymPy objects

/// A value of a `Factors` dict. SymPy keeps an exponent as a SymPy object
/// or as a Python `int` (`Term` counts powers in a `defaultdict(int)`), and
/// the difference shows: `Factors.as_expr` treats an `Integer` exponent
/// differently from an `int` one, and an `int` has no SymPy methods.
#[derive(Clone, Debug)]
pub enum Exponent {
    /// A Python `int`.
    Int(Int),
    /// A Python `float`.
    Float(f64),
    /// A SymPy object.
    Expr(Expr),
}

impl Exponent {
    /// The Python int `i`.
    pub fn int(i: i64) -> Exponent {
        Exponent::Int(Int::small(i))
    }

    /// `sympify(self)`.
    pub fn to_expr(&self) -> Expr {
        match self {
            Exponent::Int(i) => Expr::integer(i.clone()),
            Exponent::Float(x) => crate::numbers::float_from_f64(*x),
            Exponent::Expr(e) => e.clone(),
        }
    }

    /// `_isnumber(self)`: a Python int or a SymPy Number.
    pub fn is_number(&self) -> bool {
        match self {
            Exponent::Int(_) | Exponent::Float(_) => true,
            Exponent::Expr(e) => e.is_Number(),
        }
    }

    /// `bool(self)`.
    pub fn truthy(&self) -> bool {
        match self {
            Exponent::Int(i) => !i.is_zero(),
            Exponent::Float(x) => *x != 0.0,
            Exponent::Expr(e) => e.truthy(),
        }
    }

    /// `self == other`: an int equals an `Integer` of the same value and
    /// nothing else; SymPy objects compare structurally.
    pub fn py_eq(&self, other: &Exponent) -> bool {
        match (self, other) {
            (Exponent::Int(a), Exponent::Int(b)) => a == b,
            (Exponent::Int(i), Exponent::Expr(e)) | (Exponent::Expr(e), Exponent::Int(i)) => {
                e.is_Integer() && e.p() == *i
            }
            (Exponent::Expr(a), Exponent::Expr(b)) => a == b,
            (Exponent::Float(a), Exponent::Float(b)) => a == b,
            _ => crate::numbers::py_eq(&self.to_expr(), &other.to_expr()),
        }
    }

    /// `self + other`: int arithmetic for two ints, else SymPy's (an int
    /// operand is sympified).
    pub fn add(&self, other: &Exponent) -> Exponent {
        match (self, other) {
            (Exponent::Int(a), Exponent::Int(b)) => Exponent::Int(a + b),
            (Exponent::Float(a), Exponent::Float(b)) => Exponent::Float(a + b),
            (Exponent::Int(_), Exponent::Float(_)) | (Exponent::Float(_), Exponent::Int(_)) => {
                int_and_float()
            }
            _ => Exponent::Expr(ops::add(&self.to_expr(), &other.to_expr())),
        }
    }

    /// `self - other`.
    pub fn sub(&self, other: &Exponent) -> Exponent {
        match (self, other) {
            (Exponent::Int(a), Exponent::Int(b)) => Exponent::Int(a - b),
            (Exponent::Float(a), Exponent::Float(b)) => Exponent::Float(a - b),
            (Exponent::Int(_), Exponent::Float(_)) | (Exponent::Float(_), Exponent::Int(_)) => {
                int_and_float()
            }
            _ => Exponent::Expr(ops::sub(&self.to_expr(), &other.to_expr())),
        }
    }

    /// `-self`.
    pub fn neg(&self) -> Exponent {
        match self {
            Exponent::Int(a) => Exponent::Int(-a),
            Exponent::Float(a) => Exponent::Float(-a),
            Exponent::Expr(e) => Exponent::Expr(ops::neg(e)),
        }
    }

    /// `self * other`.
    pub fn mul(&self, other: &Exponent) -> Exponent {
        match (self, other) {
            (Exponent::Int(a), Exponent::Int(b)) => Exponent::Int(a * b),
            (Exponent::Float(a), Exponent::Float(b)) => Exponent::Float(a * b),
            (Exponent::Int(_), Exponent::Float(_)) | (Exponent::Float(_), Exponent::Int(_)) => {
                int_and_float()
            }
            _ => Exponent::Expr(ops::mul(&self.to_expr(), &other.to_expr())),
        }
    }

    /// `self*n` for a Python int `n`.
    pub fn mul_int(&self, n: &Int) -> Exponent {
        match self {
            Exponent::Int(a) => Exponent::Int(a * n),
            Exponent::Float(_) => int_and_float(),
            Exponent::Expr(e) => Exponent::Expr(ops::mul(e, &Expr::integer(n.clone()))),
        }
    }

    /// `bool(self > other)`.
    pub fn gt(&self, other: &Exponent) -> bool {
        match (self, other) {
            (Exponent::Int(a), Exponent::Int(b)) => a > b,
            _ => py_gt(&self.to_expr(), &other.to_expr()),
        }
    }

    /// `bool(self < other)`.
    pub fn lt(&self, other: &Exponent) -> bool {
        match (self, other) {
            (Exponent::Int(a), Exponent::Int(b)) => a < b,
            _ => py_lt(&self.to_expr(), &other.to_expr()),
        }
    }

    /// `bool(self <= other)`.
    pub fn le(&self, other: &Exponent) -> bool {
        match (self, other) {
            (Exponent::Int(a), Exponent::Int(b)) => a <= b,
            _ => py_le(&self.to_expr(), &other.to_expr()),
        }
    }

    /// `bool(self >= other)`.
    pub fn ge(&self, other: &Exponent) -> bool {
        match (self, other) {
            (Exponent::Int(a), Exponent::Int(b)) => a >= b,
            _ => py_ge(&self.to_expr(), &other.to_expr()),
        }
    }

    /// `self.extract_additively(c)`, which a Python int does not have.
    fn extract_additively(&self, c: &Exponent) -> Option<Expr> {
        match self {
            Exponent::Int(_) => int_has_no("extract_additively"),
            Exponent::Float(_) => not_ported("a float exponent in extract_additively"),
            Exponent::Expr(e) => e.extract_additively(&c.to_expr()),
        }
    }

    /// `self.as_coeff_Add()`, which a Python int does not have.
    #[allow(non_snake_case)]
    fn as_coeff_Add(&self) -> (Expr, Expr) {
        match self {
            Exponent::Int(_) => int_has_no("as_coeff_Add"),
            Exponent::Float(_) => not_ported("a float exponent in as_coeff_Add"),
            Exponent::Expr(e) => e.as_coeff_Add(false),
        }
    }
}

fn int_and_float() -> ! {
    not_ported("arithmetic of an int and a float exponent")
}

fn int_has_no(attr: &str) -> ! {
    raise(
        ErrorKind::AttributeError,
        format!("'int' object has no attribute '{attr}'"),
    )
}

/// `_isnumber(i)`: `isinstance(i, (SYMPY_INTS, float)) or i.is_Number`.
pub fn isnumber(i: &Exponent) -> bool {
    i.is_number()
}

// ---------------------------------------------------------------------------
// _monotonic_sign

/// `_monotonic_sign(expr)`: the closest number to zero that `expr` can
/// reach, with `_eps` standing for "just above 0" (None if unknown).
pub fn monotonic_sign(e: &Expr) -> Option<Expr> {
    if e.is_extended_real() != Some(true) {
        return None;
    }

    let neg = ops::neg(e);
    if neg.is_Symbol() {
        let rv = monotonic_sign(&neg);
        return rv.map(|rv| ops::neg(&rv));
    }

    if !e.is_Add() && e.as_numer_denom().1.is_number() {
        let s = e;
        let int = |n: i64| Some(Expr::integer(n));
        if s.is_prime() == Some(true) {
            return if s.is_odd() == Some(true) {
                int(3)
            } else {
                int(2)
            };
        } else if s.is_composite() == Some(true) {
            return if s.is_odd() == Some(true) {
                int(9)
            } else {
                int(4)
            };
        } else if s.is_positive() == Some(true) {
            if s.is_even() == Some(true) {
                return if s.is_prime() == Some(false) {
                    int(4)
                } else {
                    int(2)
                };
            } else if s.is_integer() == Some(true) {
                return Some(s::one());
            } else {
                return Some(eps());
            }
        } else if s.is_extended_negative() == Some(true) {
            if s.is_even() == Some(true) {
                return int(-2);
            } else if s.is_integer() == Some(true) {
                return Some(s::negative_one());
            } else {
                return Some(ops::neg(&eps()));
            }
        }
        if s.is_zero() == Some(true)
            || s.is_extended_nonpositive() == Some(true)
            || s.is_extended_nonnegative() == Some(true)
        {
            return Some(s::zero());
        }
        return None;
    }

    // univariate polynomial
    let dummy = |name: &str, fact: Fact| Some(crate::symbol::dummy(Some(name), &[(fact, true)]));
    let free = e.free_symbols();
    if free.len() == 1 {
        if via::is_polynomial(e) {
            let x = &free[0];
            let mut x0 = monotonic_sign(x);
            if x0
                .as_ref()
                .is_some_and(|v| *v == eps() || *v == ops::neg(&eps()))
            {
                x0 = Some(s::zero());
            }
            if let Some(x0) = x0 {
                return monotonic_sign_univariate(e, x, &x0);
            }
        } else {
            let (n, d) = e.as_numer_denom();
            let mut den = None;
            if n.is_number() {
                den = monotonic_sign(&d);
            } else if !d.is_number() && monotonic_sign(&n).is_some() {
                den = monotonic_sign(&d);
            }
            if let Some(den) = den
                && (den.is_positive() == Some(true) || den.is_negative() == Some(true))
            {
                let v = ops::mul(&n, &den);
                if v.is_positive() == Some(true) {
                    return dummy("pos", Fact::Positive);
                } else if v.is_nonnegative() == Some(true) {
                    return dummy("nneg", Fact::Nonnegative);
                } else if v.is_negative() == Some(true) {
                    return dummy("neg", Fact::Negative);
                } else if v.is_nonpositive() == Some(true) {
                    return dummy("npos", Fact::Nonpositive);
                }
            }
        }
        return None;
    }

    // multivariate
    let (c, a) = e.as_coeff_Add(false);
    let mut v: Option<Expr> = None;
    if !via::is_polynomial(&a) {
        // F/A or A/F where A is a number and F is a signed, rational monomial
        let (n, d) = a.as_numer_denom();
        if !(n.is_number() || d.is_number()) {
            return None;
        }
        if (a.is_Mul() || a.is_Pow())
            && a.is_rational() == Some(true)
            && a.atoms_where(|p| p.is_cls(C::Pow))
                .iter()
                .filter(|p| p.is_Pow())
                .all(|p| p.arg(1).is_Integer())
            && (a.is_positive() == Some(true) || a.is_negative() == Some(true))
        {
            let mut vv = s::one();
            for ai in a.mul_args() {
                if ai.is_number() {
                    vv = ops::mul(&vv, &ai);
                    continue;
                }
                let mut reps = Vec::new();
                for x in ai.free_symbols() {
                    let r = monotonic_sign(&x)?;
                    reps.push((x, r));
                }
                vv = ops::mul(&vv, &via::subs_dict(&ai, &reps));
            }
            v = Some(vv);
        }
    } else if c.truthy() {
        // signed linear expression
        if !a
            .atoms_where(|p| p.is_cls(C::Pow))
            .iter()
            .any(|p| !p.is_number())
            && (a.is_nonpositive() == Some(true) || a.is_nonnegative() == Some(true))
        {
            let mut p = Vec::new();
            for i in a.free_symbols() {
                let vi = monotonic_sign(&i)?;
                let vi = if vi.truthy() {
                    vi
                } else if i.is_nonnegative() == Some(true) {
                    eps()
                } else {
                    ops::neg(&eps())
                };
                p.push((i, vi));
            }
            v = Some(via::xreplace(&a, &p));
        }
    }
    if let Some(v) = v {
        let rv = ops::add(&v, &c);
        if v.is_nonnegative() == Some(true) && rv.is_positive() == Some(true) {
            return Some(via::subs(&rv, &eps(), &s::zero()));
        }
        if v.is_nonpositive() == Some(true) && rv.is_negative() == Some(true) {
            return Some(via::subs(&rv, &eps(), &s::zero()));
        }
    }
    None
}

/// The branch of `_monotonic_sign` for a polynomial in the one Symbol `x`,
/// whose own value closest to 0 is `x0`.
fn monotonic_sign_univariate(e: &Expr, x: &Expr, x0: &Expr) -> Option<Expr> {
    use crate::univariate::{RootSides, root_sides};
    let yes = |v: Option<bool>| v == Some(true);
    let dummy = |name: &str, fact: Fact| Some(crate::symbol::dummy(Some(name), &[(fact, true)]));
    let d = e.diff(x);
    let sides = if d.is_number() {
        // no roots
        RootSides {
            none_above: true,
            none_below: true,
        }
    } else {
        root_sides(&d, x, x0)
    };
    let y = via::subs(e, x, x0);
    if yes(x.is_nonnegative()) && sides.none_above {
        if yes(y.is_nonnegative()) && yes(d.is_positive()) {
            if !y.truthy() {
                return dummy("nneg", Fact::Nonnegative);
            } else if yes(y.is_positive()) {
                return Some(y);
            } else {
                return dummy("pos", Fact::Positive);
            }
        }
        if yes(y.is_nonpositive()) && yes(d.is_negative()) {
            if !y.truthy() {
                return dummy("npos", Fact::Nonpositive);
            } else if yes(y.is_negative()) {
                return Some(y);
            } else {
                return dummy("neg", Fact::Negative);
            }
        }
    } else if yes(x.is_nonpositive()) && sides.none_below {
        if yes(y.is_nonnegative()) && yes(d.is_negative()) {
            return if y.truthy() {
                dummy("pos", Fact::Positive)
            } else {
                dummy("nneg", Fact::Nonnegative)
            };
        }
        if yes(y.is_nonpositive()) && yes(d.is_positive()) {
            return if y.truthy() {
                dummy("neg", Fact::Negative)
            } else {
                dummy("npos", Fact::Nonpositive)
            };
        }
    }
    None
}

// ---------------------------------------------------------------------------
// decompose_power

/// `decompose_power(expr)`: `(base, integer exponent)`, the exponent a
/// Python int.
pub fn decompose_power_int(e: &Expr) -> (Expr, Int) {
    let expr = e;
    let (mut base, exp) = expr.as_base_exp();
    if exp.is_Number() {
        if exp.is_Rational() {
            if !exp.is_Integer() {
                base = crate::power::pow(&base, &Expr::rational(1, exp.q()));
            }
            (base, exp.p())
        } else {
            (expr.clone(), Int::ONE)
        }
    } else {
        let (exp, tail) = exp.as_coeff_Mul(true);
        if exp.is_cls(C::NegativeOne) {
            (crate::power::pow(&base, &tail), Int::NEG_ONE)
        } else if !exp.is_cls(C::One) {
            let tail = keep_coeff(&Expr::rational(1, exp.q()), &tail, true, false);
            (crate::power::pow(&base, &tail), exp.p())
        } else {
            (expr.clone(), Int::ONE)
        }
    }
}

/// `decompose_power(expr)` with the exponent as an `i64`; an exponent
/// beyond `i64` is `NotPortedYet` here.
pub fn decompose_power(e: &Expr) -> (Expr, i64) {
    let (base, e) = decompose_power_int(e);
    let e = e
        .as_i64()
        .unwrap_or_else(|| not_ported("decompose_power: an exponent beyond i64"));
    (base, e)
}

/// `decompose_power_rat(expr)`: `(base, Rational exponent)`; a non-Rational
/// exponent only has its integer coefficient separated.
pub fn decompose_power_rat(e: &Expr) -> (Expr, Expr) {
    let (base, exp) = e.as_base_exp();
    if !exp.is_Rational() {
        let (base, exp_i) = decompose_power_int(e);
        return (base, Expr::integer(exp_i));
    }
    (base, exp)
}

// ---------------------------------------------------------------------------
// Factors

/// `Factors`: an efficient representation of `f_1*f_2*...*f_n` as a dict
/// `{base: exponent}`.
#[derive(Clone)]
pub struct Factors {
    /// `self.factors`, in insertion order.
    pub factors: PyDict<Expr, Exponent>,
    /// Whether `factors` is a `defaultdict(int)` (what `Term` builds, and
    /// what `dict.copy()` of one keeps): looking up a missing key then
    /// inserts and returns 0. Only `Factors.normal` looks keys up that way.
    pub defaultdict: bool,
}

impl std::fmt::Debug for Factors {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("Factors(")?;
        f.debug_map().entries(self.factors.iter()).finish()?;
        f.write_str(")")
    }
}

impl Default for Factors {
    fn default() -> Self {
        Factors::new()
    }
}

fn one_exp() -> Exponent {
    Exponent::Expr(s::one())
}

/// How `Factors(e)` fails for a `Basic` with args that is not an Expr: it
/// is copied and used like a dict. A Tuple can be iterated and indexed, so
/// one that holds 1, -1 or I gets as far as popping an item.
fn non_expr_error(e: &Expr) -> ! {
    if e.class_name() == "Dict" {
        not_ported("Factors of a Dict");
    }
    if e.is_cls(C::Tuple) {
        for k in e.args() {
            if k.is_cls(C::ImaginaryUnit) {
                raise(
                    ErrorKind::TypeError,
                    "tuple indices must be integers or slices",
                );
            }
            let index = if k.is_cls(C::One) {
                1
            } else if k.is_cls(C::NegativeOne) {
                e.args().len() - 1
            } else {
                continue;
            };
            match e.args().get(index) {
                None => raise(ErrorKind::IndexError, "tuple index out of range"),
                Some(v) if v.is_Number() => raise(
                    ErrorKind::AttributeError,
                    "'Tuple' object has no attribute 'pop'",
                ),
                Some(_) => {}
            }
        }
    }
    raise(ErrorKind::TypeError, "expecting Expr or dictionary")
}

/// Whether sorting `e` among other expressions can raise: a nan (which
/// does not compare) or an object that is not an Expr (which an Add or a
/// Mul cannot order) somewhere in it.
fn sorting_can_fail(e: &Expr) -> bool {
    e.is_cls(C::NaN) || !e.is_a(Tag::Expr) || e.args().iter().any(sorting_can_fail)
}

/// `del d[k]`.
fn del(d: &mut PyDict<Expr, Exponent>, k: &Expr) {
    if d.remove(k).is_none() {
        raise(ErrorKind::KeyError, format!("{k}"));
    }
}

/// `d[k]`.
fn getitem(d: &PyDict<Expr, Exponent>, k: &Expr) -> Exponent {
    d.get(k)
        .cloned()
        .unwrap_or_else(|| raise(ErrorKind::KeyError, format!("{k}")))
}

impl Factors {
    /// `Factors()` (also `Factors(None)` and `Factors(S.One)`).
    pub fn new() -> Factors {
        Factors {
            factors: PyDict::new(),
            defaultdict: false,
        }
    }

    /// `Factors(S.Zero)`: `{0: 1}`.
    fn zero() -> Factors {
        let mut factors = PyDict::new();
        factors.insert(s::zero(), one_exp());
        Factors {
            factors,
            defaultdict: false,
        }
    }

    /// `Factors(expr)` for a SymPy object (a Python int or float is
    /// sympified first, so pass its SymPy number).
    pub fn from_expr(factors: &Expr) -> Factors {
        if factors.is_cls(C::One) {
            // factors in (None, S.One)
            return Factors::new();
        }
        if factors.is_cls(C::Zero) {
            // factors is S.Zero or factors == 0
            return Factors::zero();
        }
        if factors.is_Number() {
            let mut n = factors.clone();
            let mut d = PyDict::new();
            if py_lt(&n, &s::zero()) {
                d.insert(s::negative_one(), one_exp());
                n = ops::neg(&n);
            }
            if !n.is_cls(C::One) {
                if n.is_Float() || n.is_Integer() || n.is_cls(C::Infinity) {
                    d.insert(n, one_exp());
                } else if n.is_Rational() {
                    // since we're processing Numbers, the denominator is
                    // stored with a negative exponent; all other factors
                    // are left .
                    if !n.p().is_one() {
                        d.insert(Expr::integer(n.p()), one_exp());
                    }
                    d.insert(Expr::integer(n.q()), Exponent::Expr(s::negative_one()));
                } else {
                    raise(
                        ErrorKind::ValueError,
                        format!("Expected Float|Rational|Integer, not {n}"),
                    );
                }
            }
            return Factors {
                factors: d,
                defaultdict: false,
            };
        }
        if factors.args().is_empty() {
            let mut d = PyDict::new();
            d.insert(factors.clone(), one_exp());
            return Factors {
                factors: d,
                defaultdict: false,
            };
        }
        if !factors.is_a(Tag::Expr) {
            non_expr_error(factors);
        }
        let (mut c, nc) = factors.args_cnc(true);
        let i = c.iter().filter(|a| a.is_cls(C::ImaginaryUnit)).count();
        c.retain(|a| !a.is_cls(C::ImaginaryUnit));
        let mut d = crate::mul::from_args(c, None).as_powers_dict();
        // Handle all rational Coefficients
        let keys: Vec<Expr> = d.keys().cloned().collect();
        for f in keys {
            if f.is_Rational() && !f.is_Integer() {
                let (p, q) = (Expr::integer(f.p()), Expr::integer(f.q()));
                let vp = d
                    .get(&p)
                    .cloned()
                    .unwrap_or(Exponent::Expr(s::zero()))
                    .add(&getitem(&d, &f));
                d.insert(p, vp);
                let vq = d
                    .get(&q)
                    .cloned()
                    .unwrap_or(Exponent::Expr(s::zero()))
                    .sub(&getitem(&d, &f));
                d.insert(q, vq);
                d.remove(&f);
            }
        }
        if i > 0 {
            let im = s::imaginary_unit();
            let v = d
                .get(&im)
                .cloned()
                .unwrap_or(Exponent::Expr(s::zero()))
                .add(&Exponent::Int(Int::from(i)));
            d.insert(im, v);
        }
        if !nc.is_empty() {
            d.insert(crate::mul::mul_with(nc, false), one_exp());
        }
        Factors {
            factors: d,
            defaultdict: false,
        }
    }

    /// `Factors(d)` for a dict (`defaultdict` when `d` is a
    /// `defaultdict(int)`): a copy, with numeric powers of -1, 1 and I
    /// made canonical.
    pub fn from_dict(d: &PyDict<Expr, Exponent>, defaultdict: bool) -> Factors {
        Factors::from_dict_with(d, defaultdict, &[])
    }

    /// The same if the keys `units` were Python floats equal to 1 or -1,
    /// which count as those.
    pub fn from_dict_with(
        d: &PyDict<Expr, Exponent>,
        defaultdict: bool,
        units: &[Expr],
    ) -> Factors {
        let mut factors = d.clone();

        // `factors in (None, S.One)` compares the dict with 1, which
        // sympifies it: `Dict(factors)` sorts the items, and that can fail.
        if factors.len() > 1
            && factors
                .iter()
                .any(|(k, v)| sorting_can_fail(k) || sorting_can_fail(&v.to_expr()))
        {
            crate::compare::ordered(
                factors
                    .iter()
                    .map(|(k, v)| crate::construct::raw(C::Tuple, vec![k.clone(), v.to_expr()]))
                    .collect(),
            );
        }

        // tidy up -/+1 and I exponents if Rational

        let handle: Vec<Expr> = factors
            .keys()
            .filter(|k| {
                matches!(k.cls(), C::ImaginaryUnit | C::NegativeOne | C::One) || units.contains(k)
            })
            .cloned()
            .collect();
        if !handle.is_empty() {
            let mut i1 = s::one();
            for k in &handle {
                if !getitem(&factors, k).is_number() {
                    continue;
                }
                let v = factors.remove(k).expect("a handled key");
                i1 = ops::mul(&i1, &ops::pow(k, &v.to_expr()));
            }
            if !i1.is_cls(C::One) {
                // at worst, -1.0*I*(-1)**e
                let parts = if i1.is_Mul() {
                    i1.args().to_vec()
                } else {
                    vec![i1.clone()]
                };
                for a in parts {
                    if a.is_cls(C::NegativeOne) {
                        factors.insert(a, one_exp());
                    } else if a.is_cls(C::ImaginaryUnit) {
                        factors.insert(s::imaginary_unit(), one_exp());
                    } else if a.is_Pow() {
                        let b = a.arg(0).clone();
                        let v = factors
                            .get(&b)
                            .cloned()
                            .unwrap_or(Exponent::Expr(s::zero()))
                            .add(&Exponent::Expr(a.arg(1).clone()));
                        factors.insert(b, v);
                    } else if crate::numbers::equal_valued(&a, &s::one()) {
                        factors.insert(a, one_exp());
                    } else if crate::numbers::equal_valued(&a, &s::negative_one()) {
                        factors.insert(ops::neg(&a), one_exp());
                        factors.insert(s::negative_one(), one_exp());
                    } else {
                        raise(
                            ErrorKind::ValueError,
                            format!("unexpected factor in i1: {a}"),
                        );
                    }
                }
            }
        }
        Factors {
            factors,
            defaultdict,
        }
    }

    /// `self.gens`: the bases (a frozenset in SymPy; here in dict order).
    pub fn gens(&self) -> Vec<Expr> {
        self.factors.keys().cloned().collect()
    }

    /// `self.is_zero`.
    pub fn is_zero(&self) -> bool {
        self.factors.len() == 1 && self.factors.contains_key(&s::zero())
    }

    /// `self.is_one`.
    pub fn is_one(&self) -> bool {
        self.factors.is_empty()
    }

    /// `self.as_expr()`: the underlying expression.
    pub fn as_expr(&self) -> Expr {
        let mut args = Vec::new();
        for (factor, exp) in self.factors.iter() {
            if !exp.py_eq(&Exponent::int(1)) {
                match exp {
                    Exponent::Expr(x) if x.is_Integer() => {
                        let (b, e) = factor.as_base_exp();
                        let e = keep_coeff(x, &e, true, false);
                        args.push(ops::pow(&b, &e));
                    }
                    _ => args.push(ops::pow(factor, &exp.to_expr())),
                }
            } else {
                args.push(factor.clone());
            }
        }
        crate::mul::mul(args)
    }

    /// `self.mul(other)`: Factors of `self*other`.
    pub fn mul(&self, other: &Factors) -> Factors {
        if self.is_zero() || other.is_zero() {
            return Factors::zero();
        }
        let mut factors = self.factors.clone();

        for (factor, exp) in other.factors.iter() {
            let mut exp = exp.clone();
            if let Some(cur) = factors.get(factor) {
                exp = cur.add(&exp);

                if !exp.truthy() {
                    factors.remove(factor);
                    continue;
                }
            }

            factors.insert(factor.clone(), exp);
        }

        Factors::from_dict(&factors, false)
    }

    /// `self.mul(other)` for a SymPy object `other` (`Factors(other)`).
    pub fn mul_expr(&self, other: &Expr) -> Factors {
        self.mul(&Factors::from_expr(other))
    }

    /// `self.normal(other)`: `self` and `other` with their gcd removed.
    /// Looking up a factor missing from a defaultdict `other` inserts 0
    /// into it, as in SymPy.
    pub fn normal(&self, other: &mut Factors) -> (Factors, Factors) {
        let mut self_factors = self.factors.clone();
        let mut other_factors = other.factors.clone();

        for (factor, self_exp) in self.factors.iter() {
            let other_exp = match other.factors.get(factor) {
                Some(v) => v.clone(),
                None if other.defaultdict => {
                    other.factors.insert(factor.clone(), Exponent::int(0));
                    Exponent::int(0)
                }
                None => continue,
            };

            let exp = self_exp.sub(&other_exp);

            if !exp.truthy() {
                del(&mut self_factors, factor);
                del(&mut other_factors, factor);
            } else if exp.is_number() {
                if exp.gt(&Exponent::int(0)) {
                    self_factors.insert(factor.clone(), exp);
                    del(&mut other_factors, factor);
                } else {
                    del(&mut self_factors, factor);
                    other_factors.insert(factor.clone(), exp.neg());
                }
            } else {
                let r = self_exp.extract_additively(&other_exp);
                if let Some(r) = r {
                    if r.truthy() {
                        self_factors.insert(factor.clone(), Exponent::Expr(r));
                        del(&mut other_factors, factor);
                    } else {
                        // should be handled already
                        del(&mut self_factors, factor);
                        del(&mut other_factors, factor);
                    }
                } else {
                    let mut other_exp = other_exp;
                    let (sc, sa) = self_exp.as_coeff_Add();
                    if sc.truthy() {
                        let (oc, oa) = other_exp.as_coeff_Add();
                        let diff = ops::sub(&sc, &oc);
                        if py_gt(&diff, &s::zero()) {
                            let v = getitem(&self_factors, factor).sub(&Exponent::Expr(oc));
                            self_factors.insert(factor.clone(), v);
                            other_exp = Exponent::Expr(oa);
                        } else if py_lt(&diff, &s::zero()) {
                            let sce = Exponent::Expr(sc);
                            let v = getitem(&self_factors, factor).sub(&sce);
                            self_factors.insert(factor.clone(), v);
                            let v = getitem(&other_factors, factor).sub(&sce);
                            other_factors.insert(factor.clone(), v);
                            other_exp = Exponent::Expr(ops::sub(&oa, &diff));
                        } else {
                            self_factors.insert(factor.clone(), Exponent::Expr(sa));
                            other_exp = Exponent::Expr(oa);
                        }
                    }
                    if other_exp.truthy() {
                        other_factors.insert(factor.clone(), other_exp);
                    } else {
                        del(&mut other_factors, factor);
                    }
                }
            }
        }

        (
            Factors::from_dict(&self_factors, false),
            Factors::from_dict(&other_factors, false),
        )
    }

    /// `self.normal(other)` for a SymPy object `other`.
    pub fn normal_expr(&self, other: &Expr) -> (Factors, Factors) {
        let mut other = Factors::from_expr(other);
        if other.is_zero() {
            return (Factors::new(), Factors::zero());
        }
        if self.is_zero() {
            return (Factors::zero(), Factors::new());
        }
        self.normal(&mut other)
    }

    /// `self.div(other)`: `self` and `other` with their gcd removed (`/`
    /// gives the first).
    pub fn div(&self, other: &Factors) -> (Factors, Factors) {
        let mut quo = self.factors.clone();
        let mut rem: PyDict<Expr, Exponent> = PyDict::new();

        for (factor, exp) in other.factors.iter() {
            let mut exp = exp.clone();
            if let Some(q) = quo.get(factor).cloned() {
                let d = q.sub(&exp);
                if d.is_number() {
                    if d.le(&Exponent::int(0)) {
                        del(&mut quo, factor);
                    }

                    if d.ge(&Exponent::int(0)) {
                        if d.truthy() {
                            quo.insert(factor.clone(), d);
                        }

                        continue;
                    }

                    exp = d.neg();
                } else {
                    let r = q.extract_additively(&exp);
                    if let Some(r) = r {
                        if r.truthy() {
                            quo.insert(factor.clone(), Exponent::Expr(r));
                        } else {
                            // should be handled already
                            del(&mut quo, factor);
                        }
                    } else {
                        let mut other_exp = exp;
                        let (sc, sa) = getitem(&quo, factor).as_coeff_Add();
                        if sc.truthy() {
                            let (oc, oa) = other_exp.as_coeff_Add();
                            let diff = ops::sub(&sc, &oc);
                            if py_gt(&diff, &s::zero()) {
                                let v = getitem(&quo, factor).sub(&Exponent::Expr(oc));
                                quo.insert(factor.clone(), v);
                                other_exp = Exponent::Expr(oa);
                            } else if py_lt(&diff, &s::zero()) {
                                let v = getitem(&quo, factor).sub(&Exponent::Expr(sc));
                                quo.insert(factor.clone(), v);
                                other_exp = Exponent::Expr(ops::sub(&oa, &diff));
                            } else {
                                quo.insert(factor.clone(), Exponent::Expr(sa));
                                other_exp = Exponent::Expr(oa);
                            }
                        }
                        if other_exp.truthy() {
                            rem.insert(factor.clone(), other_exp);
                        } else if rem.contains_key(factor) {
                            raise(ErrorKind::AssertionError, "");
                        }
                    }
                    continue;
                }
            }

            rem.insert(factor.clone(), exp);
        }

        (
            Factors::from_dict(&quo, false),
            Factors::from_dict(&rem, false),
        )
    }

    /// `self.div(other)` for a SymPy object `other`.
    pub fn div_expr(&self, other: &Expr) -> (Factors, Factors) {
        let other = Factors::from_expr(other);
        if other.is_zero() {
            raise(ErrorKind::ZeroDivisionError, "");
        }
        if self.is_zero() {
            return (Factors::zero(), Factors::new());
        }
        self.div(&other)
    }

    /// `self.quo(other)`: the numerator Factors of `self/other`.
    pub fn quo(&self, other: &Factors) -> Factors {
        self.div(other).0
    }

    /// `self.quo(other)` for a SymPy object `other`.
    pub fn quo_expr(&self, other: &Expr) -> Factors {
        self.div_expr(other).0
    }

    /// `self.rem(other)`: the denominator Factors of `self/other`.
    pub fn rem(&self, other: &Factors) -> Factors {
        self.div(other).1
    }

    /// `self.rem(other)` for a SymPy object `other`.
    pub fn rem_expr(&self, other: &Expr) -> Factors {
        self.div_expr(other).1
    }

    /// `self.pow(other)` for a Python int `other`.
    pub fn pow(&self, other: &Int) -> Factors {
        if other.is_negative() {
            raise(
                ErrorKind::ValueError,
                format!("expected non-negative integer, got {other}"),
            );
        }
        let mut factors = PyDict::new();

        if !other.is_zero() {
            for (factor, exp) in self.factors.iter() {
                factors.insert(factor.clone(), exp.mul_int(other));
            }
        }

        Factors::from_dict(&factors, false)
    }

    /// `self.pow(other)` for a Factors `other`: its expression, which must
    /// be a non-negative Integer.
    pub fn pow_factors(&self, other: &Factors) -> Factors {
        let other = other.as_expr();
        if other.is_Integer() {
            return self.pow(&other.p());
        }
        raise(
            ErrorKind::ValueError,
            format!("expected non-negative integer, got {other}"),
        )
    }

    /// `self.pow(other)` for a SymPy object: only Python ints are accepted.
    pub fn pow_expr(&self, other: &Expr) -> Factors {
        raise(
            ErrorKind::ValueError,
            format!("expected non-negative integer, got {other}"),
        )
    }

    /// `self.gcd(other)`: the common factors with the smaller exponent.
    pub fn gcd(&self, other: &Factors) -> Factors {
        let mut factors = PyDict::new();

        for (factor, exp) in self.factors.iter() {
            let exp = exp.to_expr();
            if let Some(oexp) = other.factors.get(factor) {
                let lt = ops::sub(&exp, &oexp.to_expr()).is_negative();
                if lt == Some(true) {
                    factors.insert(factor.clone(), Exponent::Expr(exp));
                } else if lt == Some(false) {
                    factors.insert(factor.clone(), oexp.clone());
                }
            }
        }

        Factors::from_dict(&factors, false)
    }

    /// `self.gcd(other)` for a SymPy object `other`.
    pub fn gcd_expr(&self, other: &Expr) -> Factors {
        let other = Factors::from_expr(other);
        if other.is_zero() {
            return Factors::from_dict(&self.factors, self.defaultdict);
        }
        self.gcd(&other)
    }

    /// `self.lcm(other)`: the union of the factors with the larger
    /// exponent.
    pub fn lcm(&self, other: &Factors) -> Factors {
        let mut factors = self.factors.clone();

        for (factor, exp) in other.factors.iter() {
            let mut exp = exp.clone();
            if let Some(cur) = factors.get(factor) {
                // max(exp, factors[factor])
                if cur.gt(&exp) {
                    exp = cur.clone();
                }
            }

            factors.insert(factor.clone(), exp);
        }

        Factors::from_dict(&factors, false)
    }

    /// `self.lcm(other)` for a SymPy object `other`.
    pub fn lcm_expr(&self, other: &Expr) -> Factors {
        let other = Factors::from_expr(other);
        if self.is_zero() || other.is_zero() {
            return Factors::zero();
        }
        self.lcm(&other)
    }

    /// `self == other`: dict equality of the factors.
    pub fn py_eq(&self, other: &Factors) -> bool {
        self.factors.len() == other.factors.len()
            && self
                .factors
                .iter()
                .all(|(k, v)| other.factors.get(k).is_some_and(|w| v.py_eq(w)))
    }

    /// `self == other` for a SymPy object `other`.
    pub fn py_eq_expr(&self, other: &Expr) -> bool {
        self.py_eq(&Factors::from_expr(other))
    }
}

// ---------------------------------------------------------------------------
// Term

/// `Term`: an efficient representation of `coeff*(numer/denom)`.
#[derive(Clone, Debug)]
pub struct Term {
    pub coeff: Expr,
    pub numer: Factors,
    pub denom: Factors,
}

/// `a.gcd(b)` for a Term's coefficient.
fn coeff_gcd(a: &Expr, b: &Expr) -> Expr {
    if !a.is_Number() {
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'gcd'", a.class_name()),
        );
    }
    crate::numbers::number_gcd(a, b)
}

/// `a.lcm(b)` for a Term's coefficient.
fn coeff_lcm(a: &Expr, b: &Expr) -> Expr {
    if !a.is_Number() {
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'lcm'", a.class_name()),
        );
    }
    crate::numbers::number_lcm(a, b)
}

impl Term {
    /// `Term(term)`: splits a commutative expression into its coefficient
    /// and the factors of its numerator and denominator.
    pub fn new(term: &Expr) -> Term {
        if term.is_commutative() != Some(true) {
            raise(
                ErrorKind::NonCommutativeExpression,
                "commutative expression expected",
            );
        }

        let (mut coeff, factors) = term.as_coeff_mul();
        let mut numer: PyDict<Expr, Exponent> = PyDict::new();
        let mut denom: PyDict<Expr, Exponent> = PyDict::new();

        for factor in factors {
            let (mut base, exp) = decompose_power_int(&factor);

            if base.is_Add() {
                let (cont, b) = base.primitive();
                base = b;
                coeff = ops::mul(&coeff, &ops::pow(&cont, &Expr::integer(exp.clone())));
            }

            if exp > 0 {
                let v = numer.setdefault_with(base, || Exponent::int(0));
                *v = v.add(&Exponent::Int(exp));
            } else {
                let v = denom.setdefault_with(base, || Exponent::int(0));
                *v = v.add(&Exponent::Int(-exp));
            }
        }

        Term {
            coeff,
            numer: Factors::from_dict(&numer, true),
            denom: Factors::from_dict(&denom, true),
        }
    }

    /// `Term(coeff, numer, denom)` with either Factors given (an empty
    /// `Factors()` for one left out).
    pub fn from_parts(coeff: &Expr, numer: Option<Factors>, denom: Option<Factors>) -> Term {
        Term {
            coeff: coeff.clone(),
            numer: numer.unwrap_or_default(),
            denom: denom.unwrap_or_default(),
        }
    }

    /// `self.as_expr()`.
    pub fn as_expr(&self) -> Expr {
        ops::mul(
            &self.coeff,
            &ops::div(&self.numer.as_expr(), &self.denom.as_expr()),
        )
    }

    /// `self.mul(other)`.
    pub fn mul(&self, other: &Term) -> Term {
        let coeff = ops::mul(&self.coeff, &other.coeff);
        let numer = self.numer.mul(&other.numer);
        let mut denom = self.denom.mul(&other.denom);

        let (numer, denom) = numer.normal(&mut denom);

        Term {
            coeff,
            numer,
            denom,
        }
    }

    /// `self.inv()`.
    pub fn inv(&self) -> Term {
        Term {
            coeff: ops::div(&s::one(), &self.coeff),
            numer: self.denom.clone(),
            denom: self.numer.clone(),
        }
    }

    /// `self.quo(other)`.
    pub fn quo(&self, other: &Term) -> Term {
        self.mul(&other.inv())
    }

    /// `self.pow(other)` for a Python int `other`.
    pub fn pow(&self, other: &Int) -> Term {
        if other.is_negative() {
            self.inv().pow(&-other)
        } else {
            Term {
                coeff: ops::pow(&self.coeff, &Expr::integer(other.clone())),
                numer: self.numer.pow(other),
                denom: self.denom.pow(other),
            }
        }
    }

    /// `self.gcd(other)`.
    pub fn gcd(&self, other: &Term) -> Term {
        Term {
            coeff: coeff_gcd(&self.coeff, &other.coeff),
            numer: self.numer.gcd(&other.numer),
            denom: self.denom.gcd(&other.denom),
        }
    }

    /// `self.lcm(other)`.
    pub fn lcm(&self, other: &Term) -> Term {
        Term {
            coeff: coeff_lcm(&self.coeff, &other.coeff),
            numer: self.numer.lcm(&other.numer),
            denom: self.denom.lcm(&other.denom),
        }
    }

    /// `self == other`.
    pub fn py_eq(&self, other: &Term) -> bool {
        self.coeff == other.coeff
            && self.numer.py_eq(&other.numer)
            && self.denom.py_eq(&other.denom)
    }
}

// ---------------------------------------------------------------------------
// _gcd_terms, gcd_terms

/// An item of the `terms` list `gcd_terms` hands to `_gcd_terms`: its
/// `mask` leaves a list (the commutative part) for a non-commutative term
/// with no non-commutative factors.
enum TermItem {
    E(Expr),
    List(Vec<Expr>),
}

/// `_gcd_terms(terms, isprimitive, fraction)` for an expression: the terms
/// of an Add (a Tuple's elements): `(cont, numer, denom)`.
pub fn _gcd_terms(terms: &Expr, isprimitive: bool, fraction: bool) -> (Expr, Expr, Expr) {
    let terms = if terms.is_cls(C::Tuple) {
        terms.args().to_vec()
    } else {
        terms.add_args()
    };
    gcd_terms_items(
        terms.into_iter().map(TermItem::E).collect(),
        isprimitive,
        fraction,
    )
}

/// `_gcd_terms(terms, isprimitive, fraction)` for a list of terms.
pub fn _gcd_terms_seq(terms: &[Expr], isprimitive: bool, fraction: bool) -> (Expr, Expr, Expr) {
    gcd_terms_items(
        terms.iter().cloned().map(TermItem::E).collect(),
        isprimitive,
        fraction,
    )
}

fn gcd_terms_items(items: Vec<TermItem>, isprimitive: bool, fraction: bool) -> (Expr, Expr, Expr) {
    // terms = list(map(Term, [t for t in terms if t]))
    let kept: Vec<TermItem> = items
        .into_iter()
        .filter(|t| match t {
            TermItem::E(e) => e.truthy(),
            TermItem::List(v) => !v.is_empty(),
        })
        .collect();
    let mut terms: Vec<Term> = kept
        .into_iter()
        .map(|t| match t {
            TermItem::E(e) => Term::new(&e),
            TermItem::List(_) => raise(
                ErrorKind::AttributeError,
                "'list' object has no attribute 'is_commutative'",
            ),
        })
        .collect();

    // there is some simplification that may happen if we leave this
    // here rather than duplicate it before the mapping of Term onto
    // the terms
    if terms.is_empty() {
        return (s::zero(), s::zero(), s::one());
    }

    let mut cont;
    let mut numer;
    let denom;
    if terms.len() == 1 {
        cont = terms[0].coeff.clone();
        numer = terms[0].numer.as_expr();
        denom = terms[0].denom.as_expr();
    } else {
        let mut c = terms[0].clone();
        for term in &terms[1..] {
            c = c.gcd(term);
        }

        for term in terms.iter_mut() {
            *term = term.quo(&c);
        }

        let d;
        let numers: Vec<Expr>;
        if fraction {
            let mut dd = terms[0].denom.clone();

            for term in &terms[1..] {
                dd = dd.lcm(&term.denom);
            }

            numers = terms
                .iter()
                .map(|term| {
                    let numer = term.numer.mul(&dd.quo(&term.denom));
                    ops::mul(&term.coeff, &numer.as_expr())
                })
                .collect();
            d = dd;
        } else {
            numers = terms.iter().map(Term::as_expr).collect();
            d = Term::new(&s::one()).numer;
        }

        cont = c.as_expr();
        numer = crate::add::add(numers);
        denom = d.as_expr();
    }

    if !isprimitive && numer.is_Add() {
        let (_cont, n) = numer.primitive();
        numer = n;
        cont = ops::mul(&cont, &_cont);
    }

    (cont, numer, denom)
}

/// `gcd_terms`'s `mask(terms)`: replaces the non-commutative part of each
/// term with a new Dummy, returning the terms and the replacements that
/// restore them.
fn mask(terms: Vec<Expr>) -> (Vec<TermItem>, Vec<(Expr, Expr)>) {
    enum Cnc {
        Commutative(Expr),
        Split(Vec<Expr>, Vec<Expr>),
    }
    let args: Vec<Cnc> = terms
        .into_iter()
        .map(|a| {
            if a.is_commutative() == Some(true) {
                Cnc::Commutative(a)
            } else {
                if !a.is_a(Tag::Expr) {
                    raise(
                        ErrorKind::AttributeError,
                        format!("'{}' object has no attribute 'args_cnc'", a.class_name()),
                    );
                }
                let (c, nc) = a.args_cnc(true);
                Cnc::Split(c, nc)
            }
        })
        .collect();
    let mut reps = Vec::new();
    let items = args
        .into_iter()
        .map(|x| match x {
            Cnc::Commutative(a) => TermItem::E(a),
            Cnc::Split(mut c, nc) => {
                if nc.is_empty() {
                    TermItem::List(c)
                } else {
                    let nc = crate::mul::mul(nc);
                    let d = crate::symbol::dummy(None, &[]);
                    reps.push((d.clone(), nc));
                    c.push(d);
                    TermItem::E(crate::mul::mul(c))
                }
            }
        })
        .collect();
    (items, reps)
}

/// `gcd_terms(terms, isprimitive, clear, fraction)` for an expression:
/// the gcd of the terms of every Add in it, put together.
pub fn gcd_terms(e: &Expr, isprimitive: bool, clear: bool, fraction: bool) -> Expr {
    if e.is_Add() {
        return gcd_terms_addlike(e.args().to_vec(), isprimitive, clear, fraction);
    }

    if e.is_Atom() {
        return e.clone();
    }

    if e.is_Mul() {
        let (c, args) = e.as_coeff_mul();
        let m = crate::mul::mul(
            args.iter()
                .map(|i| gcd_terms(i, isprimitive, clear, fraction))
                .collect(),
        );
        return keep_coeff(&c, &m, clear, false);
    }

    // don't treat internal args like terms of an Add
    fn handle(a: &Expr, isprimitive: bool, clear: bool, fraction: bool) -> Expr {
        if !a.is_a(Tag::Expr) {
            if a.args().is_empty() {
                return a.clone();
            }
            return a.func(
                a.args()
                    .iter()
                    .map(|i| handle(i, isprimitive, clear, fraction))
                    .collect(),
            );
        }
        gcd_terms(a, isprimitive, clear, fraction)
    }

    if e.is_cls(C::Dict) {
        // Dict(*[(k, handle(v)) for k, v in terms.args])
        let item = |i: &Expr| {
            let v = handle(i.arg(1), isprimitive, clear, fraction);
            i.func(vec![i.arg(0).clone(), v])
        };
        return e.func(e.args().iter().map(item).collect());
    }
    e.func(
        e.args()
            .iter()
            .map(|i| handle(i, isprimitive, clear, fraction))
            .collect(),
    )
}

/// `gcd_terms(terms, ...)` for a list (or tuple or set) of terms, treated
/// as the terms of a sum.
pub fn gcd_terms_seq(terms: &[Expr], isprimitive: bool, clear: bool, fraction: bool) -> Expr {
    gcd_terms_addlike(terms.to_vec(), isprimitive, clear, fraction)
}

fn gcd_terms_addlike(terms: Vec<Expr>, isprimitive: bool, clear: bool, fraction: bool) -> Expr {
    let (terms, reps) = mask(terms);
    let (cont, numer, denom) = gcd_terms_items(terms, isprimitive, fraction);
    let mut numer = via::xreplace(&numer, &reps);
    let (mut coeff, factors) = cont.as_coeff_Mul(false);
    if !clear {
        let (c, _coeff) = coeff.as_coeff_Mul(false);
        if !c.is_Integer() && !clear && numer.is_Add() {
            let (n, d) = c.as_numer_denom();
            let _numer = ops::div(&numer, &d);
            if _numer
                .args()
                .iter()
                .any(|a| a.as_coeff_Mul(false).0.is_Integer())
            {
                numer = _numer;
                coeff = ops::mul(&n, &_coeff);
            }
        }
    }
    keep_coeff(
        &coeff,
        &ops::div(&ops::mul(&factors, &numer), &denom),
        clear,
        false,
    )
}

// ---------------------------------------------------------------------------
// factor_terms

/// `factor_terms(expr, radical, clear, fraction, sign)`: removes common
/// factors from the terms of every Add in `expr` without changing its
/// structure otherwise.
pub fn factor_terms(e: &Expr, radical: bool, clear: bool, fraction: bool, sign: bool) -> Expr {
    let flags = FactorTerms {
        radical,
        clear,
        fraction,
        sign,
    };
    flags.run(e)
}

struct FactorTerms {
    radical: bool,
    clear: bool,
    fraction: bool,
    sign: bool,
}

impl FactorTerms {
    /// `do(expr)`.
    fn run(&self, expr: &Expr) -> Expr {
        use crate::memo::{self, Call};
        if !memo::is_deep(expr) {
            return self.make(expr);
        }
        let flags = [self.radical, self.clear, self.fraction, self.sign];
        let bits = flags.iter().fold(0, |n, f| n << 1 | u8::from(*f));
        memo::of_one(Call::FactorTerms(bits), expr, |e| self.make(e))
    }

    fn make(&self, expr: &Expr) -> Expr {
        // (no ported atom or Expr is `iterable`, and a non-Expr Basic takes
        // the args branch below either way)
        if expr.is_Atom() {
            return expr.clone();
        }

        if expr.is_Pow() || expr.is_Function() || !expr.is_a(Tag::Expr) {
            let args = expr.args();
            let newargs: Vec<Expr> = args.iter().map(|i| self.run(i)).collect();
            if newargs.as_slice() == args {
                return expr.clone();
            }
            return expr.func(newargs);
        }

        if expr.is_cls(C::Sum) || expr.is_integral() {
            return self.factor_sum_int(expr);
        }

        let (mut cont, mut p) = expr.as_content_primitive(self.radical, self.clear);
        if p.is_Add() {
            let mut list_args: Vec<Expr> = p.add_args().iter().map(|a| self.run(a)).collect();
            // get a common negative (if there) which gcd_terms does not remove
            if !list_args.iter().any(|a| {
                a.as_coeff_Mul(false)
                    .0
                    .extract_multiplicatively(&s::negative_one())
                    .is_none()
            }) {
                cont = ops::neg(&cont);
                list_args = list_args.iter().map(ops::neg).collect();
            }
            // watch out for exp(-(x+2)) which gcd_terms will change to exp(-x-2)
            let mut special = Vec::new();
            for a in list_args.iter_mut() {
                let (_b, e) = a.as_base_exp();
                if e.is_Mul() && e != crate::mul::mul(e.args().to_vec()) {
                    let d = crate::symbol::dummy(None, &[]);
                    special.push((d.clone(), a.clone()));
                    *a = d;
                }
            }
            // rebuild p not worrying about the order which gcd_terms will fix
            p = crate::add::from_args(list_args, None);
            p = via::xreplace(&gcd_terms(&p, true, self.clear, self.fraction), &special);
        } else if !p.args().is_empty() {
            let args: Vec<Expr> = p.args().iter().map(|a| self.run(a)).collect();
            // (SymPy's cache of Mul finds the old `p` again, with all that it
            // has besides its args: a Quantity made with is_prefixed=True)
            let new = p.func(args);
            if new != p {
                p = new;
            }
        }
        keep_coeff(&cont, &p, self.clear, self.sign)
    }

    /// `_factor_sum_int(expr, **kwargs)`: a Sum or Integral with the
    /// factors that do not depend on its variables taken out.
    fn factor_sum_int(&self, expr: &Expr) -> Expr {
        let result = expr.arg(0); // expr.function
        if result.is_cls(C::Zero) {
            return s::zero();
        }
        let limits = &expr.args()[1..];

        // get the wrt variables
        let mut vars: Vec<Expr> = Vec::new();
        for l in limits {
            if !vars.contains(l.arg(0)) {
                vars.push(l.arg(0).clone());
            }
        }
        let wrt: Vec<crate::basic::Pattern> =
            vars.into_iter().map(crate::basic::Pattern::Expr).collect();

        // factor out any common terms that are independent of wrt
        let f = self.run(result);
        let (i, d) = f.as_independent(&wrt, None);
        let with = |first: Expr| {
            let mut args = vec![first];
            args.extend(limits.iter().cloned());
            expr.func(args)
        };
        if f.is_Add() {
            ops::add(&ops::mul(&i, &with(s::one())), &with(d))
        } else {
            ops::mul(&i, &with(d))
        }
    }
}

/// `factor_terms(seq, ...)` for a list or tuple: each element's
/// `factor_terms`, in a sequence of the same type.
pub fn factor_terms_seq(
    seq: &[Expr],
    radical: bool,
    clear: bool,
    fraction: bool,
    sign: bool,
) -> Vec<Expr> {
    let flags = FactorTerms {
        radical,
        clear,
        fraction,
        sign,
    };
    seq.iter().map(|e| flags.run(e)).collect()
}

// ---------------------------------------------------------------------------
// _mask_nc, factor_nc

/// `_mask_nc(eq, name)`: `eq` with its non-commutative objects replaced by
/// Dummies, the replacements that restore them, and the non-commutative
/// symbols left in the result.
pub fn mask_nc(eq: &Expr, name: Option<&str>) -> (Expr, Vec<(Expr, Expr)>, Vec<Expr>) {
    let name = match name {
        Some(n) if !n.is_empty() => n,
        _ => "mask",
    };
    // Make Dummy() append sequential numbers to the name
    let mut names = 0usize;
    let mut dummy = |assumptions: &[(Fact, bool)]| {
        let d = crate::symbol::dummy(Some(&format!("{name}{names}")), assumptions);
        names += 1;
        d
    };

    let expr = eq;
    if expr.is_commutative() == Some(true) {
        return (eq.clone(), vec![], vec![]);
    }

    // identify nc-objects; symbols and other
    let mut rep: Vec<(Expr, Expr)> = Vec::new();
    let mut nc_obj: Vec<Expr> = Vec::new();
    let mut nc_syms: Vec<Expr> = Vec::new();
    // (`rep` is still empty during the traversal, so no subtree is skipped
    // for matching one of its keys, and the order of the traversal does not
    // matter for the sets it fills; but sorting the args can raise)
    fn visit(a: &Expr, nc_obj: &mut Vec<Expr>, nc_syms: &mut Vec<Expr>) {
        if a.is_commutative() != Some(true) {
            if a.is_symbol() {
                if !nc_syms.contains(a) {
                    nc_syms.push(a.clone());
                }
                return;
            } else if !(a.is_Add() || a.is_Mul() || a.is_Pow()) {
                if !nc_obj.contains(a) {
                    nc_obj.push(a.clone());
                }
                return;
            }
        }
        if a.args().iter().any(sorting_can_fail) {
            let key = |e: &Expr| crate::compare::default_sort_key(e, None);
            crate::compare::ordered_with(a.args().to_vec(), &[&key], false);
        }
        for b in a.args() {
            visit(b, nc_obj, nc_syms);
        }
    }
    visit(expr, &mut nc_obj, &mut nc_syms);

    // If there is only one nc symbol or object, it can be factored regularly
    // but polys is going to complain, so replace it with a Dummy.
    if nc_obj.len() == 1 && nc_syms.is_empty() {
        let o = nc_obj.pop().expect("one nc object");
        rep.push((o, dummy(&[])));
    } else if nc_syms.len() == 1 && nc_obj.is_empty() {
        let o = nc_syms.pop().expect("one nc symbol");
        rep.push((o, dummy(&[])));
    }

    // Any remaining nc-objects will be replaced with an nc-Dummy and
    // identified as an nc-Symbol to watch out for
    crate::compare::sorted_default(&mut nc_obj);
    for n in nc_obj {
        let nc = dummy(&[(Fact::Commutative, false)]);
        rep.push((n, nc.clone()));
        if !nc_syms.contains(&nc) {
            nc_syms.push(nc);
        }
    }
    let expr = via::subs_list(expr, &rep);

    crate::compare::sorted_default(&mut nc_syms);
    (
        expr,
        rep.into_iter().map(|(k, v)| (v, k)).collect(),
        nc_syms,
    )
}

/// `factor_nc(expr)`: the factored form of `expr`, handling
/// non-commutative factors.
pub fn factor_nc(e: &Expr) -> Expr {
    if !e.is_a(Tag::Expr) || e.args().is_empty() {
        return e.clone();
    }
    if !e.is_Add() {
        return e.func(e.args().iter().map(factor_nc).collect());
    }
    let expr = e.func(
        e.args()
            .iter()
            .map(|i| crate::expand::expand_power_exp(i, true))
            .collect(),
    );
    let (expr, rep, nc_symbols) = mask_nc(&expr, None);
    if !rep.is_empty() {
        return via::subs_dict(&crate::polys::polytools::factor(&expr), &rep);
    }
    let make_args = |x: &Expr, is: bool| {
        if is {
            x.args().to_vec()
        } else {
            vec![x.clone()]
        }
    };
    let mut args: Vec<(Vec<Expr>, Vec<Expr>)> = make_args(&expr, expr.is_Add())
        .iter()
        .map(|a| a.args_cnc(true))
        .collect();
    let one = s::one();
    let product = |v: &[Expr]| crate::mul::mul(v.to_vec());
    let raw = |v: &[Expr]| crate::mul::from_args(v.to_vec(), None);
    let (mut c, mut g, mut l, mut r) = (one.clone(), one.clone(), one.clone(), one.clone());
    let mut hit = false;
    // find any commutative gcd term
    for (i, a) in args.iter().enumerate() {
        c = if i == 0 {
            raw(&a.0)
        } else if a.0.is_empty() {
            one.clone()
        } else {
            polys_gcd(&c, &raw(&a.0))
        };
    }
    if c != one {
        hit = true;
        (c, g) = c.as_coeff_Mul(false);
        if g != one {
            for (cc, _) in &mut args {
                let q = ops::div(&raw(cc), &g);
                *cc = make_args(&q, q.is_Mul());
            }
        }
        for (cc, _) in &mut args {
            match cc.first_mut() {
                Some(first) => *first = ops::div(first, &c),
                None => *cc = vec![ops::div(&one, &c)],
            }
        }
    }
    // the power of one base that every term has at its start (end)
    let common_power = |args: &[(Vec<Expr>, Vec<Expr>)], at: End| -> Option<(Expr, Expr)> {
        let (b, mut e) = at.of(&args[0].1)?.as_base_exp();
        if !e.is_Integer() {
            return None;
        }
        for t in args {
            let (bt, et) = at.of(&t.1)?.as_base_exp();
            if !(et.is_Integer() && bt == b) {
                return None;
            }
            if et.p() < e.p() {
                e = et;
            }
        }
        Some((ops::pow(&b, &e), ops::pow(&b, &ops::neg(&e))))
    };
    // find any noncommutative common prefix
    let shared = |args: &[(Vec<Expr>, Vec<Expr>)], at: End| {
        let mut n = args[0].1.clone();
        for (_, a) in &args[1..] {
            let len = match at {
                End::First => n.iter().zip(a).take_while(|(x, y)| x == y).count(),
                End::Last => (n.iter().rev().zip(a.iter().rev()))
                    .take_while(|(x, y)| x == y)
                    .count(),
            };
            match at {
                End::First => n.truncate(len),
                End::Last => drop(n.drain(..n.len() - len)),
            }
        }
        n
    };
    let n = shared(&args, End::First);
    if !n.is_empty() {
        hit = true;
        l = product(&n);
        for (_, nc) in &mut args {
            nc.drain(..n.len());
        }
    } else if let Some((power, inverse)) = common_power(&args, End::First) {
        hit = true;
        l = power;
        for (_, nc) in &mut args {
            nc[0] = ops::mul(&inverse, &nc[0]);
        }
    }
    // find any noncommutative common suffix
    let n = shared(&args, End::Last);
    if !n.is_empty() {
        hit = true;
        r = product(&n);
        for (_, nc) in &mut args {
            nc.truncate(nc.len() - n.len());
        }
    } else if let Some((power, inverse)) = common_power(&args, End::Last) {
        hit = true;
        r = power;
        for (_, nc) in &mut args {
            let last = nc.last_mut().expect("a factor");
            *last = ops::mul(last, &inverse);
        }
    }
    let mid = if hit {
        crate::add::add(
            args.iter()
                .map(|(cc, nc)| ops::mul(&product(cc), &product(nc)))
                .collect(),
        )
    } else {
        expr.clone()
    };

    // sort the symbols so the Dummys would appear in the same
    // order as the original symbols
    let mut sorted = nc_symbols;
    crate::compare::sorted_default(&mut sorted);
    let rep1: Vec<(Expr, Expr)> = sorted
        .into_iter()
        .map(|n| (n, crate::symbol::dummy(None, &[])))
        .collect();
    let unrep1: Vec<(Expr, Expr)> = rep1.iter().rev().cloned().map(|(k, v)| (v, k)).collect();
    let (new_mid, r2, _) = mask_nc(&via::subs_list(&mid, &rep1), None);
    let new_mid = crate::powsimp::powsimp(
        &crate::polys::polytools::factor(&new_mid),
        crate::powsimp::Combine::All,
    );
    let new_mid = via::subs_list(&via::subs_dict(&new_mid, &r2), &unrep1);
    let keep = |x: Expr| keep_coeff(&c, &x, true, false);
    let around = |x: &Expr| ops::mul(&ops::mul(&ops::mul(&g, &l), x), &r);
    if new_mid.is_Pow() {
        return keep(around(&new_mid));
    }
    if new_mid.is_Mul() {
        let (mut cfac, mut ncfac) = (Vec::new(), Vec::new());
        for f in new_mid.args() {
            if f.is_commutative() == Some(true) {
                cfac.push(f.clone());
                continue;
            }
            let (b, e) = f.as_base_exp();
            match e.is_Integer() {
                true => {
                    let n = e.p().as_i64().unwrap_or_else(|| not_ported("such a power"));
                    ncfac.extend((0..n).map(|_| b.clone()));
                }
                false => ncfac.push(f.clone()),
            }
        }
        let pre_mid = ops::mul(&ops::mul(&g, &product(&cfac)), &l);
        let target = crate::expand::pemexpand(&ops::div(&expr, &c));
        // variations(ncfac, len(ncfac))
        let mut order: Vec<usize> = (0..ncfac.len()).collect();
        loop {
            let s = order.iter().map(|i| ncfac[*i].clone()).collect();
            let ok = ops::mul(&ops::mul(&pre_mid, &crate::mul::mul(s)), &r);
            if crate::expand::pemexpand(&ok) == target {
                return keep(ok);
            }
            // the next permutation
            let Some(i) = (1..order.len()).rev().find(|i| order[i - 1] < order[*i]) else {
                break;
            };
            let j = (i..order.len())
                .rev()
                .find(|j| order[*j] > order[i - 1])
                .expect("a larger one");
            order.swap(i - 1, j);
            order[i..].reverse();
        }
    }
    // mid was an Add that didn't factor successfully
    keep(around(&mid))
}

/// The first or the last factor of a term.
#[derive(Clone, Copy)]
enum End {
    First,
    Last,
}

impl End {
    fn of(self, v: &[Expr]) -> Option<&Expr> {
        match self {
            End::First => v.first(),
            End::Last => v.last(),
        }
    }
}

/// `gcd(a, b)` of sympy.polys, as an expression.
pub(crate) fn polys_gcd(a: &Expr, b: &Expr) -> Expr {
    crate::polys::polytools::gcd(a, b, &Default::default())
        .0
        .as_expr()
}

// ---------------------------------------------------------------------------
// fraction, numer, denom (sympy.simplify.radsimp)

/// `fraction(expr, exact)`: `(numerator, denominator)`.
pub fn fraction(e: &Expr, exact: bool) -> (Expr, Expr) {
    let terms = if e.is_Mul() {
        e.args()
    } else {
        std::slice::from_ref(e)
    };
    let mut numer = Vec::with_capacity(terms.len());
    let mut denom = Vec::new();
    for term in terms.iter().cloned() {
        if term.is_commutative() == Some(true) && (term.is_Pow() || term.is_cls(C::Exp)) {
            let (b, ex) = term.as_base_exp();
            if ex.is_negative() == Some(true) {
                if ex.is_cls(C::NegativeOne) {
                    denom.push(b);
                } else if exact && !negative_exponent_is_constant(&ex) {
                    numer.push(term);
                } else {
                    denom.push(crate::power::pow(&b, &ops::neg(&ex)));
                }
            } else if ex.is_positive() == Some(true) {
                numer.push(term);
            } else if !exact && ex.is_Mul() {
                let (n, d) = term.as_numer_denom(); // this will cause evaluation
                if n != s::one() {
                    numer.push(n);
                }
                denom.push(d);
            } else {
                numer.push(term);
            }
        } else if term.is_Rational() && !term.is_Integer() {
            if !term.p().is_one() {
                numer.push(Expr::integer(term.p()));
            }
            denom.push(Expr::integer(term.q()));
        } else {
            numer.push(term);
        }
    }
    (
        crate::mul::mul_with(numer, !exact),
        crate::mul::mul_with(denom, !exact),
    )
}

/// Whether `fraction(e)` of a Mul has the denominator 1, if it is easy to see
/// that its numerator is not an Integer: there is a symbol in it, and
/// otherwise only numbers, symbols, sums and whole powers of these.
pub(crate) fn letters_on_top(e: &Expr) -> Option<bool> {
    let is_symbol = |x: &Expr| x.is_cls(C::Symbol) || x.is_cls(C::Dummy);
    let (mut letters, mut whole) = (false, true);
    for (i, x) in e.args().iter().enumerate() {
        if x.has_hooks() || x.is_commutative() != Some(true) {
            return None;
        }
        if x.is_Rational() {
            if i > 0 || x.p().is_zero() {
                return None;
            }
            whole &= x.is_Integer();
        } else if x.is_Pow() {
            let (b, n) = (x.arg(0), x.arg(1));
            if b.has_hooks() || !n.is_Integer() || !(is_symbol(b) || b.is_Add()) {
                return None;
            }
            match n.p().is_negative() {
                true => whole = false,
                false => letters |= is_symbol(b) && !n.p().is_zero(),
            }
        } else if is_symbol(x) {
            letters = true;
        } else if !x.is_Add() {
            return None;
        }
    }
    letters.then_some(whole)
}

/// Whether `e` is made of nonzero Rationals and symbols without assumptions
/// by Add, Mul and whole powers, with a symbol in every sum. Of such a thing
/// `is_finite` is never False.
pub(crate) fn is_plain_rational_function(e: &Expr) -> bool {
    /// Whether there is a symbol in `e`; `None` if it is something else.
    fn letters(e: &Expr) -> Option<bool> {
        if e.has_hooks() {
            return None;
        }
        match e.cls() {
            C::Symbol | C::Dummy => {
                let d = e.symbol_data()?;
                let plain = d.assumptions_orig.is_empty()
                    && d.other_assumptions.is_empty()
                    && d.extra.is_none()
                    && e.is_commutative() == Some(true);
                plain.then_some(true)
            }
            C::Add | C::Mul => {
                let mut any = false;
                for x in e.args() {
                    any |= letters(x)?;
                }
                any.then_some(true)
            }
            C::Pow if e.arg(1).is_Integer() => letters(e.arg(0)).filter(|x| *x),
            _ => (e.is_Rational() && !e.p().is_zero()).then_some(false),
        }
    }
    letters(e) == Some(true)
}

/// `ex.is_constant()` for the negative exponents [`fraction`] meets.
///
/// `Expr.is_constant` simplifies, then evaluates at 0, at 1 and at random
/// points until two values differ. A polynomial in the free symbols that has
/// a nonconstant term cannot pass that as a constant, so for those the
/// answer is `False` without the search.
fn negative_exponent_is_constant(ex: &Expr) -> bool {
    let is_constant = || crate::simplify::constant::is_constant(ex, &[]) == Some(true);
    if ex.is_number() {
        return true;
    }
    // Symbol.is_constant() with no `wrt`: False
    if ex.is_symbol() && ex.is_Symbol() {
        return false;
    }
    if ex.free_symbols().is_empty() {
        return true;
    }
    // The monomials' powers of symbols, each with a nonzero coefficient.
    let mut monomials: Vec<Vec<(Expr, Int)>> = Vec::new();
    for term in ex.add_args() {
        let mut powers: Vec<(Expr, Int)> = Vec::new();
        for f in term.mul_args() {
            let (b, n) = match f.args() {
                [b, n] if f.is_Pow() && n.is_Integer() && n.p() > Int::ZERO => (b.clone(), n.p()),
                _ => (f.clone(), Int::ONE),
            };
            if b.is_Symbol() && b.is_commutative() == Some(true) {
                match powers.iter_mut().find(|(s, _)| *s == b) {
                    Some((_, m)) => *m = &*m + &n,
                    None => powers.push((b, n)),
                }
            } else if !((f.is_Rational() || f.is_NumberSymbol()) && f.is_zero() == Some(false)) {
                return is_constant();
            }
        }
        powers.in_order_by(|a, b| crate::compare::compare(&a.0, &b.0));
        if !powers.is_empty() && monomials.contains(&powers) {
            return is_constant();
        }
        monomials.push(powers);
    }
    // (some monomial has a symbol: the free symbols are not empty)
    false
}

/// `numer(expr)`.
pub fn numer(e: &Expr) -> Expr {
    fraction(e, false).0
}

/// `denom(expr)`.
pub fn denom(e: &Expr) -> Expr {
    fraction(e, false).1
}
