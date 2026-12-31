//! `Expr.equals`, `Expr.is_constant` and `Expr._random` of
//! `sympy/core/expr.py`: deciding whether an expression is zero or constant
//! by simplifying it, and by evaluating it at random points.

use crate::assume::{fuzzy_not, fuzzy_or};
use crate::basic::{Pattern, SubsArgs, atoms, subs};
use crate::ctx;
use crate::error::{ErrorKind, catch, reraise};
use crate::evalf::{EvalfOptions, evalf_with, pure_complex};
use crate::expr::Expr;
use crate::exprtools::{denom, factor_terms};
use crate::generated::{ClassId as C, Tag};
use crate::numbers::{num_prec, s};
use crate::ops;
use crate::polyhooks;
use crate::traversal::{Keys, preorder_traversal};
use rsympy_num::InOrder;

use super::pipeline::simplify;
use super::stages;

/// `f()`, or `None` where it raises one of `kinds`.
fn unless<T>(kinds: &[ErrorKind], f: impl FnOnce() -> T) -> Option<T> {
    match catch(f) {
        Ok(v) => Some(v),
        Err(e) if kinds.iter().any(|k| e.kind.is_subclass_of(*k)) => None,
        Err(e) => reraise(e),
    }
}

/// The range `Expr._random` draws each symbol's value from: the real parts
/// between `re.0` and `re.1`, the imaginary parts between `im.0` and `im.1`.
#[derive(Clone, Copy, Debug)]
pub struct RandomRange {
    pub re: (f64, f64),
    pub im: (f64, f64),
}

impl RandomRange {
    /// `_random()`'s own: the square from `-1 - I` to `1 + I`.
    pub const COMPLEX: RandomRange = RandomRange {
        re: (-1.0, 1.0),
        im: (-1.0, 1.0),
    };
    const REAL: RandomRange = RandomRange {
        re: (-1.0, 1.0),
        im: (0.0, 0.0),
    };
    /// A single real point.
    const fn point(x: f64) -> RandomRange {
        RandomRange {
            re: (x, x),
            im: (0.0, 0.0),
        }
    }
}

/// `random_complex_number(..., rational=True)`.
fn random_complex_number(range: RandomRange) -> Expr {
    let uniform = |(a, b): (f64, f64)| a + (b - a) * ctx::with_nt(|nt| nt.rng.random());
    let (re, im) = (uniform(range.re), uniform(range.im));
    let rational = |x: f64| stages::nsimplify_rational(&crate::numbers::float_from_f64(x));
    let re = rational(re);
    ops::add(&re, &ops::mul(&s::imaginary_unit(), &rational(im)))
}

/// `mpmath.libmp.libintmath.giant_steps(2, DEFAULT_MAXPREC)`.
const GIANT_STEPS: [i64; 8] = [4, 5, 7, 10, 16, 28, 52, 100];

/// `self._random(None, re_min, im_min, re_max, im_max)`: the value of `e`
/// at a random point, or `None` where it has none with more than one digit
/// of precision.
pub fn random_value(e: &Expr, range: RandomRange) -> Option<Expr> {
    let free = e.free_symbols();
    let reps: Vec<(Expr, Expr)> = free
        .iter()
        .map(|x| (x.clone(), random_complex_number(range)))
        .collect();
    let opts = EvalfOptions {
        subs: (!reps.is_empty()).then_some(reps),
        ..EvalfOptions::default()
    };
    let magnitude = |prec: i64| ops::abs(&evalf_with(e, prec, &opts));
    let mut nmag = if free.is_empty() {
        magnitude(2)
    } else {
        // if an out of range value resulted in evalf problems
        // then return None
        unless(&[ErrorKind::ValueError, ErrorKind::TypeError], || {
            magnitude(2)
        })?
    };
    if !nmag.is_Number() {
        // no attribute _prec
        // e.g. exp_polar(2*I*pi) doesn't evaluate but is_number is True
        return None;
    }
    let mut prec = 1;
    if num_prec(&nmag) == 1 {
        // increase the precision up to the default maximum
        // precision to see if we can get any significance
        for p in GIANT_STEPS {
            prec = p;
            nmag = magnitude(prec);
            if num_prec(&nmag) != 1 {
                break;
            }
        }
    }
    (num_prec(&nmag) != 1).then(|| evalf_with(e, prec.max(15), &opts))
}

/// What `Expr.is_constant` returns.
#[derive(Clone, Debug, PartialEq)]
pub enum Constancy {
    /// `True`, `False` or `None`.
    Known(Option<bool>),
    /// With `failing_number=True`: the value found at two points.
    Number(Expr),
}

/// The flags of `Expr.is_constant`.
#[derive(Clone, Copy, Debug)]
pub struct ConstantFlags {
    pub simplify: bool,
    pub failing_number: bool,
}

impl Default for ConstantFlags {
    fn default() -> Self {
        ConstantFlags {
            simplify: true,
            failing_number: false,
        }
    }
}

/// `denoms(eq)` of `sympy/solvers/solvers.py`: all denominators in `eq`.
pub(crate) fn denoms(eq: &Expr) -> Vec<Expr> {
    let mut dens: Vec<Expr> = Vec::new();
    for p in preorder_traversal(eq, Keys::None) {
        if !p.is_a(Tag::Expr) {
            continue;
        }
        let den = denom(&p);
        if den.is_cls(C::One) {
            continue;
        }
        for d in den.mul_args() {
            if !dens.contains(&d) {
                dens.push(d);
            }
        }
    }
    dens
}

/// `self.is_constant(*wrt)`.
pub fn is_constant(e: &Expr, wrt: &[Expr]) -> Option<bool> {
    match is_constant_with(e, wrt, ConstantFlags::default()) {
        Constancy::Known(v) => v,
        Constancy::Number(_) => unreachable!("only for failing_number"),
    }
}

/// `Pow.is_constant(self, *wrt, simplify=simplify_)`.
fn pow_is_constant(pow: &Expr, wrt: &[Expr], simplify_: bool) -> Option<bool> {
    let expr = if simplify_ {
        simplify(pow)
    } else {
        pow.clone()
    };
    let (b, e) = expr.as_base_exp();
    if equals(&b, &s::zero()) == Some(true) {
        // recalculate with assumptions in case it's unevaluated
        let new = b.pow(&e);
        if new != expr {
            return is_constant(&new, &[]);
        }
    }
    let econ = is_constant(&e, wrt);
    match is_constant(&b, wrt) {
        Some(true) => {
            if econ == Some(true) {
                return Some(true);
            }
            if equals(&b, &s::zero()) == Some(false) {
                return Some(false);
            }
        }
        Some(false) => {}
        None => return None,
    }
    equals(&e, &s::zero())
}

/// `self.is_constant(*wrt, **flags)`.
pub fn is_constant_with(e: &Expr, wrt: &[Expr], flags: ConstantFlags) -> Constancy {
    let known = |b: bool| Constancy::Known(Some(b));
    if e.is_Number() {
        return known(true);
    }
    if e.is_Symbol() {
        return known(!wrt.is_empty() && !wrt.contains(e));
    }
    if e.is_Pow() {
        return Constancy::Known(pow_is_constant(e, wrt, flags.simplify));
    }
    if e.is_number() {
        return known(true);
    }
    let free = e.free_symbols();
    if free.is_empty() {
        return known(true); // assume f(1) is some constant
    }
    // if we are only interested in some symbols and they are not in the
    // free symbols then this expression is constant wrt those symbols
    if !wrt.is_empty() && !wrt.iter().any(|w| free.contains(w)) {
        return known(true);
    }
    let wrt = if wrt.is_empty() { &free } else { wrt };

    // simplify unless this has already been done
    let expr = if flags.simplify {
        simplify(e)
    } else {
        e.clone()
    };
    // is_zero should be a quick assumptions check
    if expr.is_zero() == Some(true) {
        return known(true);
    }

    // Don't attempt substitution or differentiation with non-number symbols
    let wrt_number: Vec<&Expr> = wrt
        .iter()
        .filter(|sym| sym.is_Symbol() && sym.is_commutative() == Some(true))
        .collect();

    // try numerical evaluation to see if we get two different values
    let mut failing_number = None;
    let all_free =
        wrt_number.iter().all(|w| free.contains(w)) && free.iter().all(|f| wrt_number.contains(&f));
    if all_free {
        match compare_values(&expr, &free) {
            Err(Differ) => return known(false),
            Ok(n) => failing_number = n,
        }
    }

    // now we will test each wrt symbol (or all free symbols) to see if the
    // expression depends on them or not using differentiation. This is
    // not sufficient for all expressions, however, so we don't return
    // False if we get a derivative other than 0 with free symbols.
    for w in wrt_number {
        let mut deriv = expr.diff(w);
        if flags.simplify {
            deriv = simplify(&deriv);
        }
        if deriv != s::zero() {
            if pure_complex(&deriv, true).is_none() && flags.failing_number {
                return failing_number.map_or(Constancy::Known(None), Constancy::Number);
            }
            return known(false);
        }
    }
    let zero = fuzzy_or(denoms(e).iter().map(|den| den.is_zero()));
    Constancy::Known(fuzzy_not(zero))
}

/// `expr` has two different values.
struct Differ;

/// The part of `is_constant` that compares the values of `expr` at 0, 1 and
/// two random points: the value where they agree (or are not known).
fn compare_values(expr: &Expr, free: &[Expr]) -> Result<Option<Expr>, Differ> {
    let number = |v: Option<Expr>| v.filter(|v| !v.is_cls(C::NaN));
    // `expr` with every free symbol replaced by `n`
    let at = |n: i64| {
        let value = unless(&[ErrorKind::ZeroDivisionError], || {
            let pairs = free.iter().map(|x| (x.clone(), Expr::integer(n))).collect();
            let v = subs(expr, SubsArgs::Sequence(pairs), true);
            if v.is_cls(C::NaN) {
                // evaluation may succeed when substitution fails
                random_value(expr, RandomRange::point(n as f64))
            } else {
                Some(v)
            }
        });
        number(value.flatten())
    };
    // try 0 (for a) and 1 (for b)
    let Some(a) = at(0) else {
        return Ok(None);
    };
    let differs = |b: &Expr| equals(b, &a) == Some(false);
    if at(1).is_some_and(|b| differs(&b)) {
        return Err(Differ);
    }
    // try random real
    if number(random_value(expr, RandomRange::REAL)).is_some_and(|b| differs(&b)) {
        return Err(Differ);
    }
    // try random complex
    let Some(b) = number(random_value(expr, RandomRange::COMPLEX)) else {
        return Ok(None);
    };
    if differs(&b) {
        return Err(Differ);
    }
    Ok(Some(if a.is_number() { a } else { b }))
}

/// What `Expr.equals(other, failing_expression=True)` returns.
#[derive(Clone, Debug, PartialEq)]
pub enum Equality {
    /// `True`, `False` or `None`.
    Known(Option<bool>),
    /// The difference that did not simplify to 0. (`None` without
    /// `failing_expression`.)
    Failing(Expr),
}

/// `Expr.equals(self, other)`.
pub fn equals(e: &Expr, other: &Expr) -> Option<bool> {
    match equals_or_expression(e, other) {
        Equality::Known(v) => v,
        Equality::Failing(_) => None,
    }
}

/// `Expr.equals(self, other, failing_expression=True)`.
pub fn equals_or_expression(e: &Expr, other: &Expr) -> Equality {
    let known = |b: bool| Equality::Known(Some(b));
    if !other.is_a(Tag::Expr) {
        return known(false);
    }
    if crate::numbers::py_eq(e, other) {
        return known(true);
    }

    // they aren't the same so see if we can make the difference 0;
    // don't worry about doing simplification steps one at a time
    // because if the expression ever goes to 0 then the subsequent
    // simplification steps that are done will be very fast.
    let diff = factor_terms(&simplify(&ops::sub(e, other)), true, false, false, true);
    if !diff.truthy() {
        return known(true);
    }
    if !diff.has_cls(C::Add) && !diff.has_cls(C::Mod) {
        // if there is no expanding to be done after simplifying
        // then this can't be a zero
        return known(false);
    }

    let (_, factors) = diff.as_coeff_mul();
    if factors.len() > 1 {
        // avoid infinity recursion
        let fac_zero: Vec<Option<bool>> = factors.iter().map(|f| equals(f, &s::zero())).collect();
        if !fac_zero.contains(&None) {
            // every part can be decided
            return known(fac_zero.contains(&Some(true)));
        }
    }

    let flags = ConstantFlags {
        simplify: false,
        failing_number: true,
    };
    let constant = is_constant_with(&diff, &[], flags);
    if constant == Constancy::Known(Some(false)) {
        return known(false);
    }
    if !diff.is_number() && constant == Constancy::Known(None) {
        // e.g. unless the right simplification is done, a symbolic
        // zero is possible (see expression of issue 6829: without
        // simplification constant will be None).
        return Equality::Known(None);
    }
    if constant == Constancy::Known(Some(true)) {
        // this gives a number whether there are free symbols or not
        let ndiff = random_value(&diff, RandomRange::COMPLEX);
        // is_comparable will work whether the result is real
        // or complex; it could be None, however.
        if ndiff.is_some_and(|n| n.truthy() && n.is_comparable()) {
            return known(false);
        }
    }

    // sometimes we can use a simplified result to give a clue as to
    // what the expression should be; if the expression is *not* zero
    // then we should have been able to compute that and so now
    // we can just consider the cases where the approximation appears
    // to be zero -- we try to prove it via minimal_polynomial.
    if diff.is_number() {
        // (The next two steps take SymPy minutes for a number as long as the
        // entries of a matrix less one of its eigenvalues, and hours for
        // longer ones. So the proof that needs no solving and factoring
        // comes first there. Not for a short one: SymPy sometimes takes a
        // zero for another number when it solves for a surd, as in
        // `cbrt(expand((cbrt(3) - sqrt(3)*I)**3)) - cbrt(3) + sqrt(3)*I`.)
        if is_long(&diff)
            && let Some(zero) = crate::polys::zero_test::is_zero(&diff)
        {
            return known(zero);
        }
        if let Some(b) = zero_by_surds(&diff) {
            return known(b);
        }
        // try to prove with minimal_polynomial
        if let Some(zero) = polyhooks::minimal_polynomial_is_symbol(&diff) {
            return known(zero);
        }
    }

    // diff has not simplified to zero; constant is either None, True
    // or the number with significance (is_comparable) that was randomly
    // calculated twice as the same value.
    // (`constant not in (True, None)`: SymPy's One equals True there.)
    if let Constancy::Number(n) = &constant
        && *n != s::zero()
        && *n != s::one()
    {
        return known(false);
    }
    Equality::Failing(diff)
}

/// Whether e is made of 60 parts or more.
fn is_long(e: &Expr) -> bool {
    crate::traversal::preorder_traversal(e, crate::traversal::Keys::None)
        .nth(59)
        .is_some()
}

/// The part of `Expr.equals` that solves a numeric `diff` for each of its
/// surds: whether `diff` is zero, where the solutions tell.
fn zero_by_surds(diff: &Expr) -> Option<bool> {
    // try to prove via self-consistency
    let mut surds: Vec<Expr> = atoms(diff, &[Pattern::Class(C::Pow)])
        .into_iter()
        .filter(|s| s.arg(0).is_Integer())
        .collect();
    // it seems to work better to try big ones first
    surds.in_order_by_key(|x| std::cmp::Reverse(x.arg(0).p()));
    let is_zero = |e: Expr| simplify(&e) == s::zero();
    for surd in &surds {
        // simplify is False here -- this expression has already
        // been identified as being hard to identify as zero;
        // we will handle the checking ourselves using nsimplify
        // to see if we are in the right ballpark or not and if so
        // *then* the simplification will be attempted.
        let Some(sol) = polyhooks::solve_unsimplified(diff, surd) else {
            continue; // NotImplementedError
        };
        if sol.is_empty() {
            continue;
        }
        if sol.contains(surd) {
            // the self-consistent result is present
            return Some(true);
        }
        if sol.iter().all(Expr::is_Integer) {
            // perfect powers are removed at instantiation
            // so surd s cannot be an integer
            return Some(false);
        }
        if sol.iter().all(|i| i.is_algebraic() == Some(false)) {
            // a surd is algebraic
            return Some(false);
        }
        if sol.iter().any(|si| surds.contains(si)) {
            // it wasn't equal to s but it is in surds
            // and different surds are not equal
            return Some(false);
        }
        let near = |e: &Expr, constants: &[Expr]| stages::nsimplify_constants(e, constants);
        if sol.iter().any(|si| {
            let d = ops::sub(surd, si);
            near(&d, &[]) == s::zero() && is_zero(d)
        }) {
            return Some(true);
        }
        if surd.is_real() == Some(true)
            && sol
                .iter()
                .any(|si| near(si, std::slice::from_ref(surd)) == *surd && simplify(si) == *surd)
        {
            return Some(true);
        }
    }
    None
}

/// Whether numerical evaluation tells that `diff` is not (identically)
/// zero: a number with a significant value, or an expression whose values
/// with 0 and with 1 for all its symbols differ.
pub(crate) fn takes_nonzero_value(diff: &Expr) -> bool {
    let nonzero = |d: &Expr| {
        let v = crate::evalf::evalf(d, 2);
        if d.is_comparable() {
            return v.is_comparable() && v.is_zero() != Some(true);
        }
        // (a precision of 1: no significant digit)
        let significant = |x: &Expr| {
            x.is_zero() != Some(true)
                && x.is_finite() == Some(true)
                && crate::numbers::num_prec(x) != 1
        };
        crate::evalf::pure_complex(&v, false)
            .is_some_and(|(re, im)| significant(&re) || significant(&im))
    };
    if diff.is_number() {
        return nonzero(diff);
    }
    let free = diff.free_symbols();
    if free.iter().any(|x| x.is_commutative() != Some(true)) {
        return false;
    }
    let at = |v: &Expr| {
        let rule = free.iter().map(|x| (x.clone(), v.clone())).collect();
        diff.xreplace(&rule)
    };
    match crate::error::catch(|| ops::sub(&at(&s::zero()), &at(&s::one()))) {
        Ok(d) => d.is_number() && nonzero(&d),
        Err(_) => false,
    }
}

/// Whether two numbers are certainly different: SymPy's `a.equals(b)` is
/// then not True. `None` when 60 digits do not tell them apart.
pub(crate) fn surely_different(a: &Expr, b: &Expr) -> bool {
    let d = crate::evalf::evalf(&ops::sub(a, b), 60);
    let small = |x: &Expr| {
        x.is_zero() == Some(true)
            || crate::exprtools::py_lt(&ops::abs(x), &Expr::rational(1, 10_i64.pow(18)))
    };
    let (re, im) = d.as_real_imag();
    (re.is_Number() && !small(&re)) || (im.is_Number() && !small(&im))
}
