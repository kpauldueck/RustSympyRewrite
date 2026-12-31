//! `sympy.concrete`: the containers `ExprWithLimits` (`Integral`, `Sum`,
//! `Product`), from `expr_with_limits.py`, `expr_with_intlimits.py`,
//! `summations.py` and `products.py`. Summing and multiplying out are in
//! the modules of those names; what they take from other packages that are
//! not ported goes through `hooks`.

pub mod delta;
pub mod gosper;
pub mod guess;
pub(crate) mod hooks;
pub mod products;
pub mod summations;
pub mod with_int_limits;

use crate::assume::fuzzy_and;
use crate::basic::{_subs, Pattern, atoms, has, xreplace};
use crate::derivative::{EVALUATED, derivative_with, has_diff_wrt};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::functions::{Hints, adjoint, conjugate, transpose};
use crate::generated::{ClassId as C, Tag};
use crate::numbers::{py_eq, s};
use crate::ops;
use crate::py::PyDict;
use crate::symbol::dummy;

fn tuple(args: Vec<Expr>) -> Expr {
    crate::construct::raw(C::Tuple, args)
}

/// One of the `*symbols` of `Integral(function, *symbols)`.
#[derive(Clone, Debug)]
pub enum Limit {
    /// A SymPy object: a symbol, a Tuple `(x, a, b)`, a Relational.
    Expr(Expr),
    /// A Python tuple or list, which may hold `None`: `(x, 1, None)`.
    Seq(Vec<Option<Expr>>),
}

impl From<Expr> for Limit {
    fn from(e: Expr) -> Limit {
        Limit::Expr(e)
    }
}

/// What `_process_limits` makes of one limit: the Tuple's items.
pub(crate) type Limits = Vec<Vec<Expr>>;

fn bad_limits() -> ! {
    raise(ErrorKind::ValueError, "Invalid limits given")
}

/// `flatten(V)`: the items of nested Tuples.
fn flatten(v: &[Option<Expr>]) -> Vec<Option<Expr>> {
    let mut out = Vec::new();
    for x in v {
        match x {
            Some(t) if t.is_cls(C::Tuple) => {
                let inner: Vec<Option<Expr>> = t.args().iter().cloned().map(Some).collect();
                out.extend(flatten(&inner));
            }
            x => out.push(x.clone()),
        }
    }
    out
}

/// `[lo, hi]`, or `[lo, hi, value]` with what replaces the symbol `x`, for
/// the limit `(x, Range(...))`.
fn range_limits(x: &Expr, r: &Expr) -> Vec<Option<Expr>> {
    let step = r.arg(2);
    let (lo, hi) = (crate::sets::inf(r), crate::sets::sup(r));
    let dx = ops::abs(step); // direction doesn't matter
    if py_eq(&dx, &s::one()) {
        return vec![Some(lo), Some(hi)];
    }
    let v = if !lo.is_cls(C::NegativeInfinity) {
        [
            s::zero(),
            ops::floordiv(&ops::sub(&hi, &lo), &dx),
            ops::add(&ops::mul(&dx, x), &lo),
        ]
    } else {
        [
            s::zero(),
            s::infinity(),
            ops::add(&ops::mul(&ops::neg(&dx), x), &hi),
        ]
    };
    v.into_iter().map(Some).collect()
}

/// `_process_limits(*symbols, discrete=discrete)`: the limits and the
/// orientation, -1 when an odd number of limits had no upper bound.
pub(crate) fn process_limits(symbols: &[Limit], discrete: bool) -> (Limits, i64) {
    let mut limits: Limits = Vec::new();
    let mut orientation = 1;
    let type_error = || -> ! {
        raise(
            ErrorKind::TypeError,
            if discrete {
                "use Range, not Interval or Relational"
            } else {
                "use Interval or Relational, not Range"
            },
        )
    };
    for v in symbols {
        let mut v: Vec<Option<Expr>> = match v {
            Limit::Expr(e) if e.is_a(Tag::Relational) || e.is_a(Tag::BooleanFunction) => {
                if discrete {
                    type_error();
                }
                // variable = V.atoms(Symbol).pop(); as_set() refuses more
                // than one
                let set = crate::sets::as_set::as_set(e);
                match e.free_symbols().first() {
                    Some(x) => vec![Some(x.clone()), Some(set)],
                    None => raise(ErrorKind::KeyError, "pop from an empty set"),
                }
            }
            Limit::Expr(e) if e.is_Symbol() || has_diff_wrt(e) => {
                limits.push(match crate::tensor::idx_bounds(e) {
                    (Some(lo), Some(hi)) if e.is_cls(C::Idx) => vec![e.clone(), lo, hi],
                    _ => vec![e.clone()],
                });
                continue;
            }
            Limit::Expr(e) if e.is_cls(C::Tuple) => e.args().iter().cloned().map(Some).collect(),
            Limit::Expr(_) => bad_limits(),
            Limit::Seq(items) => items.clone(),
        };
        if let [Some(x), Some(set)] = v.as_slice()
            && set.is_a(Tag::Set)
        {
            let x = x.clone();
            let bounds = match set.cls() {
                _ if crate::sets::is_interval(set) => {
                    if discrete {
                        type_error();
                    }
                    vec![Some(crate::sets::inf(set)), Some(crate::sets::sup(set))]
                }
                C::Range => {
                    if !discrete {
                        type_error();
                    }
                    range_limits(&x, set)
                }
                // more complicated sets would require splitting, e.g.
                // Union(Interval(1, 3), interval(6,10))
                _ => raise(
                    ErrorKind::NotImplementedError,
                    "expecting Range, Relational or single Interval",
                ),
            };
            v = vec![Some(x)];
            v.extend(bounds);
        }
        let mut v = flatten(&v);
        let Some(first) = v.first() else {
            raise(ErrorKind::IndexError, "list index out of range")
        };
        let Some(newsymbol) = first.clone().filter(|x| x.is_Symbol() || has_diff_wrt(x)) else {
            bad_limits()
        };
        if v.len() == 3 {
            // general case
            if v[2].is_none() && v[1].is_some() {
                orientation = -orientation;
            }
            v.retain(Option::is_some);
        }
        let idx = newsymbol.is_cls(C::Idx);
        if idx && v.len() != 3 {
            bad_limits();
        }
        match v.as_slice() {
            [_] | [_, None] => limits.push(vec![newsymbol]),
            [_, Some(a)] => limits.push(vec![newsymbol, a.clone()]),
            [_, Some(a), Some(b)] => {
                if idx {
                    // Idx represents an integer which may have
                    // specified values it can take on; if it is
                    // given such a value, an error is raised here
                    // if the summation would try to give it a larger
                    // or smaller value than permitted. None and Symbolic
                    // values will not raise an error.
                    let (lo, hi) = crate::tensor::idx_bounds(&newsymbol);
                    let fails = |r: Expr| r == s::false_();
                    if lo.is_some_and(|lo| fails(ops::ge(a, &lo))) {
                        raise(
                            ErrorKind::ValueError,
                            "Summation will set Idx value too low.",
                        );
                    }
                    if hi.is_some_and(|hi| fails(ops::le(b, &hi))) {
                        raise(
                            ErrorKind::ValueError,
                            "Summation will set Idx value too high.",
                        );
                    }
                }
                limits.push(vec![newsymbol, a.clone(), b.clone()]);
            }
            [_, _, _, _] => match v.iter().cloned().collect::<Option<Vec<Expr>>>() {
                Some(v) => limits.push(v),
                None => not_ported("a limit of four items with a None"),
            },
            _ => bad_limits(),
        }
    }
    (limits, orientation)
}

/// Whether the class is a Sum or a Product, not an Integral or one of the
/// base classes.
fn discrete(cls: C) -> bool {
    !is_integral(cls) && !is_base(cls)
}

fn is_integral(cls: C) -> bool {
    matches!(
        cls,
        C::Integral | C::NonElementaryIntegral | C::IndexedIntegral
    )
}

/// `ExprWithLimits`, `ExprWithIntLimits` and `AddWithLimits`, which nothing in
/// SymPy makes objects of, but which can be called.
fn is_base(cls: C) -> bool {
    cls == C::AddWithLimits || needs_bounds(cls)
}

/// `ExprWithLimits` and `ExprWithIntLimits`: `ExprWithLimits.__new__` needs
/// bounds and does not use the orientation of the limits.
fn needs_bounds(cls: C) -> bool {
    matches!(cls, C::ExprWithLimits | C::ExprWithIntLimits)
}

/// `_common_new(cls, function, *symbols, discrete=...)`: the special value
/// (`Err`), or function, limits and orientation.
fn common_new(cls: C, function: &Expr, symbols: &[Limit]) -> Result<(Expr, Limits, i64), Expr> {
    let discrete = discrete(cls);
    let mut function = function.clone();
    if function.is_cls(C::Equality) {
        // This transforms e.g. Integral(Eq(x, y)) to Eq(Integral(x), Integral(y))
        // but that is only valid for definite integrals.
        let (limits, _) = process_limits(symbols, discrete);
        if limits.is_empty() || limits.iter().any(|l| l.len() != 3) {
            crate::ctx::warn_deprecated();
        }
        return Err(crate::relational::equality(
            &new(cls, function.arg(0), symbols),
            &new(cls, function.arg(1), symbols),
        ));
    }
    if function.is_cls(C::NaN) {
        return Err(function);
    }

    let mut limits;
    let mut orientation = 1;
    if !symbols.is_empty() {
        (limits, orientation) = process_limits(symbols, discrete);
        for li in &mut limits {
            if li.len() == 4 {
                function = function.subs(&li[0], &li[3]);
                li.pop();
            }
        }
    } else {
        // symbol not provided -- we can still try to compute a general form
        let free = function.free_symbols();
        if free.len() != 1 {
            raise(
                ErrorKind::ValueError,
                format!("specify dummy variables for {function}"),
            );
        }
        limits = vec![free];
    }

    // denest any nested calls
    while function.is_cls(cls) {
        let inner = function.args()[1..].iter().map(|l| l.args().to_vec());
        limits.splice(0..0, inner);
        function = function.arg(0).clone();
    }

    // Any embedded piecewise functions need to be brought out to the
    // top level. We only fold Piecewise that contain the integration
    // variable.
    let piecewise = Pattern::Class(C::Piecewise);
    let found = atoms(&function, std::slice::from_ref(&piecewise));
    if !found.is_empty() {
        let vars: Vec<Pattern> = limits.iter().map(|l| Pattern::Expr(l[0].clone())).collect();
        let reps: PyDict<Expr, Expr> = found
            .into_iter()
            .filter(|p| !has(p, &vars))
            .map(|p| (p, dummy(None, &[])))
            .collect();
        // mask off those that don't
        function = xreplace(&function, &reps);
        // do the fold
        if has(&function, &[piecewise]) {
            function = crate::functions::piecewise::piecewise_fold(&function, Some(true));
        }
        // remove the masking
        function = xreplace(
            &function,
            &reps.iter().map(|(k, v)| (v.clone(), k.clone())).collect(),
        );
    }
    Ok((function, limits, orientation))
}

/// `Integral(function, *symbols)`, `Sum(function, *symbols)` or
/// `Product(function, *symbols)`.
pub fn new(cls: C, function: &Expr, symbols: &[Limit]) -> Expr {
    if crate::vector::basisdependent::Family::of(function).is_some() {
        // Integral.__new__: function._eval_Integral(*symbols)
        if !is_integral(cls) {
            not_ported(format!("{cls:?} of a vector"));
        }
        return crate::vector::basisdependent::eval_integral(function, symbols);
    }
    if is_integral(cls) && function.is_cls(C::Poly) {
        // Integral(Poly) is deprecated
        crate::ctx::warn_deprecated();
    }
    let (function, limits, orientation) = match common_new(cls, function, symbols) {
        Ok(v) => v,
        Err(e) => return e,
    };
    if (discrete(cls) || needs_bounds(cls)) && limits.iter().any(|l| l.len() != 3) {
        let cls = match needs_bounds(cls) {
            true => C::ExprWithLimits,
            false => cls,
        };
        raise(
            ErrorKind::ValueError,
            format!("{cls:?} requires values for lower and upper bounds."),
        );
    }
    let commutative = function.is_commutative();
    let mut args = Vec::with_capacity(limits.len() + 1);
    args.push(if cls == C::Product || needs_bounds(cls) {
        function
    } else {
        // (orientation not used in ExprWithLimits)
        match crate::polys::Poly::of(&function) {
            Some(_) if orientation == 1 => function,
            Some(p) => p.neg().into_expr(),
            // (`orientation` is an int, so it has no `__mul__` for this)
            None => ops::reflected::mul(&Expr::integer(orientation), &function),
        }
    });
    args.extend(limits.into_iter().map(tuple));
    crate::construct::node_with_commutative(cls, args, commutative)
}

/// [`new`] with the limits as SymPy objects.
pub fn with_limits(cls: C, function: &Expr, limits: &[Expr]) -> Expr {
    let symbols: Vec<Limit> = limits.iter().cloned().map(Limit::Expr).collect();
    new(cls, function, &symbols)
}

/// The limit `(i, a, b)` as the Tuple it becomes.
pub fn limit3(i: &Expr, a: &Expr, b: &Expr) -> Expr {
    tuple(vec![i.clone(), a.clone(), b.clone()])
}

/// `Integral(function, *symbols)`.
pub fn integral(function: &Expr, symbols: &[Limit]) -> Expr {
    new(C::Integral, function, symbols)
}

/// `Sum(function, *symbols)`.
pub fn sum(function: &Expr, symbols: &[Limit]) -> Expr {
    new(C::Sum, function, symbols)
}

/// `Product(function, *symbols)`.
pub fn product(function: &Expr, symbols: &[Limit]) -> Expr {
    new(C::Product, function, symbols)
}

/// `e.limits`.
pub fn limits(e: &Expr) -> &[Expr] {
    &e.args()[1..]
}

/// `e.variables`.
pub fn variables(e: &Expr) -> Vec<Expr> {
    limits(e).iter().map(|l| l.arg(0).clone()).collect()
}

/// `e.has_finite_limits`.
pub fn has_finite_limits(e: &Expr) -> Option<bool> {
    let mut ret_none = false;
    for lim in limits(e) {
        if lim.args().len() == 3 {
            let bounds = &lim.args()[1..];
            if bounds.iter().any(|l| l.is_infinite() == Some(true)) {
                // Any of the bounds are +/-oo
                return Some(false);
            } else if bounds.iter().any(|l| l.is_infinite().is_none()) {
                // Maybe there are assumptions on the variable?
                ret_none |= lim.arg(0).is_infinite().is_none();
            }
        } else {
            ret_none |= lim.arg(0).is_infinite().is_none();
        }
    }
    (!ret_none).then_some(true)
}

/// `e.has_reversed_limits`.
pub fn has_reversed_limits(e: &Expr) -> Option<bool> {
    let mut ret_none = false;
    for lim in limits(e) {
        let [_, a, b] = lim.args() else {
            return None;
        };
        let dif = ops::sub(b, a);
        if dif.is_extended_negative() == Some(true) {
            return Some(true);
        }
        ret_none |= dif.is_extended_nonnegative() != Some(true);
    }
    (!ret_none).then_some(false)
}

/// `e.has_empty_sequence` (`Sum` and `Product`).
pub fn has_empty_sequence(e: &Expr) -> Option<bool> {
    let mut ret_none = false;
    for lim in limits(e) {
        let dif = ops::sub(lim.arg(1), lim.arg(2));
        let eq = crate::relational::equality(&dif, &s::one());
        if eq == s::true_() {
            return Some(true);
        }
        ret_none |= eq != s::false_();
    }
    (!ret_none).then_some(false)
}

/// The `_eval_is_<fact>` handlers `Sum` and `Product` define (`Integral`'s
/// is in `integrals`).
pub(crate) fn eval_is(e: &Expr, fact: Fact, owner: &str) -> Option<bool> {
    let yes = |b: bool| b.then_some(true);
    let f = e.arg(0);
    let empty = || has_empty_sequence(e) == Some(true);
    let finite = || has_finite_limits(e) == Some(true);
    match owner {
        "Sum._eval_is_zero" => yes(f.is_zero() == Some(true) || empty()),
        "Sum._eval_is_extended_real" | "Product._eval_is_extended_real" => {
            if empty() {
                return Some(true);
            }
            f.is_extended_real()
        }
        "Sum._eval_is_positive" | "Sum._eval_is_negative" => {
            if finite() && has_reversed_limits(e) == Some(false) {
                return f.is(fact);
            }
            None
        }
        "Sum._eval_is_finite" | "Product._eval_is_finite" => {
            yes(finite() && f.is_finite() == Some(true))
        }
        "Product._eval_is_zero" => {
            if empty() {
                return Some(false);
            }
            let z = f.is_zero();
            if z == Some(true) {
                return Some(true);
            }
            // A Product is zero only if its term is zero assuming finite limits.
            if finite() { z } else { None }
        }
        "Product._eval_is_positive" | "Product._eval_is_nonnegative" => {
            yes(empty() || f.is(fact) == Some(true) && finite())
        }
        "Product._eval_is_extended_nonnegative" => {
            yes(empty() || f.is_extended_nonnegative() == Some(true))
        }
        "Product._eval_is_extended_nonpositive" => yes(empty()),
        o => not_ported(o),
    }
}

/// What `ExprWithLimits._eval_subs` needs of `old` and `new`, which may be
/// function classes.
pub(crate) struct Change<'a> {
    /// Whether `old` is an undefined function `Function('f')`.
    pub undefined: bool,
    /// `old`, unless it is a function class.
    pub old: Option<&'a Expr>,
    /// `new`, unless it is a function class.
    pub new: Option<&'a Expr>,
    /// `x._subs(old, new)`.
    pub sub: &'a dyn Fn(&Expr) -> Expr,
    /// `x.subs(old, new)`.
    pub subs: &'a dyn Fn(&Expr) -> Expr,
}

/// `ExprWithLimits._eval_subs(old, new)`.
pub(crate) fn eval_subs(e: &Expr, old: &Expr, new: &Expr) -> Expr {
    eval_subs_with(
        e,
        &Change {
            undefined: false,
            old: Some(old),
            new: Some(new),
            sub: &|x| _subs(x, old, new),
            subs: &|x| x.subs(old, new),
        },
    )
}

/// [`eval_subs`] for a [`Change`].
pub(crate) fn eval_subs_with(e: &Expr, change: &Change<'_>) -> Expr {
    let mut func = e.arg(0).clone();
    let mut limits: Vec<Vec<Expr>> = limits(e).iter().map(|l| l.args().to_vec()).collect();
    let Change {
        old,
        new,
        sub,
        subs,
        ..
    } = *change;

    // If one of the expressions we are replacing is used as a func index
    // one of two things happens.
    //   - the old variable first appears as a free variable
    //     so we perform all free substitutions before it becomes
    //     a func index.
    //   - the old variable first appears as a func index, in
    //     which case we ignore.  See change_index.

    // Reorder limits to match standard mathematical practice for scoping
    limits.reverse();

    let bounds = |xab: &[Expr]| -> Vec<Expr> {
        let mut out = vec![xab[0].clone()];
        out.extend(xab[1..].iter().map(sub));
        out
    };
    let old_free = old.map(Expr::free_symbols).unwrap_or_default();
    let meets = |x: &Expr| x.free_symbols().iter().any(|i| old_free.contains(i));
    if !old.is_some_and(Expr::is_Symbol) || meets(e) {
        let mut sub_into_func = true;
        for xab in &mut limits {
            if xab.len() == 1 && old == Some(&xab[0]) {
                let new = new.expect("an expression for an expression");
                *xab = if crate::derivative::diff_wrt(new) {
                    vec![new.clone()]
                } else {
                    vec![xab[0].clone(), xab[0].clone()]
                };
            }
            *xab = bounds(xab);
            if meets(&xab[0]) {
                sub_into_func = false;
                break;
            }
        }
        match old {
            // set(old.args) of a class: a property object
            None if change.undefined => {
                raise(ErrorKind::TypeError, "'property' object is not iterable")
            }
            Some(old) if old.is_cls(C::AppliedUndef) => {
                let vars = variables(e);
                let symbols = match new {
                    Some(new) => atoms(new, &[Pattern::Tag(Tag::Symbol)]),
                    None => vec![],
                };
                if symbols
                    .iter()
                    .any(|x| vars.contains(x) && !old.args().contains(x))
                {
                    raise(
                        ErrorKind::ValueError,
                        "substitution cannot create dummy dependencies",
                    );
                }
                sub_into_func = true;
            }
            _ => {}
        }
        if sub_into_func {
            func = subs(&func);
        }
    } else {
        // old is a Symbol and a dummy variable of some limit
        for xab in &mut limits {
            if xab.len() == 3 {
                *xab = bounds(xab);
                if old == Some(&xab[0]) {
                    break;
                }
            }
        }
    }
    // simplify redundant limits (x, x)  to (x, )
    for xab in &mut limits {
        if xab.len() == 2 && ops::sub(&xab[0], &xab[1]).is_zero() == Some(true) {
            xab.pop();
        }
    }

    // Reorder limits back to representation-form
    limits.reverse();

    let limits: Vec<Expr> = limits.into_iter().map(tuple).collect();
    with_limits(e.cls(), &func, &limits)
}

/// `AddWithLimits._eval_conjugate`, `_eval_transpose` and `_eval_adjoint`,
/// for `f` conjugate, transpose or adjoint.
pub(crate) fn add_map(e: &Expr, f: fn(&Expr) -> Expr) -> Option<Expr> {
    let real = fuzzy_and(
        limits(e)
            .iter()
            .flat_map(|l| l.args().iter().map(Expr::is_real)),
    );
    (real == Some(true)).then(|| with_limits(e.cls(), &f(e.arg(0)), limits(e)))
}

/// `e._eval_conjugate()`, `e._eval_transpose()` or `e._eval_adjoint()` for
/// the class `owner` that defines it, when that is one of these.
pub(crate) fn eval_conjugate(e: &Expr, owner: &str) -> Option<Option<Expr>> {
    match owner {
        "AddWithLimits" => Some(add_map(e, conjugate)),
        "Product" => Some(Some(with_limits(e.cls(), &conjugate(e.arg(0)), limits(e)))),
        _ => None,
    }
}

/// See [`eval_conjugate`].
pub(crate) fn eval_transpose(e: &Expr, owner: &str) -> Option<Option<Expr>> {
    match owner {
        "AddWithLimits" => Some(add_map(e, transpose)),
        "Product" => Some(
            (e.is_commutative() == Some(true))
                .then(|| with_limits(e.cls(), &transpose(e.arg(0)), limits(e))),
        ),
        _ => None,
    }
}

/// See [`eval_conjugate`].
pub(crate) fn eval_adjoint(e: &Expr, owner: &str) -> Option<Option<Expr>> {
    (owner == "AddWithLimits").then(|| add_map(e, adjoint))
}

/// `AddWithLimits._eval_expand_basic(**hints)`.
pub(crate) fn expand_basic(e: &Expr, hints: &Hints) -> Expr {
    let summand = e.arg(0).expand(true, hints);
    let force = hints.is_set("force");
    if summand.is_Add()
        && (force || summand.is_commutative() == Some(true) && has_finite_limits(e) != Some(false))
    {
        return crate::add::add(
            summand
                .args()
                .iter()
                .map(|i| with_limits(e.cls(), i, limits(e)))
                .collect(),
        );
    }
    if summand != *e.arg(0) {
        return with_limits(e.cls(), &summand, limits(e));
    }
    e.clone()
}

/// `f` with all but the last limit of `e`, and that limit.
fn outer_limit(e: &Expr) -> (Expr, &Expr) {
    let (limit, inner) = limits(e).split_last().expect("a limit");
    let f = e.arg(0);
    if inner.is_empty() {
        (f.clone(), limit)
    } else {
        // f is the argument to a Sum
        (with_limits(e.cls(), f, inner), limit)
    }
}

/// `Sum._eval_derivative(x)`.
pub(crate) fn sum_eval_derivative(e: &Expr, x: &Expr) -> Option<Expr> {
    if x.is_Symbol() && !e.free_symbols().contains(x) {
        return Some(s::zero());
    }
    let (f, limit) = outer_limit(e);
    if limit.args()[1..]
        .iter()
        .any(|a| a.free_symbols().contains(x))
    {
        return None;
    }
    let df = derivative_with(&f, std::slice::from_ref(x), EVALUATED);
    Some(with_limits(C::Sum, &df, std::slice::from_ref(limit)))
}

/// `Product._eval_derivative(x)`.
pub(crate) fn product_eval_derivative(e: &Expr, x: &Expr) -> Option<Expr> {
    if x.is_Symbol() && !e.free_symbols().contains(x) {
        return Some(s::zero());
    }
    let (f, limit) = outer_limit(e);
    let (i, a, b) = (limit.arg(0), limit.arg(1), limit.arg(2));
    if a.free_symbols().contains(x) || b.free_symbols().contains(x) {
        return None;
    }
    let h = dummy(None, &[]);
    let one = s::one();
    let part = |lo: &Expr, hi: &Expr| {
        with_limits(
            C::Product,
            &f,
            &[tuple(vec![i.clone(), lo.clone(), hi.clone()])],
        )
    };
    let below = part(a, &ops::sub(&h, &one));
    let above = part(&ops::add(&h, &one), b);
    let df = derivative_with(&f, std::slice::from_ref(x), EVALUATED).subs(i, &h);
    Some(with_limits(
        C::Sum,
        &ops::mul(&ops::mul(&below, &above), &df),
        &[tuple(vec![h, a.clone(), b.clone()])],
    ))
}

/// `e.bound_symbols`: the variables that have bounds.
pub fn bound_symbols(e: &Expr) -> Vec<Expr> {
    limits(e)
        .iter()
        .filter(|l| l.args().len() != 1)
        .map(|l| l.arg(0).clone())
        .collect()
}

/// `e._eval_interval(x, a, b)`: `e` with `(x, a, b)` for each limit of `x`.
pub fn eval_interval(e: &Expr, x: &Expr, a: &Expr, b: &Expr) -> Expr {
    let limits: Vec<Expr> = limits(e)
        .iter()
        .map(|i| {
            if i.arg(0) != x {
                i.clone()
            } else {
                limit3(x, a, b)
            }
        })
        .collect();
    with_limits(e.cls(), e.arg(0), &limits)
}

/// `AddWithLimits._eval_factor()`.
pub fn eval_factor(e: &Expr) -> Expr {
    let lims = limits(e);
    let (last, inner) = lims.split_last().expect("a limit");
    if inner.is_empty() {
        let summand = hooks::factor(e.arg(0));
        if summand.is_Mul() {
            let vars = variables(e);
            let (out, rest): (Vec<Expr>, Vec<Expr>) =
                summand.args().iter().cloned().partition(|w| {
                    w.is_commutative() == Some(true)
                        && !w.free_symbols().iter().any(|v| vars.contains(v))
                });
            return ops::mul(
                &crate::mul::mul(out),
                &with_limits(e.cls(), &crate::mul::mul(rest), lims),
            );
        }
    } else {
        let summand = hooks::factor(&with_limits(e.cls(), e.arg(0), inner));
        let one_limit = std::slice::from_ref(last);
        if !summand.has(last.arg(0)) {
            return ops::mul(
                &with_limits(e.cls(), &s::one(), one_limit).doit(&Hints::default()),
                &summand,
            );
        } else if summand.is_Mul() {
            return hooks::factor(&with_limits(e.cls(), &summand, one_limit));
        }
    }
    e.clone()
}
