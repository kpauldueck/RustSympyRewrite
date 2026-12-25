//! `sympy.calculus.util`: the continuous domain, range, periodicity,
//! convexity and extrema of a function of one variable.
//!
//! `solveset`, `solve_univariate_inequality`, `simplify`, `limit` and the
//! polys functions are reached through [`crate::polyhooks`].

use crate::basic::{Pattern, atoms, has};
use crate::calculus::singularities::singularities;
use crate::derivative::diff;
use crate::error::{ErrorKind, SympyError, catch_kind, raise};
use crate::expand;
use crate::expr::Expr;
use crate::facts::Fact;
use crate::functions::trigonometric::period as trig_period;
use crate::functions::{Hints, call, im, re};
use crate::generated::{ClassId as C, Tag};
use crate::kind::{Kind, kind};
use crate::limit::compute_limit;
use crate::matrices::special::hessian;
use crate::numbers::{equal_valued, py_eq, s};
use crate::ops;
use crate::polyhooks::{
    compogen, decompogen, degree, equals, factor, lcm_list, simplify, solve_univariate_inequality,
    solveset, solveset_real,
};
use crate::relational::{lhs, rhs};
use crate::sets::{
    self, boolean, complement, finite_set, intersection, is_finite_set, is_in, is_interval,
    is_subset, reals, union,
};
use crate::symbol::{dummy, symbol as new_symbol};

fn not_implemented(msg: impl Into<String>) -> ! {
    raise(ErrorKind::NotImplementedError, msg.into())
}

fn is_yes(v: Option<bool>) -> bool {
    v == Some(true)
}

/// The Functions whose discontinuities `continuous_domain` knows.
const IMPLEMENTED: [C; 27] = [
    C::Exp,
    C::Log,
    C::Abs,
    C::Sin,
    C::Cos,
    C::Tan,
    C::Cot,
    C::Sec,
    C::Csc,
    C::Asin,
    C::Acos,
    C::Atan,
    C::Acot,
    C::Asec,
    C::Acsc,
    C::Sinh,
    C::Cosh,
    C::Tanh,
    C::Coth,
    C::Sech,
    C::Csch,
    C::Asinh,
    C::Acosh,
    C::Atanh,
    C::Acoth,
    C::Asech,
    C::Acsch,
];

/// Whether `e` is a `frac(x)`.
fn is_frac(e: &Expr) -> bool {
    e.is_cls(C::Frac)
}

/// The relations that the argument `x` of a function must satisfy: all of
/// them (`constraints`), or one of them (`constraints_union`).
enum Constraints {
    All(Vec<Expr>),
    Any(Vec<Expr>),
}

fn constraints(func: C, x: &Expr) -> Option<Constraints> {
    let (zero, one, m1) = (s::zero(), s::one(), s::negative_one());
    Some(match func {
        C::Log => Constraints::All(vec![ops::gt(x, &zero)]),
        C::Asin | C::Acos => Constraints::All(vec![ops::ge(x, &m1), ops::le(x, &one)]),
        C::Acosh => Constraints::All(vec![ops::ge(x, &one)]),
        C::Atanh => Constraints::All(vec![ops::gt(x, &m1), ops::lt(x, &one)]),
        C::Asech => Constraints::All(vec![ops::gt(x, &zero), ops::le(x, &one)]),
        C::Asec | C::Acsc => Constraints::Any(vec![ops::le(x, &m1), ops::ge(x, &one)]),
        C::Acoth => Constraints::Any(vec![ops::lt(x, &m1), ops::gt(x, &one)]),
        _ => return None,
    })
}

/// `continuous_domain(f, symbol, domain)`.
pub fn continuous_domain(f: &Expr, symbol: &Expr, domain: &Expr) -> Expr {
    if !is_yes(is_subset(domain, &reals())) {
        not_implemented("Domain must be a subset of S.Reals.");
    }
    let functions = atoms(f, &[Pattern::Tag(Tag::Function)]);
    if functions.iter().any(|fct| {
        has(fct, &[Pattern::Expr(symbol.clone())])
            && !IMPLEMENTED.contains(&fct.cls())
            && !is_frac(fct)
    }) {
        not_implemented("Unable to determine the domain of the given function.");
    }
    let solve = |relation: &Expr| {
        let solution = solve_univariate_inequality(relation, symbol, true, &reals());
        sets::as_set::as_set(&solution)
    };

    let mut cont_domain = domain.clone();
    for atom in atoms(f, &[Pattern::Class(C::Pow)]) {
        let (base, exp) = (atom.arg(0), atom.arg(1));
        let (_, den) = exp.as_numer_denom();
        if is_yes(exp.is_rational()) && is_yes(den.is_odd()) {
            continue; // 0**negative handled by singularities()
        }
        let constraint = solve(&ops::ge(base, &s::zero()));
        cont_domain = intersection(vec![constraint, cont_domain]);
    }

    let x = new_symbol("x");
    for atom in functions {
        match constraints(atom.cls(), &x) {
            Some(Constraints::All(relations)) => {
                for c in relations {
                    let constraint_set = solve(&c.subs(&x, atom.arg(0)));
                    cont_domain = intersection(vec![constraint_set, cont_domain]);
                }
            }
            Some(Constraints::Any(relations)) => {
                let constraint_set = relations.iter().fold(s::empty_set(), |set, c| {
                    union(vec![set, solve(&c.subs(&x, atom.arg(0)))])
                });
                cont_domain = intersection(vec![constraint_set, cont_domain]);
            }
            None if atom.is_cls(C::Acot) => {
                // acot() has a step discontinuity at 0, which singularities()
                // does not report.
                cont_domain = complement(&cont_domain, &solveset_real(atom.arg(0), symbol));
            }
            None if is_frac(&atom) => {
                let arg = atom.arg(0);
                let r = function_range(arg, symbol, domain);
                let r = intersection(vec![r, sets::integers()]);
                let discont = if is_yes(is_finite_set(&r)) {
                    sets::iter::list(&r).iter().fold(s::empty_set(), |set, n| {
                        union(vec![set, solveset_real(&ops::sub(arg, n), symbol)])
                    })
                } else {
                    let condition = sets::contains(&sets::integers(), arg);
                    sets::conditionset::new(symbol, &condition, &cont_domain)
                };
                cont_domain = complement(&cont_domain, &discont);
            }
            None => {}
        }
    }
    complement(&cont_domain, &singularities(f, symbol, Some(domain)))
}

/// `iterable(set)`: whether `iter(set)` works. It asks the arguments of a
/// Union for their iterators at once; the other iterators are generators,
/// which fail later.
fn iterable(set: &Expr) -> bool {
    match set.cls() {
        C::Union => set.args().iter().all(iterable),
        C::EmptySet
        | C::FiniteSet
        | C::Intersection
        | C::Complement
        | C::SymmetricDifference
        | C::ImageSet
        | C::ProductSet
        | C::PowerSet
        | C::Range
        | C::Integers
        | C::Naturals
        | C::Naturals0
        | C::Rationals => true,
        _ => false,
    }
}

/// `function_range(f, symbol, domain)`.
pub fn function_range(f: &Expr, symbol: &Expr, domain: &Expr) -> Expr {
    if domain.is_cls(C::EmptySet) {
        return s::empty_set();
    }
    let mut domain = domain.clone();
    let period = periodicity(f, symbol, false);
    if let Some(period) = period {
        if py_eq(&period, &s::zero()) {
            // the expression is constant wrt symbol
            return finite_set(vec![f.expand(true, &Hints::default())]);
        }
        let unbounded = |d: &Expr| {
            is_interval(d) && is_yes(ops::sub(&sets::inf(d), &sets::sup(d)).is_infinite())
        };
        if unbounded(&domain) || domain.is_cls(C::Union) && domain.args().iter().any(unbounded) {
            domain = sets::interval_with(&s::zero(), &period, false, false);
        }
    }

    let no_range = || -> ! { not_implemented("Unable to find range for the given domain.") };
    let intervals = continuous_domain(f, symbol, &domain);
    let interval_iter = if is_interval(&intervals) || intervals.is_cls(C::FiniteSet) {
        vec![intervals]
    } else if intervals.is_cls(C::Union) {
        intervals.args().to_vec()
    } else {
        no_range()
    };
    let one = |e: Expr| finite_set(vec![e]);
    let mut range_int = s::empty_set();
    for interval in &interval_iter {
        if interval.is_cls(C::FiniteSet) {
            for singleton in interval.args() {
                if is_in(singleton, &domain) {
                    range_int = union(vec![range_int, one(f.subs(symbol, singleton))]);
                }
            }
        } else if is_interval(interval) {
            let mut vals = s::empty_set();
            let mut critical_values = s::empty_set();
            let bounds = [
                (sets::left_open(interval), sets::inf(interval), "+"),
                (sets::right_open(interval), sets::sup(interval), "-"),
            ];
            for (is_open, limit_point, direction) in bounds {
                if is_open {
                    let value = compute_limit(f, symbol, &limit_point, direction);
                    critical_values = union(vec![critical_values, one(value)]);
                    vals = union(vec![vals, critical_values.clone()]);
                } else {
                    vals = union(vec![vals, one(f.subs(symbol, &limit_point))]);
                }
            }

            let critical_points = solveset(&f.diff(symbol), Some(symbol), interval);
            if !iterable(&critical_points) {
                not_implemented(format!("Unable to find critical points for {f}"));
            }
            if critical_points.is_cls(C::ImageSet) {
                not_implemented(format!("Infinite number of critical points for {f}"));
            }
            for critical_point in sets::iter::iter(&critical_points) {
                vals = union(vec![vals, one(f.subs(symbol, &critical_point))]);
            }

            let (inf, sup) = (sets::inf(&vals), sets::sup(&vals));
            let (mut left_open, mut right_open) = (false, false);
            if !critical_values.is_cls(C::EmptySet) {
                left_open = py_eq(&sets::inf(&critical_values), &inf);
                right_open = py_eq(&sets::sup(&critical_values), &sup);
            }
            let values = sets::interval(&inf, &sup, &boolean(left_open), &boolean(right_open));
            range_int = union(vec![range_int, values]);
        } else {
            no_range()
        }
    }
    range_int
}

/// `not_empty_in(finset_intersection, *syms)`; `None` where SymPy falls off
/// the end.
pub fn not_empty_in(finset_intersection: &Expr, syms: &[Expr]) -> Option<Expr> {
    if syms.is_empty() {
        raise(
            ErrorKind::ValueError,
            "One or more symbols must be given in syms.",
        );
    }
    if finset_intersection.is_cls(C::EmptySet) {
        return Some(s::empty_set());
    }
    let arg = |i: usize| match finset_intersection.args().get(i) {
        Some(a) => a.clone(),
        None => raise(ErrorKind::IndexError, "tuple index out of range"),
    };
    if finset_intersection.is_cls(C::Union) {
        let elm_in_sets = arg(0);
        let rest = not_empty_in(&arg(1), syms)
            .unwrap_or_else(|| raise(ErrorKind::SympifyError, "SympifyError: None"));
        return Some(union(vec![rest, elm_in_sets]));
    }
    let (finite, sets_) = if finset_intersection.is_cls(C::FiniteSet) {
        (finset_intersection.clone(), reals())
    } else {
        (arg(1), arg(0))
    };
    if !finite.is_cls(C::FiniteSet) {
        raise(
            ErrorKind::ValueError,
            format!("A FiniteSet must be given, not {finite}"),
        );
    }
    let [symb] = syms else {
        not_implemented("more than one variables not handled");
    };

    // elm_domain: the domain of an expression in any given interval
    let elm_domain = |expr: &Expr, intrvl: &Expr| {
        if !is_interval(intrvl) {
            raise(
                ErrorKind::AttributeError,
                format!("'{}' object has no attribute 'start'", intrvl.class_name()),
            );
        }
        let solve = |f: &Expr| solveset(f, Some(symb), &reals());
        let (start, end) = (sets::start(intrvl), sets::end(intrvl));
        let singularities = solve(&expr.as_numer_denom().1);
        let domain1 = if !sets::right_open(intrvl) {
            solve(&ops::le(expr, &end))
        } else if end.is_cls(C::Infinity) {
            reals()
        } else {
            solve(&ops::lt(expr, &end))
        };
        let domain2 = if !sets::left_open(intrvl) {
            solve(&ops::ge(expr, &start))
        } else if start.is_cls(C::NegativeInfinity) {
            reals()
        } else {
            solve(&ops::gt(expr, &start))
        };
        // domain in the interval
        let expr_with_sing = intersection(vec![domain1, domain2]);
        complement(&expr_with_sing, &singularities)
    };
    let all = |intrvl: &Expr| {
        union(
            finite
                .args()
                .iter()
                .map(|element| elm_domain(element, intrvl))
                .collect(),
        )
    };
    if is_interval(&sets_) {
        return Some(all(&sets_));
    }
    if sets_.is_cls(C::Union) {
        return Some(
            sets_
                .args()
                .iter()
                .fold(s::empty_set(), |acc, i| union(vec![acc, all(i)])),
        );
    }
    None
}

/// `periodicity(f, symbol, check)`: a period of `f`, zero for a constant,
/// `None` when it is aperiodic or has a complex period.
pub fn periodicity(f: &Expr, symbol: &Expr, check: bool) -> Option<Expr> {
    if kind(symbol) != Kind::Number {
        not_implemented("Cannot use symbol of this kind");
    }
    let temp = dummy(Some("x"), &[(Fact::Real, true)]);
    let mut f = f.subs(symbol, &temp);
    let symbol = &temp;

    // _check: the checked period
    let checked = |orig_f: &Expr, period: &Expr| -> Result<Expr, SympyError> {
        let new_f = orig_f.subs(symbol, &ops::add(symbol, period));
        if equals(&new_f, orig_f) == Some(true) {
            Ok(period.clone())
        } else {
            Err(SympyError {
                kind: ErrorKind::NotImplementedError,
                message: "The period of the given function cannot be verified.".into(),
            })
        }
    };
    let or_raise = |r: Result<Expr, SympyError>| r.unwrap_or_else(|e| crate::error::reraise(e));

    let mut orig_f = f.clone();
    let mut period: Option<Expr> = None;
    if f.is_a(Tag::Relational) {
        f = ops::sub(&lhs(&f), &rhs(&f));
    }
    match crate::polyhooks::never_periodic(&f, symbol) {
        Some(true) => return None,
        Some(false) => return Some(s::zero()),
        None => {}
    }
    f = simplify(&f);
    if !f.free_symbols().contains(symbol) {
        return Some(s::zero());
    }

    if f.is_a(Tag::TrigonometricFunction) {
        period = catch_kind(ErrorKind::NotImplementedError, || {
            trig_period(&f, Some(symbol))
        });
    }

    if f.is_cls(C::Abs) {
        let mut arg = f.arg(0).clone();
        if matches!(arg.cls(), C::Sec | C::Csc | C::Cos) {
            // all but tan and cot might have a
            // a period that is half as large
            // so recast as sin
            arg = call(C::Sin, vec![arg.arg(0).clone()]);
        }
        period = periodicity(&arg, symbol, false);
        if let Some(p) = &period
            && arg.is_cls(C::Sin)
        {
            // the argument of Abs was a trigonometric other than
            // cot or tan; test to see if the half-period
            // is valid. Abs(arg) has behaviour equivalent to
            // orig_f, so use that for test:
            orig_f = call(C::Abs, vec![arg]);
            match checked(&orig_f, &ops::div(p, &Expr::integer(2))) {
                Ok(p) => return Some(p),
                Err(e) if check => crate::error::reraise(e),
                Err(_) => {}
            }
        }
    }

    let is_exp = |f: &Expr| f.is_cls(C::Exp) || f.is_Pow() && f.arg(0).is_cls(C::Exp1);
    if is_exp(&f) {
        let exponent = if f.is_Pow() { f.arg(1) } else { f.arg(0) };
        f = crate::power::pow(&s::exp1(), &expand::expand_mul(exponent, true));
        let imaginary = im(&f);
        if !py_eq(&imaginary, &s::zero()) {
            let period_real = periodicity(&re(&f), symbol, false);
            let period_imag = periodicity(&imaginary, symbol, false);
            if let (Some(a), Some(b)) = (period_real, period_imag) {
                period = lcim(&[a, b]);
            }
        }
    }

    if f.is_Pow() && !f.arg(0).is_cls(C::Exp1) {
        let (base, expo) = (f.arg(0), f.arg(1));
        let depends = |e: &Expr| has(e, &[Pattern::Expr(symbol.clone())]);
        period = match (depends(base), depends(expo)) {
            (true, false) => periodicity(base, symbol, false),
            (false, true) => periodicity(expo, symbol, false),
            _ => common_period(f.args(), symbol),
        };
    } else if f.is_Mul() {
        let (coeff, g) = f.as_independent(&[Pattern::Expr(symbol.clone())], Some(false));
        period = if g.is_a(Tag::TrigonometricFunction) || !equal_valued(&coeff, &s::one()) {
            periodicity(&g, symbol, false)
        } else {
            common_period(g.args(), symbol)
        };
    } else if f.is_Add() {
        let (k, g) = f.as_independent(&[Pattern::Expr(symbol.clone())], None);
        if !k.is_cls(C::Zero) {
            return periodicity(&g, symbol, false);
        }
        period = common_period(g.args(), symbol);
    } else if f.is_cls(C::Mod) {
        let (a, n) = (f.arg(0), f.arg(1));
        if a == symbol {
            period = Some(n.clone());
        } else if a.is_a(Tag::TrigonometricFunction) {
            period = periodicity(a, symbol, false);
        } else if is_yes(a.is_polynomial(std::slice::from_ref(symbol)))
            // check if 'f' is linear in 'symbol'
            && degree(a, symbol) == 1
            && !n.free_symbols().contains(symbol)
        {
            period = Some(call(C::Abs, vec![ops::div(n, &a.diff(symbol))]));
        }
    } else if f.is_Piecewise() {
        // not handling Piecewise yet as the return type is not favorable
    } else if period.is_none() {
        let g_s = decompogen(&f, symbol);
        if g_s.len() > 1 {
            for start_index in (0..g_s.len()).rev() {
                let g = compogen(&g_s[start_index..], symbol);
                // Fix for issue 12620
                if g != orig_f && g != f {
                    period = periodicity(&g, symbol, false);
                    if period.is_some() {
                        break;
                    }
                }
            }
        }
    }

    period.map(|p| {
        if check {
            or_raise(checked(&orig_f, &p))
        } else {
            p
        }
    })
}

/// `_periodicity(args, symbol)`: the least common period of the `args`.
fn common_period(args: &[Expr], symbol: &Expr) -> Option<Expr> {
    let mut periods = Vec::new();
    for f in args {
        let period = periodicity(f, symbol, false)?;
        if !period.is_cls(C::Zero) {
            periods.push(period);
        }
    }
    if periods.len() > 1 {
        lcim(&periods)
    } else {
        periods.pop()
    }
}

/// `lcim(numbers)`: the least common integral multiple, `None` for
/// incommensurable numbers.
pub fn lcim(numbers: &[Expr]) -> Option<Expr> {
    if numbers.iter().all(|num| is_yes(num.is_irrational())) {
        let factors_num: Vec<(Expr, Expr)> = numbers
            .iter()
            .map(|num| factor(num).as_coeff_Mul(false))
            .collect();
        let Some((_, term)) = factors_num.first() else {
            raise(ErrorKind::IndexError, "list index out of range");
        };
        if factors_num.iter().any(|(_, factor)| factor != term) {
            return None;
        }
        let coeffs: Vec<Expr> = factors_num.iter().map(|(c, _)| c.clone()).collect();
        Some(ops::mul(&lcm_list(&coeffs), term))
    } else if numbers.iter().all(|num| is_yes(num.is_rational())) {
        Some(lcm_list(numbers))
    } else {
        None
    }
}

/// `bool(set)`: only a set with a length (`__len__`) can be false.
fn truthy(set: &Expr) -> bool {
    !set.is_cls(C::EmptySet)
}

/// `is_convex(f, *syms, domain)`.
pub fn is_convex(f: &Expr, syms: &[Expr], domain: &Expr) -> Option<bool> {
    if syms.len() > 1 {
        return hessian(f, syms, &[]).is_positive_semidefinite();
    }
    let Some(var) = syms.first() else {
        raise(ErrorKind::IndexError, "tuple index out of range");
    };
    let singular = singularities(f, var, None);
    if sets::iter::iter(&singular).any(|s| is_in(&s, domain)) {
        return Some(false);
    }
    let second = diff(f, &[var.clone(), Expr::integer(2)]);
    let condition = ops::lt(&second, &s::zero());
    let below = solve_univariate_inequality(&condition, var, false, domain);
    Some(!truthy(&below))
}

/// `stationary_points(f, symbol, domain)`.
pub fn stationary_points(f: &Expr, symbol: &Expr, domain: &Expr) -> Expr {
    if domain.is_cls(C::EmptySet) {
        return s::empty_set();
    }
    let domain = continuous_domain(f, symbol, domain);
    solveset(&f.diff(symbol), Some(symbol), &domain)
}

/// The checks of `maximum` and `minimum`, and the range they look at.
fn range_of(f: &Expr, symbol: &Expr, domain: &Expr, what: &str) -> Expr {
    if !symbol.is_a(Tag::Symbol) {
        raise(
            ErrorKind::ValueError,
            format!("{symbol} is not a valid symbol."),
        );
    }
    if domain.is_cls(C::EmptySet) {
        raise(
            ErrorKind::ValueError,
            format!("{what} value not defined for empty domain."),
        );
    }
    function_range(f, symbol, domain)
}

/// `maximum(f, symbol, domain)`.
pub fn maximum(f: &Expr, symbol: &Expr, domain: &Expr) -> Expr {
    sets::sup(&range_of(f, symbol, domain, "Maximum"))
}

/// `minimum(f, symbol, domain)`.
pub fn minimum(f: &Expr, symbol: &Expr, domain: &Expr) -> Expr {
    sets::inf(&range_of(f, symbol, domain, "Minimum"))
}
