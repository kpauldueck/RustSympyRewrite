//! `sympy.functions.elementary.piecewise`: `ExprCondPair`, `Piecewise`,
//! `piecewise_fold`, `piecewise_exclusive` and their helpers.
//!
//! `piecewise_simplify` is in `piecewise_simplify.rs`, the series methods
//! are in `series`, the integration methods in
//! [`crate::integrals::interval`].

mod series;

use crate::basic::{Pattern, atoms, has};
use crate::compare::ordered;
use crate::ctx;
use crate::error::{ErrorKind, catch, catch_kind, raise, reraise};
use crate::expr::Expr;
use crate::functions::minmax::{max, min};
use crate::functions::{Head, Hints, call};
use crate::generated::{ClassId as C, Tag};
use crate::logic::boolalg::{
    and, distribute_and_over_or, distribute_or_over_and, eq_py_bool, ite, not, or, simplify_logic,
    to_cnf, to_nnf,
};
use crate::matching::{ReplaceOptions, ReplaceQuery, ReplaceValue, replace, replace_where};
use crate::numbers::s;
use crate::ops;
use crate::py::PyDict;
use crate::relational::{canonical, canonical_coeff, negated, weak};

pub use super::piecewise_simplify::{piecewise_simplify, piecewise_simplify_arguments};

const PIECEWISE: Pattern = Pattern::Class(C::Piecewise);

/// `e.has(Piecewise)`.
fn has_piecewise(e: &Expr) -> bool {
    has(e, &[PIECEWISE])
}

/// `e == True`.
fn is_true(e: &Expr) -> bool {
    eq_py_bool(e, true)
}

/// `e == False`.
fn is_false(e: &Expr) -> bool {
    eq_py_bool(e, false)
}

/// `(e, c)` as the Tuple that stands for the Python tuple.
fn pair(e: &Expr, c: &Expr) -> Expr {
    crate::construct::raw(C::Tuple, vec![e.clone(), c.clone()])
}

// ===========================================================================
// ExprCondPair
// ===========================================================================

/// `ExprCondPair(expr, cond)`.
pub fn expr_cond_pair(expr: &Expr, cond: &Expr) -> Expr {
    let new = |c: Expr| crate::construct::raw(C::ExprCondPair, vec![expr.clone(), c]);
    if is_true(cond) {
        return new(s::true_());
    } else if is_false(cond) {
        return new(s::false_());
    }
    let mut cond = cond.clone();
    if has_piecewise(&cond) {
        cond = piecewise_fold(&cond, Some(true));
        if cond.is_cls(C::Piecewise) {
            cond = cond.rewrite("ITE");
        }
    }
    if !cond.is_a(Tag::Boolean) {
        raise(
            ErrorKind::TypeError,
            format!("Second argument must be a Boolean, not `{cond}`"),
        );
    }
    new(cond)
}

/// `ExprCondPair(*args)`: `TypeError` for the wrong number of arguments.
pub fn expr_cond_pair_args(args: &[Expr]) -> Expr {
    let [expr, cond] = args else {
        raise(
            ErrorKind::TypeError,
            format!(
                "ExprCondPair.__new__() takes 3 positional arguments but {} were given",
                args.len() + 1
            ),
        )
    };
    expr_cond_pair(expr, cond)
}

// ===========================================================================
// Piecewise
// ===========================================================================

/// The head of `Piecewise`.
pub struct PiecewiseHead;

impl Head for PiecewiseHead {
    fn class_id(&self) -> C {
        C::Piecewise
    }

    /// `self.func(*[(diff(e, x), c) for e, c in self.args])`.
    fn eval_derivative(&self, e: &Expr, x: &Expr) -> Option<Expr> {
        Some(piecewise(
            e.args()
                .iter()
                .map(|ec| (ec.arg(0).diff(x), ec.arg(1).clone()))
                .collect(),
        ))
    }

    /// `Piecewise.__new__(cls, *args, evaluate=evaluate)`; an argument is an
    /// `ExprCondPair` or a `Tuple` (any object with two `args` will do, as
    /// in SymPy).
    fn new(&self, args: Vec<Expr>, evaluate: Option<bool>) -> Expr {
        piecewise_with(args, evaluate)
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        piecewise_eval(args)
    }

    fn eval_subs(&self, e: &Expr, old: &Expr, new: &Expr) -> Option<Expr> {
        Some(piecewise_subs(e, &|a| crate::basic::_subs(a, old, new)))
    }

    fn eval_evalf(&self, e: &Expr, prec: i64) -> Option<Expr> {
        Some(map_exprs(e, &|x| crate::evalf::evalf_prec(x, prec)))
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        Some(map_exprs(e, &Expr::conjugate))
    }

    fn eval_transpose(&self, e: &Expr) -> Option<Expr> {
        Some(map_exprs(e, &Expr::transpose))
    }

    fn eval_adjoint(&self, e: &Expr) -> Option<Expr> {
        Some(map_exprs(e, &Expr::adjoint))
    }

    fn eval_power(&self, e: &Expr, exp: &Expr) -> Option<Expr> {
        Some(map_exprs(e, &|x| ops::pow(x, exp)))
    }

    crate::series::hooks::series_hooks! {
        nseries = |e, x, n, logx, _| series::nseries(e, x, n, logx);
        leading_term = |e, x, _, _| series::leading_term(e, x);
    }
}

/// `self.func(*[(f(e), c) for e, c in self.args])`.
fn map_exprs(p: &Expr, f: &dyn Fn(&Expr) -> Expr) -> Expr {
    let args = p.args().iter().map(|ec| pair(&f(ec.arg(0)), ec.arg(1)));
    piecewise_with(args.collect(), None)
}

/// `Piecewise(*pairs)` for Python tuples `(expr, cond)`.
pub fn piecewise(pairs: Vec<(Expr, Expr)>) -> Expr {
    piecewise_pairs(pairs, None)
}

/// `Piecewise(*pairs, evaluate=evaluate)`.
fn piecewise_pairs(pairs: Vec<(Expr, Expr)>, evaluate: Option<bool>) -> Expr {
    piecewise_with(pairs.iter().map(|(e, c)| pair(e, c)).collect(), evaluate)
}

/// `Piecewise(*args, evaluate=evaluate)`.
pub fn piecewise_with(args: Vec<Expr>, evaluate: Option<bool>) -> Expr {
    if args.is_empty() {
        raise(
            ErrorKind::TypeError,
            "At least one (expr, cond) pair expected.",
        );
    }
    let mut newargs = Vec::new();
    for ec in &args {
        // ec could be a ExprCondPair or a tuple
        let pair = expr_cond_pair_args(ec.args());
        let cond = pair.arg(1);
        if cond.is_cls(C::BooleanFalse) {
            continue;
        }
        let last = cond.is_cls(C::BooleanTrue);
        newargs.push(pair);
        if last {
            break;
        }
    }
    if evaluate.unwrap_or_else(ctx::evaluate) {
        if let Some(r) = piecewise_eval(&newargs) {
            return r;
        }
    } else if newargs.len() == 1 && is_true(newargs[0].arg(1)) {
        return newargs[0].arg(0).clone();
    }
    crate::construct::raw(C::Piecewise, newargs)
}

/// `Piecewise.eval(*_args)`.
fn piecewise_eval(args: &[Expr]) -> Option<Expr> {
    let Some(first) = args.first() else {
        return Some(s::nan()); // Undefined
    };
    if args.len() == 1 && is_true(first.arg(1)) {
        return Some(first.arg(0).clone());
    }
    let newargs = piecewise_collapse_arguments(args);
    if newargs.is_empty() {
        raise(
            ErrorKind::ValueError,
            "There are no conditions (or none that are not trivially false) to define an \
             expression.",
        );
    }
    // some conditions may have been redundant, or have changed
    (newargs != args).then(|| piecewise_with(newargs, None))
}

/// `_piecewise_collapse_arguments(_args)`.
fn piecewise_collapse_arguments(args: &[Expr]) -> Vec<Expr> {
    let mut newargs: Vec<Expr> = Vec::new(); // the unevaluated conditions
    let mut current_cond: Vec<Expr> = Vec::new(); // the conditions up to a given e, c pair
    for ec in args {
        let mut expr = ec.arg(0).clone();
        let mut cond = replace_where(ec.arg(1), &Expr::is_Relational, &canonical_coeff);
        // Check here if expr is a Piecewise and collapse if one of
        // the conds in expr matches cond. This allows the collapsing
        // of Piecewise((Piecewise((x,x<0)),x<0)) to Piecewise((x,x<0)).
        if expr.is_cls(C::Piecewise) {
            let mut unmatching: Vec<Expr> = Vec::new();
            for ec in expr.clone().args() {
                let (e, c) = (ec.arg(0), ec.arg(1));
                if current_cond.contains(c) {
                    // this would already have triggered
                    continue;
                }
                if *c == cond {
                    if !is_true(c) {
                        // nothing past this condition will ever
                        // trigger and only those args before this
                        // that didn't match a previous condition
                        // could possibly trigger
                        if unmatching.is_empty() {
                            expr = e.clone();
                        } else {
                            unmatching.push(pair(e, c));
                            expr = piecewise_with(std::mem::take(&mut unmatching), None);
                        }
                    }
                    break;
                }
                unmatching.push(pair(e, c));
            }
        }

        // check for condition repeats
        // -- if an And contains a condition that was
        //    already encountered, then the And will be
        //    False: if the previous condition was False
        //    then the And will be False and if the previous
        //    condition is True then then we wouldn't get to
        //    this point. In either case, we can skip this condition.
        if current_cond.contains(&cond)
            || (cond.is_cls(C::And) && cond.args().iter().any(|i| current_cond.contains(i)))
        {
            continue;
        }

        // -- if not(c) is already in current_cond then c is
        //    a redundant condition in an And. This does not
        //    apply to Or, however: (e1, c), (e2, Or(~c, d))
        //    is not (e1, c), (e2, d) because if c and d are
        //    both False this would give no results when the
        //    true answer should be (e2, True)
        if cond.is_cls(C::And) {
            let mut nonredundant = Some(Vec::new());
            for c in cond.args() {
                if c.is_a(Tag::Relational) {
                    if current_cond.contains(&canonical(&negated(c))) {
                        continue;
                    }
                    // if a strict inequality appears after
                    // a non-strict one, then the condition is
                    // redundant
                    if matches!(c.cls(), C::StrictLessThan | C::StrictGreaterThan)
                        && current_cond.contains(&weak(c))
                    {
                        nonredundant = None;
                        break;
                    }
                }
                if let Some(v) = &mut nonredundant {
                    v.push(c.clone());
                }
            }
            cond = match nonredundant {
                Some(v) => and(v),
                None => s::false_(),
            };
        } else if cond.is_a(Tag::Relational) && current_cond.contains(&canonical(&negated(&cond))) {
            cond = s::true_();
        }

        if !current_cond.contains(&cond) {
            current_cond.push(cond.clone());
        }

        // collect successive e,c pairs when exprs or cond match
        if let Some(last) = newargs.last_mut() {
            if *last.arg(0) == expr {
                let mut orcond = or(vec![cond, last.arg(1).clone()]);
                if matches!(orcond.cls(), C::And | C::Or) {
                    orcond = distribute_and_over_or(&orcond);
                }
                *last = expr_cond_pair(&expr, &orcond);
                continue;
            } else if *last.arg(1) == cond {
                continue;
            }
        }
        newargs.push(expr_cond_pair(&expr, &cond));
    }
    newargs
}

/// `Piecewise._eval_subs(old, new)`, with `a._subs(old, new)` given as
/// `sub`: nothing is substituted past a condition that becomes True, or in
/// the expression of one that becomes False.
pub(crate) fn piecewise_subs(p: &Expr, sub: &dyn Fn(&Expr) -> Expr) -> Expr {
    let mut args = p.args().to_vec();
    let mut args_exist = false;
    for ec in args.iter_mut() {
        let mut e = ec.arg(0).clone();
        let c = sub(ec.arg(1));
        if !is_false(&c) {
            args_exist = true;
            e = sub(&e);
        }
        *ec = pair(&e, &c);
        if is_true(&c) {
            break;
        }
    }
    if !args_exist {
        return s::nan();
    }
    piecewise_with(args, None)
}

// ===========================================================================
// Rewriting
// ===========================================================================

/// `Piecewise._eval_rewrite_as_ITE(*args)`.
pub(crate) fn rewrite_ite(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let default = args.iter().any(|ec| is_true(ec.arg(1)));
    let mut byfree: PyDict<Expr, Expr> = PyDict::new();
    let mut end = None;
    'pairs: for (i, ec) in args.iter().enumerate() {
        let (b, c) = (ec.arg(0), ec.arg(1));
        if !b.is_a(Tag::Boolean) && !is_true(b) {
            raise(
                ErrorKind::TypeError,
                format!("Expecting Boolean or bool but got `{b}`"),
            );
        }
        if is_true(c) {
            end = Some(i);
            break;
        }
        // loop over independent conditions for this b
        let parts = if c.is_cls(C::Or) {
            c.args().to_vec()
        } else {
            vec![c.clone()]
        };
        for c in &parts {
            // (which symbol `free.pop()` takes matters only when there are
            // more, and then as_set raises)
            let free = c.free_symbols();
            let Some(x) = free.first() else {
                raise(ErrorKind::KeyError, "pop from an empty set")
            };
            let known = byfree.get(x).cloned().unwrap_or_else(s::empty_set);
            let new = crate::error::catch_kind(ErrorKind::NotImplementedError, || {
                crate::sets::union(vec![known.clone(), crate::sets::as_set::as_set(c)])
            });
            if new.is_none() && !default {
                raise(
                    ErrorKind::NotImplementedError,
                    "A method to determine whether a multivariate conditional is consistent \
                     with a complete coverage of all variables has not been implemented so the \
                     rewrite is being stopped.",
                );
            }
            let new = new.unwrap_or(known);
            // collapse the ith condition to True and break
            let all = new.is_cls(C::UniversalSet) || new == crate::sets::reals();
            byfree.insert(x.clone(), new);
            if all {
                end = Some(i);
                break 'pairs;
            }
        }
    }
    if args.is_empty() {
        // the loop variable `c` is read after the loop
        raise(
            ErrorKind::UnboundLocalError,
            "cannot access local variable 'c' where it is not associated with a value",
        );
    }
    let Some(end) = end else {
        raise(
            ErrorKind::ValueError,
            "Conditions must cover all reals or a final default condition `(foo, True)` must be \
             given.",
        )
    };
    let mut last = args[end].arg(0).clone(); // ignore all past ith arg
    for ec in args[..end].iter().rev() {
        last = ite(vec![ec.arg(1).clone(), ec.arg(0).clone(), last], true);
    }
    Some(crate::logic::simplify::canonical_relationals(&last))
}

/// `Piecewise._eval_rewrite_as_KroneckerDelta(*args)`.
pub(crate) fn rewrite_kronecker_delta(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let one = s::one();
    let has_rule = |c: C| matches!(c, C::And | C::Or | C::Not | C::Equality | C::Unequality);
    // None: UnrecognizedCondition
    fn rewrite(cond: &Expr) -> Option<Expr> {
        let one = s::one();
        let delta = || call(C::KroneckerDelta, cond.args().to_vec());
        let product = |negate: bool| -> Option<Expr> {
            let mut factors = Vec::new();
            for c in cond.args() {
                let k = rewrite(c)?;
                factors.push(if negate { ops::sub(&s::one(), &k) } else { k });
            }
            Some(crate::mul::mul(factors))
        };
        Some(match cond.cls() {
            C::Equality => delta(),
            C::Unequality => ops::sub(&one, &delta()),
            C::And => product(false)?,
            C::Or => ops::sub(&one, &product(true)?),
            C::Not => product(true)?,
            _ => return None,
        })
    }
    let mut conditions = Vec::new();
    let mut true_value: Option<&Expr> = None;
    for ec in args {
        let (value, cond) = (ec.arg(0), ec.arg(1));
        if has_rule(cond.cls()) {
            conditions.push((value, cond));
        } else if cond.is_cls(C::BooleanTrue) {
            true_value.get_or_insert(value);
        } else {
            return None;
        }
    }
    let mut result = true_value?.clone();
    for (value, cond) in conditions.into_iter().rev() {
        let k = rewrite(cond)?;
        // k * value + (1 - k) * result
        result = ops::add(
            &ops::mul(&k, value),
            &ops::mul(&ops::sub(&one, &k), &result),
        );
    }
    Some(result)
}

// ===========================================================================
// piecewise_fold
// ===========================================================================

/// `piecewise_fold(expr, evaluate=evaluate)`: `expr` as a Piecewise of
/// expressions without any. `Some(false)` leaves the Piecewise unevaluated;
/// `None` only drops repeated conditions.
pub fn piecewise_fold(expr: &Expr, evaluate: Option<bool>) -> Expr {
    if !has_piecewise(expr) {
        return expr.clone();
    }
    let fold = |e: &Expr| piecewise_fold(e, Some(true));

    let mut new_args: Vec<(Expr, Expr)> = Vec::new();
    if matches!(expr.cls(), C::ExprCondPair | C::Piecewise) {
        for ec in expr.args() {
            if !ec.is_cls(C::ExprCondPair) {
                // an ExprCondPair's args do not unpack into pairs
                raise(ErrorKind::TypeError, "cannot unpack non-iterable object");
            }
            let mut e = ec.arg(0).clone();
            if !e.is_cls(C::Piecewise) {
                e = fold(&e);
            }
            // we don't keep Piecewise in condition because
            // it has to be checked to see that it's complete
            // and we convert it to ITE at that time
            let mut c = ec.arg(1).clone();
            if has_piecewise(&c) {
                raise(ErrorKind::AssertionError, "");
            }
            if c.is_cls(C::ITE) {
                c = simplify_logic(&to_nnf_method(&c), Some("cnf"), true, false);
            }
            if e.is_cls(C::Piecewise) {
                for eci in e.args() {
                    new_args.push((fold(eci.arg(0)), and(vec![eci.arg(1).clone(), c.clone()])));
                }
            } else {
                new_args.push((e, c));
            }
        }
    } else {
        let args = group_piecewise_args(expr);
        // fold
        let folded: Vec<Expr> = args.iter().map(fold).collect();
        // (e, c) for each element of the product
        let mut product: Vec<(Vec<Expr>, Vec<Expr>)> = vec![(vec![], vec![])];
        for i in &folded {
            let choices: Vec<(Expr, Expr)> = if i.is_cls(C::Piecewise) {
                let pairs = i.args().iter();
                pairs
                    .map(|ec| (ec.arg(0).clone(), ec.arg(1).clone()))
                    .collect()
            } else {
                vec![(i.clone(), s::true_())]
            };
            let mut next = Vec::with_capacity(product.len() * choices.len());
            for (es, cs) in &product {
                for (e, c) in &choices {
                    let (mut es, mut cs) = (es.clone(), cs.clone());
                    es.push(e.clone());
                    cs.push(c.clone());
                    next.push((es, cs));
                }
            }
            product = next;
        }
        for (es, cs) in product {
            new_args.push((expr.func(es), and(cs)));
        }
    }

    if evaluate.is_none() {
        // don't return duplicate conditions, otherwise don't evaluate
        let mut d: PyDict<Expr, Expr> = PyDict::new();
        for (e, c) in new_args.into_iter().rev() {
            d.insert(c, e);
        }
        new_args = d.into_iter().map(|(c, e)| (e, c)).collect();
        new_args.reverse();
    }
    let rv = piecewise_pairs(new_args, Some(evaluate == Some(true)));
    if evaluate.is_none() && rv.args().len() == 1 {
        if !rv.arg(0).is_cls(C::ExprCondPair) {
            raise(
                ErrorKind::AttributeError,
                format!(
                    "'{}' object has no attribute 'cond'",
                    rv.arg(0).class_name()
                ),
            );
        }
        if is_true(rv.arg(0).arg(1)) {
            return rv.arg(0).arg(0).clone();
        }
    }
    let nested = atoms(&rv, &[PIECEWISE])
        .iter()
        .any(|p| p.args().iter().any(|ec| has_piecewise(ec.arg(0))));
    if nested {
        return fold(&rv);
    }
    rv
}

/// `c.to_nnf()` for an ITE: the method, which does not ask `is_nnf` first
/// (an ITE never is).
fn to_nnf_method(c: &Expr) -> Expr {
    to_nnf(c, true)
}

/// The args of `expr` that `piecewise_fold` combines: for a sum or a
/// commutative product, the Piecewise args with the same conditions are
/// collected into one first,
/// `Piecewise((f(e11, e21), c1), (f(e12, e22), c2), (f(A, B), True))`.
fn group_piecewise_args(expr: &Expr) -> Vec<Expr> {
    if !(expr.is_Add() || expr.is_Mul() && expr.is_commutative() == Some(true)) {
        return expr.args().to_vec();
    }
    let (p, mut args): (Vec<Expr>, Vec<Expr>) =
        expr.args().iter().cloned().partition(Expr::is_Piecewise);
    // keyed by the tuple of conditions
    let mut pc: PyDict<Expr, Vec<Expr>> = PyDict::new();
    for i in p {
        let conds = i.args().iter().map(|ec| ec.arg(1).clone()).collect();
        pc.setdefault_with(crate::construct::raw(C::Tuple, conds), Vec::new)
            .push(i);
    }
    for c in ordered(pc.keys().cloned().collect()) {
        let group = pc.get(&c).expect("a key of the dict");
        if group.len() == 1 {
            args.push(group[0].clone());
            continue;
        }
        // (every Piecewise of the group has the conditions `c`, so their
        // common prefix is all of them and nothing remains)
        let collected = c
            .args()
            .iter()
            .enumerate()
            .map(|(i, cond)| {
                let exprs = group.iter().map(|p| p.arg(i).arg(0).clone()).collect();
                (expr.func(exprs), cond.clone())
            })
            .collect();
        args.push(piecewise_pairs(collected, Some(false)));
    }
    args
}

// ===========================================================================
// piecewise_exclusive
// ===========================================================================

/// `piecewise_exclusive(expr, skip_nan=skip_nan, deep=deep)`: the
/// Piecewise in `expr` with conditions of which only one holds at a time.
pub fn piecewise_exclusive(expr: &Expr, skip_nan: bool, deep: bool) -> Expr {
    let make_exclusive = |pwargs: &[Expr]| -> Expr {
        let simplify = crate::logic::simplify::simplify;
        let Some((last, init)) = pwargs.split_last() else {
            raise(ErrorKind::IndexError, "tuple index out of range")
        };
        let mut cumcond = s::false_();
        let mut newargs = Vec::new();
        // Handle the first n-1 cases
        for ec in init {
            let (expr_i, cond_i) = (ec.arg(0), ec.arg(1));
            let cancond = simplify(&and(vec![cond_i.clone(), not(&cumcond)]));
            cumcond = simplify(&or(vec![cond_i.clone(), cumcond]));
            newargs.push((expr_i.clone(), cancond));
        }
        // For the nth case defer simplification of cumcond
        let (expr_n, cond_n) = (last.arg(0), last.arg(1));
        let cancond_n = simplify(&and(vec![cond_n.clone(), not(&cumcond)]));
        newargs.push((expr_n.clone(), cancond_n));
        if !skip_nan {
            let cumcond = simplify(&or(vec![cond_n.clone(), cumcond]));
            if !cumcond.is_cls(C::BooleanTrue) {
                newargs.push((s::nan(), simplify(&not(&cumcond))));
            }
        }
        piecewise_pairs(newargs, Some(false))
    };
    if deep {
        let value = |args: &[Expr]| Some(make_exclusive(args));
        replace(
            expr,
            &ReplaceQuery::Type(PIECEWISE),
            &ReplaceValue::Args(&value),
            ReplaceOptions::default(),
        )
        .0
    } else if expr.is_cls(C::Piecewise) {
        make_exclusive(expr.args())
    } else {
        expr.clone()
    }
}

// ===========================================================================
// Intervals
// ===========================================================================

/// `_clip(A, B, k)`: the interval `b` as the parts `a` covers (keyed to
/// `k`) and those it does not (keyed to -1).
pub fn clip(a: (&Expr, &Expr), b: (&Expr, &Expr), k: i64) -> Vec<(Expr, Expr, i64)> {
    let (c, d) = a;
    let (a, b) = b;
    let inside = |v: &Expr| min(vec![max(vec![v.clone(), a.clone()]), b.clone()]);
    let (c, d) = (inside(c), inside(d));
    let a = min(vec![a.clone(), b.clone()]);
    let mut p: Vec<(Expr, Expr, i64)> = Vec::new();
    if a != c {
        p.push((a, c.clone(), -1));
    }
    if c != d {
        p.push((c.clone(), d.clone(), k));
    }
    if *b != d {
        match p.last_mut() {
            Some(last) if d == c && last.2 == -1 => last.1 = b.clone(),
            _ => p.push((d, b.clone(), -1)),
        }
    }
    p
}

/// `(a, b, e, i)`: the bounds between which the expression `e` of argument
/// `i` holds.
pub type PieceInterval = (Expr, Expr, Expr, usize);

/// `self._intervals(sym, err_on_Eq)`: the intervals of `sym` in which each
/// argument of the Piecewise applies, or `None` where SymPy returns a
/// message (`ok` is False).
pub fn intervals(p: &Expr, sym: &Expr, err_on_eq: bool) -> Option<Vec<PieceInterval>> {
    // make self canonical wrt Relationals
    let keys = p.atoms_where(|e| e.is_a(Tag::Relational));
    // (a condition not involving sym gives up, whichever order they come in)
    if keys.iter().any(|r| !r.free_symbols().contains(sym)) {
        return None;
    }
    // (raises a TypeError for a symbol that is not real: only where asked)
    let all_finite = || {
        and(vec![
            ops::lt(&s::negative_infinity(), sym),
            ops::lt(sym, &s::infinity()),
        ])
    };
    let mut reps: PyDict<Expr, Expr> = PyDict::new();
    for r in keys {
        let solved = catch_kind(ErrorKind::NotImplementedError, || {
            crate::solver_calls::solve_inequality(&r, sym, false)
        });
        let mut rv = solved?;
        if rv.is_a(Tag::Relational) && (rv.arg(0) != sym || rv.arg(1).free_symbols().contains(sym))
        {
            return None; // Unable to solve relational
        }
        match rv.cls() {
            // this equality has been affirmed to have the form
            // Eq(sym, rhs) where rhs is sym-free; it represents
            // a zero-width interval which will be ignored
            // whether it is an isolated condition or contained
            // within an And or an Or
            C::Equality => rv = s::false_(),
            C::Unequality => {
                let rhs = rv.arg(1).clone();
                rv = match catch(|| or(vec![ops::lt(sym, &rhs), ops::gt(sym, &rhs)])) {
                    Ok(v) => v,
                    // e.g. x != I ==> all real x satisfy
                    Err(e) if e.kind.is_subclass_of(ErrorKind::TypeError) => s::true_(),
                    Err(e) => reraise(e),
                };
            }
            C::And if rv == all_finite() => rv = s::true_(),
            _ => {}
        }
        reps.insert(r, rv);
    }
    // process args individually so if any evaluate, their position
    // in the original Piecewise will be known

    // precondition args
    let mut expr_cond: Vec<(usize, Expr, Expr)> = Vec::new();
    let mut default: Option<(Expr, usize)> = None;
    for (i, ec) in p.args().iter().enumerate() {
        let ec = ec.xreplace(&reps);
        let (expr, cond) = (ec.arg(0).clone(), ec.arg(1));
        match cond.cls() {
            C::BooleanFalse => continue,
            C::BooleanTrue => {
                default = Some((expr, i));
                break;
            }
            C::Equality => {
                // unanticipated condition, but it is here in case a
                // replacement caused an Eq to appear
                if err_on_eq {
                    return None;
                }
                continue; // zero width interval
            }
            _ => {}
        }
        let mut cond = to_cnf(cond, false, false);
        if cond.is_cls(C::And) {
            cond = distribute_or_over_and(&cond);
        }
        if cond.is_cls(C::Or) {
            for o in cond.args() {
                if !o.is_cls(C::Equality) {
                    expr_cond.push((i, expr.clone(), o.clone()));
                }
            }
        } else if !cond.is_cls(C::BooleanFalse) {
            expr_cond.push((i, expr, cond));
        }
    }

    // determine intervals represented by conditions
    let is_lower = |r: &Expr| crate::relational::gts(r) == *sym;
    let is_upper = |r: &Expr| crate::relational::lts(r) == *sym;
    let (oo, noo) = (s::infinity(), s::negative_infinity());
    let mut int_expr: Vec<PieceInterval> = Vec::new();
    let mut n = 0;
    // (the loop appends to the list it runs over)
    while n < expr_cond.len() {
        let (iarg, expr, cond) = expr_cond[n].clone();
        n += 1;
        let (lower, mut upper);
        if cond.is_cls(C::And) {
            let mut lo = noo.clone();
            let mut up = oo.clone();
            let mut exclude = Vec::new();
            for cond2 in cond.args() {
                if !cond2.is_a(Tag::Relational) {
                    return None; // expecting only Relationals
                }
                if cond2.is_cls(C::Equality) {
                    lo = up.clone(); // ignore
                    if err_on_eq {
                        return None;
                    }
                    break;
                } else if cond2.is_cls(C::Unequality) {
                    let (l, r) = (cond2.arg(0), cond2.arg(1));
                    if l == sym {
                        exclude.push(r.clone());
                    } else if r == sym {
                        exclude.push(l.clone());
                    } else {
                        return None;
                    }
                } else if is_upper(cond2) {
                    up = min(vec![crate::relational::gts(cond2), up]);
                } else if is_lower(cond2) {
                    lo = max(vec![crate::relational::lts(cond2), lo]);
                } else {
                    return None; // should never get here
                }
            }
            if !exclude.is_empty() {
                // (lower, e1), (e1, e2), ..., (en, upper)
                let mut bounds = vec![lo.clone()];
                for e in ordered(exclude) {
                    // `e < lower == True or e > upper == True`, chained
                    // comparisons whose second half compares the bound
                    // itself with True
                    if ops::lt(&e, &lo).truthy() && is_true(&lo)
                        || ops::gt(&e, &up).truthy() && is_true(&up)
                    {
                        continue;
                    }
                    bounds.push(e);
                }
                if bounds.len() == 1 {
                    // newcond[-1] of an empty list
                    raise(ErrorKind::IndexError, "list index out of range");
                }
                bounds.push(up);
                for w in bounds.windows(2) {
                    let c = and(vec![ops::lt(&w[0], sym), ops::lt(sym, &w[1])]);
                    expr_cond.push((iarg, expr.clone(), c));
                }
                continue;
            }
            (lower, upper) = (lo, up);
        } else if cond.is_a(Tag::Relational) && !cond.is_cls(C::Unequality) {
            // part 1: initialize with givens; expand the side that can be
            if is_upper(&cond) {
                (lower, upper) = (noo.clone(), crate::relational::gts(&cond));
            } else if is_lower(&cond) {
                (lower, upper) = (crate::relational::lts(&cond), oo.clone());
            } else {
                return None;
            }
        } else {
            return None; // unrecognized condition
        }

        upper = max(vec![lower.clone(), upper]);
        if err_on_eq && lower == upper {
            return None;
        }
        if !ops::ge(&lower, &upper).is_cls(C::BooleanTrue) {
            int_expr.push((lower, upper, expr, iarg));
        }
    }
    if let Some((expr, i)) = default {
        int_expr.push((noo, oo, expr, i));
    }
    // list(uniq(int_expr))
    let mut out: Vec<PieceInterval> = Vec::new();
    for x in int_expr {
        if !out.contains(&x) {
            out.push(x);
        }
    }
    Some(out)
}

/// `self.as_expr_set_pairs(domain)` (`domain` defaults to the reals).
pub fn as_expr_set_pairs(p: &Expr, domain: Option<&Expr>) -> Vec<(Expr, Expr)> {
    let mut u = domain.cloned().unwrap_or_else(crate::sets::reals);
    let complex = crate::sets::is_subset(&u, &crate::sets::reals()) != Some(true);
    let mut exp_sets = Vec::new();
    let mut cond_free: Vec<Expr> = Vec::new();
    for ec in p.args() {
        let (expr, cond) = (ec.arg(0), ec.arg(1));
        for x in cond.free_symbols() {
            if !cond_free.contains(&x) {
                cond_free.push(x);
            }
        }
        if cond_free.len() > 1 {
            raise(
                ErrorKind::NotImplementedError,
                "multivariate conditions are not handled.",
            );
        }
        if complex
            && crate::basic::atoms(cond, &[Pattern::Tag(Tag::Relational)])
                .iter()
                .any(|i| !matches!(i.cls(), C::Equality | C::Unequality))
        {
            raise(
                ErrorKind::ValueError,
                "Inequalities in the complex domain are not supported. Try the real domain by \
                 setting domain=S.Reals",
            );
        }
        let cond_int =
            crate::sets::intersection(vec![u.clone(), crate::sets::as_set::as_set(cond)]);
        u = crate::sets::complement(&u, &cond_int);
        if !cond_int.is_cls(C::EmptySet) {
            exp_sets.push((expr.clone(), cond_int));
        }
    }
    exp_sets
}
