//! Pattern matching: `Basic.match`, every `matches` method of the core
//! classes, and `Basic.replace`, `find` and `count`.
//!
//! Ported from `Basic.matches`/`match`/`replace`/`find`/`count` and
//! `Atom.matches` (`core/basic.py`), `AssocOp._matches_commutative`
//! (`core/operations.py`), `Wild.matches` (`core/symbol.py`), `Add.matches`
//! and `Add._combine_inverse` (`core/add.py`), `Mul.matches`, its
//! `_matches_*` helpers and `Mul._combine_inverse` (`core/mul.py`),
//! `Pow.matches` (`core/power.py`) and `WildFunction.matches`
//! (`core/function.py`, in [`crate::functions::application`]).
//!
//! A match is a [`Repl`], the dict SymPy returns, in SymPy's insertion
//! order. SymPy passes one `repl_dict` around without mutating it (every
//! method that adds to it copies it first), so sharing never shows and the
//! ports pass it by reference.
//!
//! # Results that depend on the hash seed
//!
//! `AssocOp._matches_commutative` calls `collect(expr, free)` with a *set*
//! of symbols, and `collect` is greedy in the order it is given them. With
//! two or more symbols, SymPy's answer can therefore change with
//! `PYTHONHASHSEED`. The port follows the match for every order; when they
//! all agree that is the answer, and when they don't it raises
//! `NotPortedYet`, because SymPy has no single answer to copy. (The orders
//! are compared at the innermost match they affect, so in rare cases this
//! refuses a match whose outermost answer would have been the same.)

use std::sync::Arc;

use rsympy_num::Int;

use crate::basic::{Pattern, SubsArgs, atoms, has, subs, xreplace};
use crate::compare::{ordered, py_sort_by};
use crate::error::{ErrorKind, catch_kind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::application::{FunctionClass, wild_function_matches};
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::ops;
use crate::py::PyDict;
use crate::simptools::{coeff_isneg, collect, count_ops};
use crate::traversal::{Keys, preorder_traversal};

/// What a match returns: `{wild: expression}`.
pub type Repl = PyDict<Expr, Expr>;
/// The keyword arguments `replace` calls a value with: wild names (without
/// the trailing underscore) and what they matched.
pub type Kwargs = PyDict<Arc<str>, Expr>;

// ---------------------------------------------------------------------------
// match and the dispatch of matches

#[doc(hidden)]
impl Expr {
    /// `self.match(pattern)`: the replacements that turn `pattern` into
    /// `self`, or `None`.
    pub fn match_(&self, pattern: &Expr) -> Option<Repl> {
        self.match_with(pattern, false)
    }

    /// `self.match(pattern, old=old)`: with `old`, the pattern is
    /// essentially solved for its wilds, even when that makes the values
    /// more complicated than `self`.
    pub fn match_with(&self, pattern: &Expr, old: bool) -> Option<Repl> {
        crate::memo::matched(pattern, self, old, || matches(pattern, self, None, old))
    }

    /// `self.matches(expr)`: `expr.match(self)`.
    pub fn matches(&self, expr: &Expr) -> Option<Repl> {
        matches(self, expr, None, false)
    }

    /// `self.replace(query, value)`: see [`replace`].
    pub fn replace(&self, query: &ReplaceQuery<'_>, value: &ReplaceValue<'_>) -> Expr {
        replace(self, query, value, ReplaceOptions::default()).0
    }

    /// `self.find(query)`: see [`find`].
    pub fn find(&self, query: &ReplaceQuery<'_>) -> Vec<Expr> {
        find(self, query)
    }

    /// `self.count(query)`: see [`count`].
    pub fn count(&self, query: &ReplaceQuery<'_>) -> usize {
        count(self, query)
    }
}

/// `pattern.matches(expr, repl_dict, old)`, dispatched on the pattern's
/// class.
pub fn matches(pattern: &Expr, expr: &Expr, repl_dict: Option<&Repl>, old: bool) -> Option<Repl> {
    match pattern.cls() {
        C::Wild => wild_matches(pattern, expr, repl_dict),
        C::WildFunction => wild_function_matches(pattern, expr, repl_dict),
        C::Add => matches_commutative(pattern, expr, repl_dict, old),
        C::Mul => mul_matches(pattern, expr, repl_dict, old),
        C::Pow => pow_matches(pattern, expr, repl_dict),
        C::Tensor | C::WildTensor | C::WildTensorIndex | C::TensMul | C::TensAdd => {
            crate::tensor::wild::matches(pattern, expr, repl_dict, old)
        }
        C::MatAdd | C::MatMul => {
            // (Add.matches and Mul.matches take the parts of a matrix
            // expression for those of a scalar one)
            not_ported("matching a sum or product of matrices")
        }
        _ if pattern.is_a(Tag::Atom) => {
            // Atom.matches
            (pattern == expr).then(|| copy(repl_dict))
        }
        _ => basic_matches(pattern, expr, repl_dict, old),
    }
}

/// `{} if repl_dict is None else repl_dict.copy()`.
fn copy(repl_dict: Option<&Repl>) -> Repl {
    repl_dict.cloned().unwrap_or_default()
}

/// `Basic.matches(self, expr, repl_dict, old)`: the same class, and args
/// that match one by one.
pub fn basic_matches(
    this: &Expr,
    expr: &Expr,
    repl_dict: Option<&Repl>,
    old: bool,
) -> Option<Repl> {
    if !Pattern::type_of(this).isinstance(expr) {
        return None;
    }
    let mut d = copy(repl_dict);
    if this == expr {
        return Some(d);
    }
    if this.args().len() != expr.args().len() {
        return None;
    }
    for (arg, other_arg) in this.args().iter().zip(expr.args()) {
        if arg == other_arg {
            continue;
        }
        d = if arg.is_Relational() {
            // except TypeError: d = None
            catch_kind(ErrorKind::TypeError, || {
                matches(&xreplace(arg, &d), other_arg, Some(&d), old)
            })
            .flatten()?
        } else {
            matches(&xreplace(arg, &d), other_arg, Some(&d), old)?
        };
    }
    Some(d)
}

/// `Wild.matches(self, expr, repl_dict)`.
fn wild_matches(this: &Expr, expr: &Expr, repl_dict: Option<&Repl>) -> Option<Repl> {
    if let Some(w) = this.wild_data() {
        if w.exclude.iter().any(|x| has(expr, std::slice::from_ref(x))) {
            return None;
        }
        if !w.properties.iter().all(|f| f.call(expr)) {
            return None;
        }
    }
    let mut d = copy(repl_dict);
    d.insert(this.clone(), expr.clone());
    Some(d)
}

/// `Pow.matches(self, expr, repl_dict)`.
fn pow_matches(this: &Expr, expr: &Expr, repl_dict: Option<&Repl>) -> Option<Repl> {
    let repl_dict = copy(repl_dict);
    let (base, exp) = (this.arg(0), this.arg(1));

    // special case, pattern = 1 and expr.exp can match to 0
    if expr.is_cls(C::One) {
        let d = matches(exp, &s::zero(), Some(&repl_dict), false);
        if d.is_some() {
            return d;
        }
    }

    // make sure the expression to be matched is an Expr
    if !expr.is_a(Tag::Expr) {
        return None;
    }

    let (b, e) = expr.as_base_exp();

    // special case number
    let (sb, se) = this.as_base_exp();
    if sb.is_Symbol() && se.is_Integer() && expr.truthy() {
        if e.is_rational() == Some(true) {
            let x = ops::pow(&b, &ops::div(&e, &se));
            return matches(&sb, &x, Some(&repl_dict), false);
        }
        let x = ops::pow(expr, &ops::reflected::div(&s::one(), &se));
        return matches(&sb, &x, Some(&repl_dict), false);
    }

    let d = matches(base, &b, Some(&repl_dict), false)?;
    match matches(&xreplace(exp, &d), &e, Some(&d), false) {
        None => basic_matches(this, expr, Some(&repl_dict), false),
        d => d,
    }
}

// ---------------------------------------------------------------------------
// Add and Mul

/// `self._matches_simple(expr, repl_dict)`.
fn matches_simple(this: &Expr, expr: &Expr, repl_dict: &Repl) -> Option<Repl> {
    if this.is_Add() {
        // handle (w+3).matches('x+5') -> {w: x+2}
        let (coeff, terms) = this.as_coeff_add();
        if let [term] = terms.as_slice() {
            return matches(term, &ops::sub(expr, &coeff), Some(repl_dict), false);
        }
    } else {
        // handle (w*3).matches('x*5') -> {w: x*5/3}
        let (coeff, terms) = this.as_coeff_Mul(false);
        let terms = terms.mul_args();
        if let [term] = terms.as_slice() {
            let newexpr = mul_combine_inverse(expr, &coeff);
            return matches(term, &newexpr, Some(repl_dict), false);
        }
    }
    None
}

/// `self._combine_inverse(lhs, rhs)` for an Add or a Mul.
fn combine_inverse(this: &Expr, lhs: &Expr, rhs: &Expr) -> Expr {
    if this.is_Add() {
        add_combine_inverse(lhs, rhs)
    } else {
        mul_combine_inverse(lhs, rhs)
    }
}

/// `sorted(args, key=lambda x: x.args[0] if x.is_Mul and x.args[0].is_Number
/// else 0)`: Muls by their leading Number, everything else as 0.
fn sort_by_leading_number(args: Vec<Expr>) -> Vec<Expr> {
    let mut keyed: Vec<(Expr, Expr)> = args
        .into_iter()
        .map(|x| {
            let key = if x.is_Mul() && x.arg(0).is_Number() {
                x.arg(0).clone()
            } else {
                s::zero()
            };
            (key, x)
        })
        .collect();
    py_sort_by(&mut keyed, |a, b| ops::lt(&a.0, &b.0).truthy());
    keyed.into_iter().map(|(_, x)| x).collect()
}

/// `AssocOp._matches_commutative(self, expr, repl_dict, old)`: matches an
/// Add or Mul pattern. (Most of the calls it makes to `matches` do not pass
/// `old` on.)
pub fn matches_commutative(
    this: &Expr,
    expr: &Expr,
    repl_dict: Option<&Repl>,
    old: bool,
) -> Option<Repl> {
    // make sure expr is Expr if pattern is Expr
    if !expr.is_a(Tag::Expr) {
        return None;
    }
    let repl_dict = copy(repl_dict);

    // handle simple patterns
    if this == expr {
        return Some(repl_dict);
    }

    let d = matches_simple(this, expr, &repl_dict);
    if d.is_some() {
        return d;
    }

    // eliminate exact part from pattern: (2+a+w1+w2).matches(expr) -> (w1+w2).matches(expr-a-2)
    let wild = |e: &Expr| e.has_cls(C::Wild) || e.has_cls(C::WildFunction);
    let also_there = wild(expr);
    let (mut wild_part, exact_part): (Vec<Expr>, Vec<Expr>) = this
        .args()
        .iter()
        .cloned()
        .partition(|p| wild(p) && !(also_there && expr.has(p)));
    if exact_part.is_empty() {
        wild_part = ordered(wild_part);
        if this.is_Add() {
            // in addition to normal ordered keys, impose
            // sorting on Muls with leading Number to put
            // them in order
            wild_part = sort_by_leading_number(wild_part);
        }
    } else {
        let exact = crate::add::assoc_new_rawargs(this, exact_part);
        let free = expr.free_symbols();
        if !free.is_empty() && exact.free_symbols().iter().any(|x| !free.contains(x)) {
            // there are symbols in the exact part that are not
            // in the expr; but if there are no free symbols, let
            // the matching continue
            return None;
        }
        let newexpr = combine_inverse(this, expr, &exact);
        if !old && (expr.is_Add() || expr.is_Mul()) {
            let mut check = newexpr.clone();
            if coeff_isneg(&check) {
                check = ops::neg(&check);
            }
            if count_ops(&check) > count_ops(expr) {
                return None;
            }
        }
        let newpattern = crate::add::assoc_new_rawargs(this, wild_part);
        return matches(&newpattern, &newexpr, Some(&repl_dict), false);
    }

    // now to real work ;)
    match_wild_part(this, &wild_part, expr.clone(), &repl_dict, 0, Vec::new())
}

/// The `while expr not in saw` loop of `AssocOp._matches_commutative`,
/// from any of its iterations.
fn match_wild_part(
    this: &Expr,
    wild_part: &[Expr],
    mut expr: Expr,
    repl_dict: &Repl,
    mut i: usize,
    mut saw: Vec<Expr>,
) -> Option<Repl> {
    while !saw.contains(&expr) {
        saw.push(expr.clone());
        let mut args = if expr.cls() == this.cls() {
            ordered(expr.args().to_vec())
        } else {
            vec![expr.clone()]
        };
        if this.is_Add() && expr.is_Add() {
            // in addition to normal ordered keys, impose
            // sorting on Muls with leading Number to put
            // them in order
            args = sort_by_leading_number(args);
        }
        let identity = if this.is_Add() { s::zero() } else { s::one() };
        let expr_list = std::iter::once(identity).chain(args);
        let expr_list: Vec<Expr> = expr_list.collect();
        for last_op in expr_list.iter().rev() {
            for w in wild_part.iter().rev() {
                if let Some(d1) = matches(w, last_op, Some(repl_dict), false) {
                    let d2 = matches(&xreplace(this, &d1), &expr, Some(&d1), false);
                    if d2.is_some() {
                        return d2;
                    }
                }
            }
        }

        if i == 0 {
            if this.is_Mul() {
                // make e**i look like Mul
                if expr.is_Pow() && expr.arg(1).is_Integer() {
                    let (b, e) = (expr.arg(0), expr.arg(1));
                    let one = s::one();
                    let pair = if e.p() > Int::ZERO {
                        vec![b.clone(), ops::pow(b, &ops::sub(e, &one))]
                    } else {
                        vec![
                            ops::reflected::div(&one, b),
                            ops::pow(b, &ops::add(e, &one)),
                        ]
                    };
                    expr = crate::mul::mul_with(pair, false);
                    i += 1;
                    continue;
                }
            } else {
                // make i*e look like Add
                let (c, e) = expr.as_coeff_Mul(false);
                let one = s::one();
                if ops::gt(&ops::abs(&c), &one).truthy() {
                    let pair = if ops::gt(&c, &s::zero()).truthy() {
                        vec![e.clone(), ops::mul(&ops::sub(&c, &one), &e)]
                    } else {
                        vec![ops::neg(&e), ops::mul(&ops::add(&c, &one), &e)]
                    };
                    expr = crate::add::add_with(pair, false);
                    i += 1;
                    continue;
                }

                // try collection on non-Wild symbols
                let mut results = collect_on_free(&expr, wild_part);
                if results.len() == 1 {
                    let new = results.pop().expect("one result");
                    if new != expr {
                        expr = new;
                        continue;
                    }
                } else {
                    // the order of a set of symbols changes the collected
                    // expression: only an answer common to every order is
                    // SymPy's answer whatever the hash seed
                    let mut outcomes = results.into_iter().map(|new| {
                        if new == expr {
                            None
                        } else {
                            match_wild_part(this, wild_part, new, repl_dict, i, saw.clone())
                        }
                    });
                    let first = outcomes.next().expect("two or more results");
                    if outcomes.any(|o| !same_repl(&o, &first)) {
                        not_ported(
                            "AssocOp._matches_commutative: collect over a set of symbols \
                             (SymPy's answer depends on the hash seed)",
                        );
                    }
                    return first;
                }
            }
        }

        break; // if we didn't continue, there is nothing more to do
    }

    None
}

/// Whether two matches are the same dict in the same order.
fn same_repl(a: &Option<Repl>, b: &Option<Repl>) -> bool {
    match (a, b) {
        (None, None) => true,
        (Some(a), Some(b)) => a.iter().eq(b.iter()),
        _ => false,
    }
}

/// The collection step of `AssocOp._matches_commutative`:
///
/// ```python
/// did = set()
/// for w in reversed(wild_part):
///     c, w = w.as_coeff_mul(Wild)
///     free = c.free_symbols - did
///     if free:
///         did.update(free)
///         expr = collect(expr, free)
/// ```
///
/// `free` is a set, so this returns every value `expr` can end with, one
/// per order of the sets (usually just one).
fn collect_on_free(expr: &Expr, wild_part: &[Expr]) -> Vec<Expr> {
    let mut results = vec![expr.clone()];
    let mut did: Vec<Expr> = Vec::new();
    for w in wild_part.iter().rev() {
        let (c, _) = w.as_coeff_mul_deps(&[Pattern::Class(C::Wild)]);
        let free: Vec<Expr> = c
            .free_symbols()
            .into_iter()
            .filter(|x| !did.contains(x))
            .collect();
        if free.is_empty() {
            continue;
        }
        did.extend(free.iter().cloned());
        if free.len() > 5 {
            not_ported("AssocOp._matches_commutative: collect over a set of more than 5 symbols");
        }
        let mut next: Vec<Expr> = Vec::new();
        for r in &results {
            for order in permutations(&free) {
                let new = collect(r, &order, None, false);
                if !next.contains(&new) {
                    next.push(new);
                }
            }
        }
        results = next;
    }
    results
}

/// Every order of `items`.
pub(crate) fn permutations(items: &[Expr]) -> Vec<Vec<Expr>> {
    if items.len() <= 1 {
        return vec![items.to_vec()];
    }
    let mut out = Vec::new();
    for i in 0..items.len() {
        let mut rest = items.to_vec();
        let first = rest.remove(i);
        for mut tail in permutations(&rest) {
            tail.insert(0, first.clone());
            out.push(tail);
        }
    }
    out
}

/// `signsimp(rv)` if that is a number, or `rv`.
fn number_or(rv: Expr) -> Expr {
    if has_term_that_stays(&rv) {
        return rv;
    }
    let srv = crate::simplify::signsimp(&rv, None);
    if srv.is_Number() { srv } else { rv }
}

/// Whether it is plain that `signsimp(e)` is no number. It only turns sums
/// into their negatives, so that a sum without others inside stays one. A
/// factor without sums can then cancel with nothing, and a sum only with one
/// of as many terms.
fn has_term_that_stays(e: &Expr) -> bool {
    // (whether all sums in `e` are without others inside)
    fn flat(e: &Expr, below: bool) -> bool {
        if !e.has_cls(C::Add) {
            return true;
        }
        !(below && e.is_Add()) && e.args().iter().all(|a| flat(a, below || e.is_Add()))
    }
    let base = |e: &Expr| if e.is_Pow() { e.arg(0) } else { e }.clone();
    let stays = |e: &Expr| {
        let b = base(e);
        b.is_Add() || (b.is_Symbol() || b.is_Function()) && !e.has_cls(C::Add)
    };
    if e.is_Add() {
        let product_inside = |t: &Expr| t.is_Mul() && t.args().iter().any(Expr::is_Mul);
        return flat(e, false) && !e.args().iter().any(product_inside);
    }
    if e.is_Mul() {
        let terms = |e: &Expr| Some(base(e)).filter(Expr::is_Add).map(|b| b.args().len());
        let alone = |f: &Expr| {
            let n = terms(f);
            n.is_none() || e.args().iter().filter(|g| terms(g) == n).count() == 1
        };
        return e.args().iter().any(|f| stays(f) && alone(f)) && flat(e, false);
    }
    stays(e) && flat(e, false)
}

/// `Add._combine_inverse(lhs, rhs)`: `lhs - rhs`, but treating oo like a
/// symbol so `oo - oo` is 0 instead of nan.
pub fn add_combine_inverse(lhs: &Expr, rhs: &Expr) -> Expr {
    let inf = |e: &Expr| e.has_cls(C::Infinity) || e.has_cls(C::NegativeInfinity);
    let rv = if inf(lhs) || inf(rhs) {
        let oo = crate::symbol::dummy(Some("oo"), &[]);
        let neg_oo = ops::neg(&oo);
        let reps: Repl = [
            (s::infinity(), oo.clone()),
            (s::negative_infinity(), neg_oo.clone()),
        ]
        .into_iter()
        .collect();
        let ireps: Repl = [
            (oo.clone(), s::infinity()),
            (neg_oo, s::negative_infinity()),
        ]
        .into_iter()
        .collect();
        let mut eq = ops::sub(&xreplace(lhs, &reps), &xreplace(rhs, &reps));
        if eq.has(&oo) {
            eq = replace_where(&eq, &|x| x.is_Pow() && *x.arg(0) == oo, &|x| {
                x.arg(0).clone()
            });
        }
        xreplace(&eq, &ireps)
    } else {
        ops::sub(lhs, rhs)
    };
    number_or(rv)
}

/// `Mul._combine_inverse(lhs, rhs)`: `lhs/rhs`, but treating the factors
/// like symbols, so that `oo/oo` is 1 and `I` is not `sqrt(-1)`.
pub fn mul_combine_inverse(lhs: &Expr, rhs: &Expr) -> Expr {
    if lhs == rhs {
        return s::one();
    }

    let check = |l: &Expr, r: &Expr| -> bool {
        if l.is_Float() && r.is_comparable() {
            // if both objects are added to 0 they will share the same
            // "normalization" and are more likely to compare the same
            let zero = s::zero();
            return ops::add(l, &zero) == ops::add(&crate::evalf::evalf(r, 15), &zero);
        }
        false
    };
    if check(lhs, rhs) || check(rhs, lhs) {
        return s::one();
    }
    let (mut lhs, mut rhs) = (lhs.clone(), rhs.clone());
    if [&lhs, &rhs].iter().any(|i| i.is_Pow() || i.is_Mul()) {
        // gruntz and limit wants a literal I to not combine
        // with a power of -1
        let d = crate::symbol::dummy(Some("I"), &[]);
        let _i: Repl = [(s::imaginary_unit(), d.clone())].into_iter().collect();
        let i_: Repl = [(d, s::imaginary_unit())].into_iter().collect();
        let apart = |e: &Expr| {
            if e.has_cls(C::ImaginaryUnit) {
                xreplace(e, &_i)
            } else {
                e.clone()
            }
        };
        let mut a = apart(&lhs).as_powers_dict();
        let mut b = apart(&rhs).as_powers_dict();
        let blen = b.len();
        let keys: Vec<Expr> = b.keys().cloned().collect();
        for bi in &keys {
            if let Some(ai) = a.get(bi) {
                let new = ai.sub(&b.remove(bi).expect("a key of b"));
                if new.truthy() {
                    a.insert(bi.clone(), new);
                } else {
                    a.remove(bi);
                }
            }
        }
        if b.len() != blen {
            let product = |d: PyDict<Expr, crate::exprtools::Exponent>| {
                let args = d.iter().map(|(k, v)| ops::pow(k, &v.to_expr())).collect();
                xreplace(&crate::mul::mul(args), &i_)
            };
            lhs = product(a);
            rhs = product(b);
        }
    }
    let rv = ops::div(&lhs, &rhs);
    number_or(rv)
}

/// `Mul.matches(self, expr, repl_dict, old)`.
fn mul_matches(this: &Expr, expr: &Expr, repl_dict: Option<&Repl>, old: bool) -> Option<Repl> {
    let (sc, ec) = (this.is_commutative(), expr.is_commutative());
    if sc == Some(true) && ec == Some(true) {
        return matches_commutative(this, expr, repl_dict, old);
    } else if sc != ec {
        return None;
    }

    // Proceed only if both both expressions are non-commutative
    if !expr.is_a(Tag::Expr) {
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'args_cnc'", expr.class_name()),
        );
    }
    let (mut c1, nc1) = this.args_cnc(true);
    let (mut c2, nc2) = expr.args_cnc(true);
    // c1, c2 = [c or [1] for c in [c1, c2]]
    for c in [&mut c1, &mut c2] {
        if c.is_empty() {
            c.push(s::one());
        }
    }

    let comm_mul_self = crate::mul::mul(c1.clone());
    let comm_mul_expr = crate::mul::mul(c2.clone());

    let repl_dict = matches(&comm_mul_self, &comm_mul_expr, repl_dict, old);

    // If the commutative arguments didn't match and aren't equal, then
    // then the expression as a whole doesn't match
    if repl_dict.as_ref().is_none_or(PyDict::is_empty) && c1 != c2 {
        return None;
    }

    // Now match the non-commutative arguments, expanding powers to
    // multiplications
    let nc1 = matches_expand_pows(&nc1);
    let nc2 = matches_expand_pows(&nc2);

    let repl_dict = matches_noncomm(&nc1, &nc2, repl_dict.as_ref());

    repl_dict.filter(|d| !d.is_empty())
}

/// `Mul._matches_expand_pows(arg_list)`.
fn matches_expand_pows(arg_list: &[Expr]) -> Vec<Expr> {
    let mut new_args = Vec::new();
    for arg in arg_list {
        if arg.is_Pow() && ops::gt(arg.arg(1), &s::zero()).truthy() {
            // [arg.base] * arg.exp
            if !arg.arg(1).is_Integer() {
                raise(
                    ErrorKind::TypeError,
                    "can't multiply sequence by non-int of this type",
                );
            }
            let n = match arg.arg(1).p().as_i64() {
                Some(n) if n < 1 << 32 => n,
                Some(_) => not_ported("Mul._matches_expand_pows: a huge exponent (MemoryError)"),
                None => raise(
                    ErrorKind::OverflowError,
                    "cannot fit 'Integer' into an index-sized integer",
                ),
            };
            new_args.extend(rsympy_num::limit::repeated(arg.arg(0).clone(), n as usize));
        } else {
            new_args.push(arg.clone());
        }
    }
    new_args
}

/// `(node_ind, target_ind)` in the non-commutative matcher.
type State = (usize, usize);
/// The target ranges the wildcard nodes have matched so far.
type Wildcards = PyDict<usize, (usize, usize)>;

/// `Mul._matches_noncomm(nodes, targets, repl_dict)`: the non-commutative
/// multiplication matcher. `nodes` are the pattern's factors, `targets` the
/// expression's.
fn matches_noncomm(nodes: &[Expr], targets: &[Expr], repl_dict: Option<&Repl>) -> Option<Repl> {
    let mut repl_dict = copy(repl_dict);

    // List of possible future states to be considered
    let mut agenda: Vec<State> = Vec::new();
    // The current matching state, storing index in nodes and targets
    let mut state = (0, 0);
    let (mut node_ind, mut target_ind) = state;
    // Mapping between wildcard indices and the index ranges they match
    let mut wildcard_dict = Wildcards::new();

    while target_ind < targets.len() && node_ind < nodes.len() {
        let node = &nodes[node_ind];

        if node.is_Wild() {
            matches_add_wildcard(&mut wildcard_dict, state);
        }

        if let Some((new_states, new_matches)) =
            matches_new_states(&wildcard_dict, state, nodes, targets)
        {
            agenda.extend(new_states);
            if let Some(m) = new_matches {
                for (k, v) in m {
                    repl_dict.insert(k, v);
                }
            }
        }
        state = agenda.pop()?;
        (node_ind, target_ind) = state;
    }

    Some(repl_dict)
}

/// `Mul._matches_add_wildcard(dictionary, state)`.
fn matches_add_wildcard(dictionary: &mut Wildcards, (node_ind, target_ind): State) {
    let begin = dictionary.get(&node_ind).map_or(target_ind, |&(b, _)| b);
    dictionary.insert(node_ind, (begin, target_ind));
}

/// `Mul._matches_new_states(dictionary, state, nodes, targets)`.
fn matches_new_states(
    dictionary: &Wildcards,
    (node_ind, target_ind): State,
    nodes: &[Expr],
    targets: &[Expr],
) -> Option<(Vec<State>, Option<Repl>)> {
    let node = &nodes[node_ind];
    let target = &targets[target_ind];

    // Don't advance at all if we've exhausted the targets but not the nodes
    if target_ind + 1 >= targets.len() && node_ind + 1 < nodes.len() {
        return None;
    }

    if node.is_Wild() {
        let match_attempt =
            matches_match_wilds(dictionary, node_ind, nodes, targets).filter(|d| !d.is_empty())?;
        // If the same node has been matched before, don't return
        // anything if the current match is diverging from the previous
        // match
        let range = |ind: usize| {
            let &(begin, end) = dictionary.get(&ind).expect("a matched wildcard");
            targets.get(begin..end + 1).unwrap_or(&[])
        };
        for &ind in dictionary.keys().filter(|&&ind| nodes[ind] == *node) {
            if range(node_ind).iter().zip(range(ind)).any(|(c, o)| c != o) {
                return None;
            }
        }

        // A wildcard node can match more than one target, so only the
        // target index is advanced
        let mut new_state = vec![(node_ind, target_ind + 1)];
        // Only move on to the next node if there is one
        if node_ind + 1 < nodes.len() {
            new_state.push((node_ind + 1, target_ind + 1));
        }
        Some((new_state, Some(match_attempt)))
    } else {
        // If we're not at a wildcard, then make sure we haven't exhausted
        // nodes but not targets, since in this case one node can only match
        // one target
        if node_ind + 1 >= nodes.len() && target_ind + 1 < targets.len() {
            return None;
        }

        let next = vec![(node_ind + 1, target_ind + 1)];
        let match_attempt = matches(node, target, None, false).filter(|d| !d.is_empty());
        if match_attempt.is_some() {
            Some((next, match_attempt))
        } else if node == target {
            Some((next, None))
        } else {
            None
        }
    }
}

/// `Mul._matches_match_wilds(dictionary, wildcard_ind, nodes, targets)`.
fn matches_match_wilds(
    dictionary: &Wildcards,
    wildcard_ind: usize,
    nodes: &[Expr],
    targets: &[Expr],
) -> Option<Repl> {
    let wildcard = &nodes[wildcard_ind];
    let &(begin, end) = dictionary.get(&wildcard_ind).expect("a wildcard's range");
    let terms = targets.get(begin..end + 1).unwrap_or(&[]);
    let mult = match terms {
        // terms[0] of an empty slice
        [] => raise(ErrorKind::IndexError, "list index out of range"),
        [t] => t.clone(),
        _ => crate::mul::mul(terms.to_vec()),
    };
    matches(wildcard, &mult, None, false)
}

// ---------------------------------------------------------------------------
// replace, find, count

/// The `query` of `replace`, `find` and `count`.
pub enum ReplaceQuery<'a> {
    /// A class: `isinstance(expr, cls)`.
    Type(Pattern),
    /// An expression, usually with Wilds: `expr.match(query)`.
    Expr(Expr),
    /// A callable filter.
    Callable(&'a dyn Fn(&Expr) -> bool),
}

/// The `value` of `replace`. SymPy takes any callable and calls it in a way
/// that depends on the query; here each calling convention has its own
/// variant. A callable that returns `None` leaves the expression alone.
pub enum ReplaceValue<'a> {
    /// A class, called with the args of the expression (type queries).
    Type(FunctionClass),
    /// A callable taking the args of the expression (type queries).
    Args(&'a dyn Fn(&[Expr]) -> Option<Expr>),
    /// An expression the match is substituted into (expression queries).
    Expr(Expr),
    /// A callable taking the match as keyword arguments: each wild's name
    /// (its `str` without the trailing underscore) and value (expression
    /// queries).
    Keywords(&'a dyn Fn(&Kwargs) -> Option<Expr>),
    /// A callable taking the expression (callable queries).
    Callable(&'a dyn Fn(&Expr) -> Option<Expr>),
}

/// The keyword arguments of `replace`.
#[derive(Clone, Copy, Debug)]
pub struct ReplaceOptions {
    /// `simultaneous`: don't touch again what a replacement produced.
    pub simultaneous: bool,
    /// `exact`: only accept matches in which no wild is 0 (`None`: when the
    /// query has more than one Wild).
    pub exact: Option<bool>,
}

impl Default for ReplaceOptions {
    fn default() -> Self {
        ReplaceOptions {
            simultaneous: true,
            exact: None,
        }
    }
}

/// `expr.replace(query, value, map=True, simultaneous=..., exact=...)`:
/// replaces every subexpression `query` picks, from the leaves up. Returns
/// the result and the replacements made.
pub fn replace(
    expr: &Expr,
    query: &ReplaceQuery<'_>,
    value: &ReplaceValue<'_>,
    options: ReplaceOptions,
) -> (Expr, Repl) {
    // The two closures SymPy builds, `_query` and `_value`, as one: the
    // new value of `expr`, or None when the query does not pick it.
    type Rule<'r> = Box<dyn Fn(&Expr) -> Option<Expr> + 'r>;
    let rule: Rule<'_> = match (query, value) {
        (ReplaceQuery::Type(cls), ReplaceValue::Type(new)) => Box::new(|e| {
            cls.isinstance(e)
                .then(|| call_class(new, e.args().to_vec()))
        }),
        (ReplaceQuery::Type(cls), ReplaceValue::Args(f)) => {
            Box::new(|e| if cls.isinstance(e) { f(e.args()) } else { None })
        }
        (ReplaceQuery::Type(_), _) => raise(
            ErrorKind::TypeError,
            "given a type, replace() expects another type or a callable",
        ),
        (ReplaceQuery::Expr(q), ReplaceValue::Expr(_) | ReplaceValue::Keywords(_)) => {
            let exact = options
                .exact
                .unwrap_or_else(|| atoms(q, &[Pattern::Class(C::Wild)]).len() > 1);
            Box::new(move |e| {
                let result = e.match_(q)?;
                if exact && !result.values().all(Expr::truthy) {
                    return Some(e.clone());
                }
                match value {
                    ReplaceValue::Expr(v) => {
                        let pairs = result.into_iter().collect();
                        Some(subs(v, SubsArgs::Unordered(pairs), false))
                    }
                    ReplaceValue::Keywords(f) => {
                        // match dictionary keys get the trailing underscore
                        // stripped from them and are then passed as keywords
                        // to the callable
                        let kwargs = result
                            .into_iter()
                            .map(|(k, v)| {
                                let mut name = k.to_string();
                                name.pop();
                                (Arc::from(name), v)
                            })
                            .collect();
                        f(&kwargs)
                    }
                    _ => unreachable!("matched above"),
                }
            })
        }
        (ReplaceQuery::Expr(_), _) => raise(
            ErrorKind::TypeError,
            "given an expression, replace() expects another expression or a callable",
        ),
        (ReplaceQuery::Callable(q), ReplaceValue::Callable(f)) => {
            Box::new(|e| if q(e) { f(e) } else { None })
        }
        (ReplaceQuery::Callable(_), _) => raise(
            ErrorKind::TypeError,
            "given a callable, replace() expects another callable",
        ),
    };

    let mut mapping = Repl::new(); // changes that took place
    let rv = replace_walk(
        expr,
        &mut |e| match rule(e) {
            Some(v) if v != *e => {
                mapping.insert(e.clone(), v.clone());
                v
            }
            _ => e.clone(),
        },
        options.simultaneous,
    );
    (rv, mapping)
}

/// `cls(*args)` for a class given as a value.
fn call_class(cls: &FunctionClass, args: Vec<Expr>) -> Expr {
    match cls {
        FunctionClass::Defined(C::Add) => crate::add::add(args),
        FunctionClass::Defined(C::Mul) => crate::mul::mul(args),
        FunctionClass::Defined(C::Pow) => match args.as_slice() {
            [b, e] => crate::power::pow(b, e),
            _ => raise(ErrorKind::TypeError, "Pow.__new__() takes 2 arguments"),
        },
        _ => cls.call(args),
    }
}

/// `walk(rv, F)` in `Basic.replace`: applies `f` to the args and then to
/// the result.
fn replace_walk(rv: &Expr, f: &mut dyn FnMut(&Expr) -> Expr, simultaneous: bool) -> Expr {
    replace_walk_in(rv, &|_| true, f, simultaneous)
}

/// [`replace_walk`] that leaves alone what `may` says has nothing for `f` to
/// change.
fn replace_walk_in(
    rv: &Expr,
    may: &dyn Fn(&Expr) -> bool,
    f: &mut dyn FnMut(&Expr) -> Expr,
    simultaneous: bool,
) -> Expr {
    if !may(rv) {
        return rv.clone();
    }
    let args = rv.args();
    if args.is_empty() {
        return f(rv);
    }
    let newargs: Vec<Expr> = args
        .iter()
        .map(|a| replace_walk_in(a, may, f, simultaneous))
        .collect();
    if args == newargs.as_slice() {
        return f(rv);
    }
    let new = rv.func(newargs.clone());
    if simultaneous {
        // if rv is something that was already
        // matched (that was changed) then skip
        // applying F again
        for (e, n) in args.iter().zip(&newargs) {
            if new == *e && e != n {
                return new;
            }
        }
    }
    f(&new)
}

/// [`replace_where`] for a `value` of a node that is always the same: a node
/// that stands in several places of `expr` is looked at once.
pub(crate) fn replace_shared(
    expr: &Expr,
    filter: &dyn Fn(&Expr) -> bool,
    value: &dyn Fn(&Expr) -> Expr,
) -> Expr {
    let mut known = rsympy_num::HashMap::default();
    replace_nodes(expr, filter, value, &mut known)
}

fn replace_nodes(
    rv: &Expr,
    filter: &dyn Fn(&Expr) -> bool,
    value: &dyn Fn(&Expr) -> Expr,
    known: &mut rsympy_num::HashMap<usize, Expr>,
) -> Expr {
    let of = |e: &Expr| if filter(e) { value(e) } else { e.clone() };
    let args = rv.args();
    if args.is_empty() {
        return of(rv);
    }
    let shared = rv.holders() > 1 && crate::memo::is_deep(rv);
    if shared && let Some(new) = known.get(&rv.address()) {
        return new.clone();
    }
    let newargs: Vec<Expr> = args
        .iter()
        .map(|a| replace_nodes(a, filter, value, known))
        .collect();
    let new = if args == newargs.as_slice() {
        of(rv)
    } else {
        let new = rv.func(newargs.clone());
        // (as in `replace_walk`)
        let mut pairs = args.iter().zip(&newargs);
        if pairs.any(|(e, n)| new == *e && e != n) {
            new
        } else {
            of(&new)
        }
    };
    if shared {
        known.insert(rv.address(), new.clone());
    }
    new
}

/// `expr.replace(filter, value)` for two callables, with the default
/// options.
pub fn replace_where(
    expr: &Expr,
    filter: &dyn Fn(&Expr) -> bool,
    value: &dyn Fn(&Expr) -> Expr,
) -> Expr {
    replace_filter(expr, filter, value, true)
}

/// [`replace_where`] that leaves alone what `may` says has nothing that
/// passes `filter`.
pub(crate) fn replace_where_in(
    expr: &Expr,
    may: &dyn Fn(&Expr) -> bool,
    filter: &dyn Fn(&Expr) -> bool,
    value: &dyn Fn(&Expr) -> Expr,
) -> Expr {
    let mut f = |e: &Expr| {
        let new = filter(e).then(|| value(e)).filter(|v| v != e);
        new.unwrap_or_else(|| e.clone())
    };
    replace_walk_in(expr, may, &mut f, true)
}

/// `expr.replace(filter, value, simultaneous=simultaneous)` for two
/// callables.
pub fn replace_filter(
    expr: &Expr,
    filter: &dyn Fn(&Expr) -> bool,
    value: &dyn Fn(&Expr) -> Expr,
    simultaneous: bool,
) -> Expr {
    replace_walk(
        expr,
        &mut |e| {
            if filter(e) {
                let v = value(e);
                // if v is not None and v != expr: (equal Subs can differ)
                if v != *e {
                    return v;
                }
            }
            e.clone()
        },
        simultaneous,
    )
}

/// `_make_find_query(query)(expr)`.
fn find_query(query: &ReplaceQuery<'_>, expr: &Expr) -> bool {
    match query {
        ReplaceQuery::Type(cls) => cls.isinstance(expr),
        ReplaceQuery::Expr(q) => expr.match_(q).is_some(),
        ReplaceQuery::Callable(f) => f(expr),
    }
}

/// `expr.find(query)`: the subexpressions that match, a set in SymPy, here
/// in the order [`find_group`] has them.
pub fn find(expr: &Expr, query: &ReplaceQuery<'_>) -> Vec<Expr> {
    find_group(expr, query)
        .into_iter()
        .map(|(e, _)| e)
        .collect()
}

/// `expr.find(query, group=True)`: the subexpressions that match and how
/// often each occurs, in preorder.
pub fn find_group(expr: &Expr, query: &ReplaceQuery<'_>) -> PyDict<Expr, usize> {
    let mut out = PyDict::new();
    for e in preorder_traversal(expr, Keys::None) {
        if find_query(query, &e) {
            *out.setdefault_with(e, || 0) += 1;
        }
    }
    out
}

/// `expr.count(query)`: how many subexpressions match.
pub fn count(expr: &Expr, query: &ReplaceQuery<'_>) -> usize {
    preorder_traversal(expr, Keys::None)
        .filter(|e| find_query(query, e))
        .count()
}

#[cfg(debug_assertions)]
pub(crate) mod tests {
    use super::*;
    use crate::error::catch;
    use crate::testing::parse;

    /// Matches whose answer in SymPy changes with `PYTHONHASHSEED` have no
    /// answer here (see the module docs). In SymPy 1.14,
    /// `(b*y + 2*x*y + y).match(x*y*P + x*Q)`, with `Q` excluding `x`,
    /// gives `None` or a match depending on the seed.
    pub(crate) fn hash_seed_dependent_matches_are_refused() {
        let expr = parse(
            "Add(Symbol('y'), Mul(Symbol('b'), Symbol('y')), \
             Mul(Integer(2), Symbol('x'), Symbol('y')))",
        );
        let pattern = parse(
            "Add(Mul(Symbol('x'), Wild('Q', exclude=(Symbol('x'), ))), \
             Mul(Symbol('x'), Symbol('y'), Wild('P')))",
        );
        let err = catch(|| expr.match_(&pattern).is_some()).expect_err("no single answer");
        assert_eq!(err.kind, ErrorKind::NotPortedYet);
        assert!(err.message.contains("hash seed"), "{}", err.message);
    }
}
