//! The arbitrary constants of solutions: naming, absorbing and renumbering
//! them.

use rsympy_core::basic::{Pattern, SubsArgs, atoms, subs};
use rsympy_core::compare::{SortKey, default_sort_key, key_lt, py_sort_by};
use rsympy_core::error::{ErrorKind, raise};
use rsympy_core::expr::Expr;
use rsympy_core::functions::exponential::is_exp;
use rsympy_core::matching::ReplaceQuery;
use rsympy_core::py::PyDict;
use rsympy_core::relational::equality;
use rsympy_core::symbol::symbol;
use rsympy_core::{ClassId as C, Tag, s};
use rsympy_core::{add::add, containers, derivative, mul::mul, ops};

use super::expand;
use crate::need;

/// `numbered_symbols(prefix, start=start, exclude=exclude)`.
pub fn numbered_symbols(
    prefix: &str,
    start: usize,
    exclude: Vec<Expr>,
) -> impl Iterator<Item = Expr> + use<> {
    let prefix = prefix.to_string();
    (start..)
        .map(move |i| symbol(&format!("{prefix}{i}")))
        .filter(move |s| !exclude.contains(s))
}

/// `iter_numbered_constants(eq, start=1, prefix='C')`; `eqs` is `[eq]` for
/// an expression, else the items of the iterable.
pub fn iter_numbered_constants(
    eqs: &[Expr],
    start: usize,
    prefix: &str,
) -> impl Iterator<Item = Expr> + use<> {
    let mut atom_set: Vec<Expr> = Vec::new();
    let mut put = |s: Expr| {
        if !atom_set.contains(&s) {
            atom_set.push(s);
        }
    };
    for i in eqs {
        i.free_symbols().into_iter().for_each(&mut put);
        for f in atoms(i, &[Pattern::Tag(Tag::Function)]) {
            put(symbol(f.class_name()));
        }
    }
    numbered_symbols(prefix, start, atom_set)
}

/// `get_numbered_constants(eq, num=num, start=start, prefix=prefix)`, always
/// as a list (SymPy returns the bare symbol for `num=1`).
pub fn get_numbered_constants(eqs: &[Expr], num: usize, start: usize, prefix: &str) -> Vec<Expr> {
    iter_numbered_constants(eqs, start, prefix)
        .take(num)
        .collect()
}

/// `expr.count(x)`.
fn count(expr: &Expr, x: &Expr) -> usize {
    expr.count(&ReplaceQuery::Expr(x.clone()))
}

fn sort_by_str(v: &mut [Expr]) {
    v.sort_by_cached_key(Expr::to_string);
}

fn is_subset(syms: &[Expr], cs: &[Expr]) -> bool {
    syms.iter().all(|i| cs.contains(i))
}

/// `_get_constant_subexpressions(expr, Cs)`.
pub fn _get_constant_subexpressions(expr: &Expr, cs: &[Expr]) -> Vec<Expr> {
    fn _recursive_walk(expr: &Expr, cs: &[Expr], ces: &mut Vec<Expr>) {
        let expr_syms = expr.free_symbols();
        if !expr_syms.is_empty() && is_subset(&expr_syms, cs) {
            ces.push(expr.clone());
            return;
        }
        let mut expr = expr.clone();
        if is_exp(&expr) {
            expr = expand(&expr);
        }
        if matches!(expr.cls(), C::Add | C::Mul) {
            let d: Vec<Expr> = expr
                .args()
                .iter()
                .filter(|i| is_subset(&i.free_symbols(), cs))
                .cloned()
                .collect();
            if d.len() > 1 {
                let x = expr.func(d);
                if !x.is_number() {
                    ces.push(x);
                }
            }
        } else if expr.is_cls(C::Integral)
            && is_subset(&expr.free_symbols(), cs)
            && expr.args()[1..].iter().all(|x| x.args().len() == 3)
        {
            ces.push(expr.clone());
        }
        for i in expr.args() {
            _recursive_walk(i, cs, ces);
        }
    }
    let mut ces = Vec::new();
    _recursive_walk(expr, cs, &mut ces);
    ces
}

/// `__remove_linear_redundancies(expr, Cs)`.
fn remove_linear_redundancies(expr: &Expr, cs: &[Expr]) -> Expr {
    let cnts: Vec<(Expr, usize)> = cs
        .iter()
        .map(|i| (i.clone(), count(expr, i)))
        .filter(|(_, n)| *n > 0)
        .collect();

    fn _linear(expr: &Expr, cnts: &[(Expr, usize)]) -> Expr {
        let mut expr = expr.clone();
        if expr.is_Add() {
            let mut d: PyDict<Expr, Vec<Expr>> = PyDict::new();
            for (i, n) in cnts {
                if count(&expr, i) == *n
                    && derivative::diff(&expr, &[i.clone(), Expr::integer(2)]) == s::zero()
                {
                    d.setdefault_with(expr.diff(i), Vec::new).push(i.clone());
                }
            }
            for (_, mut xs) in d {
                if xs.len() > 1 {
                    sort_by_str(&mut xs);
                    for x in &xs[1..] {
                        expr = expr.subs(x, &s::zero());
                    }
                }
            }
        }
        expr
    }

    fn _recursive_walk(expr: &Expr, cnts: &[(Expr, usize)]) -> Expr {
        let mut expr = expr.clone();
        if !expr.args().is_empty() {
            expr = expr.func(
                expr.args()
                    .iter()
                    .map(|i| _recursive_walk(i, cnts))
                    .collect(),
            );
        }
        _linear(&expr, cnts)
    }

    if !expr.is_cls(C::Equality) {
        return _recursive_walk(expr, &cnts);
    }
    let mut lhs = _recursive_walk(expr.arg(0), &cnts);
    let mut rhs = _recursive_walk(expr.arg(1), &cnts);
    let in_cs = |i: &Expr| cnts.iter().any(|(c, _)| c == i);
    let f = |i: &Expr| i.is_a(Tag::Number) || in_cs(i);
    // sift([hs] if isinstance(hs, AtomicExpr) else hs.args, f), as
    // (true, false)
    let sift = |hs: &Expr| -> (Vec<Expr>, Vec<Expr>) {
        let args = if hs.is_a(Tag::AtomicExpr) {
            std::slice::from_ref(hs)
        } else {
            hs.args()
        };
        args.iter().cloned().partition(f)
    };
    if lhs.is_a(Tag::Symbol) && in_cs(&lhs) {
        std::mem::swap(&mut lhs, &mut rhs);
    }
    let func_in = |e: &Expr, c: C| e.cls() == c || e.cls() == C::Symbol;
    if func_in(&lhs, C::Add) && func_in(&rhs, C::Add) {
        let dlhs = sift(&lhs);
        let drhs = sift(&rhs);
        // this calculation can be simplified
        // (an empty Add is the 0 that SymPy puts in for a missing part)
        lhs = ops::sub(&add(dlhs.1), &add(drhs.1));
        rhs = ops::sub(&add(drhs.0), &add(dlhs.0));
    } else if func_in(&lhs, C::Mul) && func_in(&rhs, C::Mul) {
        let dlhs = sift(&lhs);
        if !dlhs.0.is_empty() {
            lhs = mul(dlhs.1);
            rhs = ops::div(&rhs, &mul(dlhs.0));
        }
    }
    equality(&lhs, &rhs)
}

/// `_conditional_term_factoring(expr)`, local to `constantsimp`.
fn conditional_term_factoring(expr: &Expr) -> Expr {
    let new_expr = need::terms_gcd(expr, &[("clear", false), ("deep", true), ("expand", false)]);
    // we do not want to factor exponentials, so handle this separately
    if new_expr.is_Mul() {
        let mut infac = false;
        let mut asfac = false;
        for m in new_expr.args() {
            if is_exp(m) {
                asfac = true;
            } else if m.is_Add() {
                infac = m.args().iter().any(|t| t.mul_args().iter().any(is_exp));
            }
            if asfac && infac {
                return expr.clone();
            }
        }
    }
    new_expr
}

/// `constantsimp(expr, constants)` for one expression.
pub fn constantsimp(expr: &Expr, constants: &[Expr]) -> Expr {
    let cs = constants;
    let orig_expr = expr;
    let mut expr = expr.clone();
    for xe in _get_constant_subexpressions(&expr, cs) {
        let mut xes = xe.free_symbols();
        if xes.is_empty() {
            continue;
        }
        if xes.iter().all(|c| count(&expr, c) == count(&xe, c)) {
            sort_by_str(&mut xes);
            expr = expr.subs(&xe, &xes[0]);
        }
    }

    // try to perform common sub-expression elimination of constant terms
    let (mut commons, mut rexpr) = need::cse(&expr);
    commons.reverse();
    let symbols = |e: &Expr| atoms(e, &[Pattern::Tag(Tag::Symbol)]);
    for s in &commons {
        let c = symbols(&s.1);
        let new = match c.as_slice() {
            [c] if cs.contains(c)
                && !symbols(&rexpr).contains(c)
                && !commons
                    .iter()
                    .any(|ex| ex != s && (*c == ex.0 || *c == ex.1)) =>
            {
                c
            }
            _ => &s.1,
        };
        rexpr = rexpr.subs(&s.0, new);
    }
    expr = remove_linear_redundancies(&rexpr, cs);
    expr = conditional_term_factoring(&expr);

    // call recursively if more simplification is possible
    if *orig_expr != expr {
        return constantsimp(&expr, cs);
    }
    expr
}

/// `constant_renumber(expr, variables=None, newconstants=None)` for one
/// expression (or a `Tuple`).
pub fn constant_renumber(
    expr: &Expr,
    variables: Option<&[Expr]>,
    newconstants: Option<&[Expr]>,
) -> Expr {
    let free_symbols = expr.free_symbols();
    let constantsymbols: Vec<Expr> = match variables {
        // Symbols in solution but not ODE are constants
        Some(vars) => free_symbols
            .into_iter()
            .filter(|s| !vars.contains(s))
            .collect(),
        // Any Cn is a constant...
        None => free_symbols
            .into_iter()
            .filter(|s| {
                let digits = s.name().and_then(|n| n.strip_prefix('C'));
                digits.is_some_and(|d| !d.is_empty() && d.chars().all(is_digit))
            })
            .collect(),
    };
    let variables = variables.unwrap_or_default();

    // Find new constants checking that they aren't already in the ODE
    let iter_constants: Box<dyn Iterator<Item = Expr>> = match newconstants {
        None => Box::new(numbered_symbols("C", 1, variables.to_vec())),
        Some(new) => Box::new(
            new.iter()
                .filter(|s| !variables.contains(s))
                .cloned()
                .collect::<Vec<_>>()
                .into_iter(),
        ),
    };

    // make a mapping to send all constantsymbols to S.One and use
    // that to make sure that term ordering is not dependent on
    // the indexed value of C
    let c_1: Vec<(Expr, Expr)> = constantsymbols
        .iter()
        .map(|ci| (ci.clone(), s::one()))
        .collect();
    let mut constants_found: Vec<Expr> = Vec::new();
    let expr = renumber_walk(expr, &constantsymbols, &c_1, &mut constants_found);

    // Don't renumber symbols present in the ODE.
    constants_found.retain(|c| !variables.contains(c));

    // Renumbering happens here
    let subs_dict = constants_found.into_iter().zip(iter_constants).collect();
    subs(&expr, SubsArgs::Unordered(subs_dict), true)
}

/// `str.isdigit` for one character.
fn is_digit(c: char) -> bool {
    if !c.is_ascii() && c.is_numeric() {
        rsympy_core::error::not_ported("str.isdigit past ASCII");
    }
    c.is_ascii_digit()
}

/// `constant_renumber`'s `_constant_renumber(expr)`.
fn renumber_walk(
    expr: &Expr,
    constantsymbols: &[Expr],
    c_1: &[(Expr, Expr)],
    found: &mut Vec<Expr>,
) -> Expr {
    let mut all = |args: &[Expr]| -> Vec<Expr> {
        args.iter()
            .map(|e| renumber_walk(e, constantsymbols, c_1, found))
            .collect()
    };
    // For system of expressions
    if expr.is_cls(C::Tuple) {
        return containers::tuple(all(expr.args()));
    }
    if expr.is_cls(C::Equality) {
        let sides = all(expr.args());
        return equality(&sides[0], &sides[1]);
    }
    if !matches!(expr.cls(), C::Mul | C::Add | C::Pow)
        && !expr.is_Function()
        && !constantsymbols.iter().any(|c| expr.has(c))
    {
        // Base case, as above.  Hope there aren't constants inside
        // of some other class, because they won't be renumbered.
        expr.clone()
    } else if expr.is_Piecewise() {
        expr.clone()
    } else if constantsymbols.contains(expr) {
        if !found.contains(expr) {
            found.push(expr.clone());
        }
        expr.clone()
    } else if expr.is_Function() || expr.is_Pow() {
        expr.func(all(expr.args()))
    } else {
        let mut keyed: Vec<(SortKey, Expr)> = expr
            .args()
            .iter()
            .map(|a| {
                let arg = subs(a, SubsArgs::Sequence(c_1.to_vec()), false);
                (default_sort_key(&arg, None), a.clone())
            })
            .collect();
        py_sort_by(&mut keyed, |a, b| key_lt(&a.0, &b.0));
        let sortedargs: Vec<Expr> = keyed.into_iter().map(|(_, a)| a).collect();
        expr.func(all(&sortedargs))
    }
}

/// `raise ValueError("Expected Expr or iterable but got ...")`
pub(super) fn not_iterable() -> ! {
    raise(ErrorKind::ValueError, "Expected Expr or iterable")
}
