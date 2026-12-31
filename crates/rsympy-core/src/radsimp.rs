//! `sympy.simplify.radsimp`: collecting terms and rationalizing
//! denominators.
//!
//! | Rust | Python |
//! |---|---|
//! | [`collect_with`], [`collect`], [`collect_dict`] | `collect` |
//! | [`rcollect`] | `rcollect` |
//! | [`collect_sqrt`], [`collect_sqrt_terms`] | `collect_sqrt` |
//! | [`collect_abs`] | `collect_abs` |
//! | [`collect_const`] | `collect_const` |
//! | [`radsimp`] | `radsimp` |
//! | [`rad_rationalize`] | `rad_rationalize` |
//! | [`split_surds`], [`split_gcd`] | `split_surds`, `_split_gcd` |
//! | [`fraction`], [`numer`], [`denom`] | the same, from [`crate::exprtools`] |
//! | [`numer_expand`], [`denom_expand`], [`fraction_expand`] | the same |

use rsympy_num::Int;

use crate::add::{add, unevaluated_add};
use crate::basic::{Pattern, SubsArgs, has, has_free};
use crate::compare::ordered;
use crate::ctx;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expand::{expand_mul, mexpand};
use crate::expr::Expr;
use crate::exprtools::{Exponent, Factors, gcd_terms};
pub use crate::exprtools::{denom, fraction, numer};
use crate::facts::Fact;
use crate::functions::{HintValue, Hints, call, call_with};
use crate::generated::{ClassId as C, Method, Tag};
use crate::matching::replace_where;
use crate::mul::{keep_coeff, mul, unevaluated_mul};
use crate::numbers::{number_gcd, s};
use crate::ops;
use crate::power::pow;
use crate::powsimp::{Combine, powdenest_with, powsimp};
use crate::py::PyDict;
use crate::series::protocol::{get_o, remove_o};
use crate::simplify::signsimp;
use crate::simptools::count_ops;
use crate::sqrtdenest::sqrtdenest;

pub(crate) fn sqrt(e: &Expr) -> Expr {
    crate::functions::misc::sqrt(e, None)
}

fn yes(b: Option<bool>) -> bool {
    b == Some(true)
}

fn inverse(e: &Expr) -> Expr {
    ops::div(&s::one(), e)
}

fn square(e: &Expr) -> Expr {
    ops::pow(e, &Expr::integer(2))
}

// ---------------------------------------------------------------------------
// collect

/// The `exact` argument of `collect`.
#[derive(Clone, Copy, PartialEq, Eq, Default)]
pub enum Exact {
    /// `False`: all powers of a symbol count as the symbol.
    #[default]
    No,
    /// `True`: only the given powers.
    Yes,
    /// `None`: any object that contains the symbols.
    Containing,
}

impl From<bool> for Exact {
    fn from(exact: bool) -> Exact {
        if exact { Exact::Yes } else { Exact::No }
    }
}

/// The keyword arguments of `collect`. `evaluate: None` is
/// `global_parameters.evaluate`.
#[derive(Clone, Copy)]
pub struct CollectOptions<'a> {
    pub func: Option<&'a dyn Fn(&Expr) -> Expr>,
    pub evaluate: Option<bool>,
    pub exact: Exact,
    pub distribute_order_term: bool,
}

impl Default for CollectOptions<'_> {
    fn default() -> Self {
        CollectOptions {
            func: None,
            evaluate: None,
            exact: Exact::No,
            distribute_order_term: true,
        }
    }
}

/// What `collect` returns.
#[derive(Clone, Debug)]
pub enum Collected {
    /// The expression with collected terms (`evaluate=True`).
    Expr(Expr),
    /// `{generator: coefficient}` (`evaluate=False`).
    Dict(PyDict<Expr, Expr>),
}

/// `parse_term`'s result: base, rational exponent, symbolic exponent and
/// derivative `(variable, order)`.
#[derive(Clone)]
struct Term {
    base: Expr,
    rat: Expr,
    sym: Option<Expr>,
    deriv: Option<(Expr, i64)>,
}

impl Term {
    /// `rat*sym`, or `rat` without a symbolic exponent.
    fn exponent(&self) -> Expr {
        match &self.sym {
            None => self.rat.clone(),
            Some(sym) => ops::mul(&self.rat, sym),
        }
    }
}

/// `collect(expr, syms, evaluate=evaluate, exact=exact)`: the terms of
/// `expr` collected by the powers of `syms`, tried in order. `evaluate`
/// defaults to `global_parameters.evaluate`.
pub fn collect(expr: &Expr, syms: &[Expr], evaluate: Option<bool>, exact: bool) -> Expr {
    let options = CollectOptions {
        evaluate,
        exact: exact.into(),
        ..Default::default()
    };
    match collect_with(expr, syms, &options) {
        Collected::Expr(e) => e,
        // the dict collect returns; only `_matches_commutative` and the
        // like call it under evaluate(False), and they need an Expr
        Collected::Dict(_) => not_ported("collect(evaluate=False) used as an expression"),
    }
}

/// `collect(expr, syms, evaluate=False, exact=exact)`: the dict of
/// generators and collected coefficients.
pub fn collect_dict(expr: &Expr, syms: &[Expr], exact: bool) -> PyDict<Expr, Expr> {
    let options = CollectOptions {
        evaluate: Some(false),
        exact: exact.into(),
        ..Default::default()
    };
    match collect_with(expr, syms, &options) {
        Collected::Dict(d) => d,
        Collected::Expr(_) => unreachable!("evaluate=False gives a dict"),
    }
}

/// `assumptions(expr)`: the facts known about `expr`.
fn assumptions(expr: &Expr) -> Vec<(Fact, bool)> {
    Fact::all()
        .filter_map(|fact| Some((fact, expr.is(fact)?)))
        .collect()
}

/// `collect(expr, syms, func, evaluate, exact, distribute_order_term)`.
pub fn collect_with(expr: &Expr, syms: &[Expr], options: &CollectOptions<'_>) -> Collected {
    // replace syms[i] if it is not x, -x or has Wild symbols
    let mut reps: PyDict<Expr, Expr> = PyDict::new();
    for x in syms {
        if !(x.is_Symbol() || ops::neg(x).is_Symbol() || x.has_cls(C::Wild)) {
            reps.insert(x.clone(), crate::symbol::dummy(None, &assumptions(x)));
        }
    }
    if !reps.is_empty() {
        let syms: Vec<Expr> = syms
            .iter()
            .map(|x| reps.get(x).unwrap_or(x).clone())
            .collect();
        let pairs = reps.iter().map(|(k, v)| (k.clone(), v.clone())).collect();
        let expr = crate::basic::subs(expr, SubsArgs::Unordered(pairs), false);
        let urep: PyDict<Expr, Expr> = reps.into_iter().map(|(k, v)| (v, k)).collect();
        return match collect_with(&expr, &syms, options) {
            Collected::Expr(rv) => Collected::Expr(rv.xreplace(&urep)),
            Collected::Dict(rv) => Collected::Dict(
                rv.iter()
                    .map(|(k, v)| {
                        let k = urep.get(k).unwrap_or(k);
                        (k.xreplace(&urep), v.xreplace(&urep))
                    })
                    .collect(),
            ),
        };
    }

    // see if other expressions should be considered
    let mut syms = syms.to_vec();
    if options.exact == Exact::Containing {
        let generators = compound_generators(expr, &syms);
        let simple = generators
            .iter()
            .all(|i| i.is_Pow() && syms.contains(i.arg(0)));
        syms.extend(ordered(generators));
        if !simple {
            let options = CollectOptions {
                exact: Exact::No,
                ..*options
            };
            return collect_with(expr, &syms, &options);
        }
    }

    if options.evaluate.unwrap_or_else(ctx::evaluate) {
        Collected::Expr(collect_evaluated(expr, &syms, options))
    } else {
        Collected::Dict(collect_terms(expr, &syms, options))
    }
}

/// The set `_syms` of `collect(exact=None)`: the terms and products in
/// `expr` that contain one of `syms`.
fn compound_generators(expr: &Expr, syms: &[Expr]) -> Vec<Expr> {
    let patterns: Vec<Pattern> = syms.iter().cloned().map(Pattern::Expr).collect();
    let mut generators: Vec<Expr> = Vec::new();
    for i in expr.add_args() {
        if syms.contains(&i) || !has_free(&i, &patterns) {
            continue;
        }
        let g = if i.is_Mul() {
            // identify compound generators
            crate::mul::new_rawargs(&i, i.as_coeff_mul_deps(&patterns).1)
        } else {
            i
        };
        if !syms.contains(&g) && !generators.contains(&g) {
            generators.push(g);
        }
    }
    generators
}

/// `collect(evaluate=True)` once `syms` are all fit to be matched.
fn collect_evaluated(expr: &Expr, syms: &[Expr], options: &CollectOptions<'_>) -> Expr {
    let evaluated = CollectOptions {
        evaluate: Some(true),
        ..*options
    };
    let recurse = |a: &Expr| match collect_with(a, syms, &evaluated) {
        Collected::Expr(e) => e,
        Collected::Dict(_) => unreachable!("evaluate=True gives an expression"),
    };
    let mut expr = expr.clone();
    if expr.is_Add() {
        let o = get_o(&expr).unwrap_or_else(s::zero);
        let args = expr.args().iter().filter(|a| **a != o);
        expr = ops::add(&expr.func(args.map(recurse).collect()), &o);
    } else if expr.is_Mul() {
        return expr.func(expr.args().iter().map(recurse).collect());
    } else if expr.is_Pow() {
        return pow(&recurse(expr.arg(0)), expr.arg(1));
    }
    let collected = collect_terms(&expr, syms, options);
    add(collected
        .iter()
        .map(|(key, val)| ops::mul(key, val))
        .collect())
}

/// `expand_power_base(e, deep=False)`: `e.expand` with only the
/// `power_base` hint, at the top level.
fn expand_power_base_shallow(e: &Expr) -> Expr {
    match e.method_owner(Method::EvalExpandPowerBase) {
        "Pow" => crate::power::expand_power_base(e),
        "" => {
            if !e.is_a(Tag::Expr) {
                raise(
                    ErrorKind::AttributeError,
                    format!("'{}' object has no attribute 'expand'", e.class_name()),
                );
            }
            e.clone()
        }
        o => not_ported(format!("{o}._eval_expand_power_base")),
    }
}

/// The part of `collect` after its recursion into the args: `{generator:
/// coefficient}`.
fn collect_terms(expr: &Expr, syms: &[Expr], options: &CollectOptions<'_>) -> PyDict<Expr, Expr> {
    let syms: Vec<Expr> = syms.iter().map(expand_power_base_shallow).collect();
    let exact = options.exact != Exact::No;

    let mut expr = expr.clone();
    let mut order_term = None;
    if options.distribute_order_term {
        let patterns: Vec<Pattern> = syms.iter().cloned().map(Pattern::Expr).collect();
        order_term = get_o(&expr).filter(|o| !has(o, &patterns));
        if order_term.is_some() {
            expr = remove_o(&expr);
        }
    }

    let mut collected: PyDict<Expr, Vec<Expr>> = PyDict::new();
    let mut disliked = s::zero();
    for product in expr.add_args() {
        let product = expand_power_base_shallow(&product);
        let (c, nc) = product.args_cnc(false);
        let mut args = ordered(c);
        args.extend(nc);
        let mut terms: Vec<Term> = args.iter().map(parse_term).collect();
        let mut small_first = true;

        let mut found = false;
        for symbol in &syms {
            if symbol.is_cls(C::Derivative) && small_first {
                terms.reverse();
                small_first = false;
            }
            let Some((rest, elems, has_deriv)) = parse_expression(&terms, symbol, exact) else {
                continue;
            };
            if !yes(symbol.is_commutative()) {
                raise(
                    ErrorKind::AttributeError,
                    "Can not collect noncommutative symbol",
                );
            }
            // when there was derivative in current pattern we
            // will need to rebuild its expression from scratch
            let index = if !has_deriv {
                let margs = elems.iter().map(|t| pow(&t.base, &t.exponent()));
                mul(margs.collect())
            } else {
                make_expression(&elems)
            };
            let terms = expand_power_base_shallow(&make_expression(&rest));
            let index = expand_power_base_shallow(&index);
            collected.setdefault_with(index, Vec::new).push(terms);
            found = true;
            break;
        }
        if !found {
            // none of the patterns matched
            disliked = ops::add(&disliked, &product);
        }
    }
    // add terms now for each key
    let mut collected: PyDict<Expr, Expr> =
        collected.into_iter().map(|(k, v)| (k, add(v))).collect();
    if !disliked.is_cls(C::Zero) {
        collected.insert(s::one(), disliked);
    }
    for (_, val) in collected.iter_mut() {
        if let Some(o) = &order_term {
            *val = ops::add(val, o);
        }
        if let Some(func) = options.func {
            *val = func(val);
        }
    }
    collected
}

/// `make_expression(terms)`.
fn make_expression(terms: &[Term]) -> Expr {
    let product = terms.iter().map(|t| {
        let mut term = t.base.clone();
        if let Some((var, order)) = &t.deriv {
            for _ in 0..*order {
                term = crate::derivative::derivative(&term, std::slice::from_ref(var));
            }
        }
        if t.sym.is_none() && t.rat.is_cls(C::One) {
            term
        } else {
            pow(&term, &t.exponent())
        }
    });
    mul(product.collect())
}

/// `parse_derivative(deriv)`: the function under a tower of derivatives by
/// one variable, the variable and the order.
fn parse_derivative(deriv: &Expr) -> (Expr, Option<(Expr, i64)>) {
    // deriv.args = (expr, (x, n), ...); deriv.variables repeats x n times
    let variables = |d: &Expr| -> Vec<(Expr, i64)> {
        d.args()[1..]
            .iter()
            .map(|vc| {
                let n = vc
                    .args()
                    .get(1)
                    .and_then(Expr::as_int)
                    .and_then(Int::as_i64)
                    .unwrap_or_else(|| {
                        raise(
                            ErrorKind::TypeError,
                            "Cannot give expansion for symbolic count.",
                        )
                    });
                (vc.arg(0).clone(), n)
            })
            .collect()
    };
    let improve = || -> ! {
        raise(
            ErrorKind::NotImplementedError,
            "Improve MV Derivative support in collect",
        )
    };
    let one_variable = |d: &Expr| -> (Expr, i64) {
        let vars = variables(d);
        if vars.iter().any(|(x, _)| *x != vars[0].0) {
            improve();
        }
        (vars[0].0.clone(), vars.iter().map(|(_, n)| n).sum())
    };
    let (sym, mut order) = one_variable(deriv);
    let mut expr = deriv.arg(0).clone();
    while expr.is_cls(C::Derivative) {
        let (s0, n) = one_variable(&expr);
        if s0 != sym {
            break;
        }
        order += n;
        expr = expr.arg(0).clone();
    }
    (expr, Some((sym, order)))
}

/// `parse_term(expr)`: `(sexpr, rat_expo, sym_expo, deriv)`.
fn parse_term(expr: &Expr) -> Term {
    let mut t = Term {
        base: expr.clone(),
        rat: s::one(),
        sym: None,
        deriv: None,
    };
    // the exponent of E: a Rational, or a product with a Rational factor
    let exponential = |t: &mut Term, arg: &Expr| {
        if arg.is_Rational() {
            (t.base, t.rat) = (s::exp1(), arg.clone());
        } else if arg.is_Mul() {
            let (coeff, tail) = arg.as_coeff_Mul(true);
            (t.base, t.rat) = (crate::functions::exp(&tail), coeff);
        }
    };
    if expr.is_Pow() {
        let (base, exp) = (expr.arg(0), expr.arg(1));
        if base.is_cls(C::Derivative) {
            (t.base, t.deriv) = parse_derivative(base);
        } else {
            t.base = base.clone();
        }
        if base.is_cls(C::Exp1) {
            exponential(&mut t, exp);
        } else if exp.is_Number() {
            t.rat = exp.clone();
        } else {
            // (the coefficient is always a Number)
            let (coeff, tail) = exp.as_coeff_Mul(false);
            (t.rat, t.sym) = (coeff, Some(tail));
        }
    } else if expr.is_cls(C::Exp) {
        exponential(&mut t, expr.arg(0));
    } else if expr.is_cls(C::Derivative) {
        (t.base, t.deriv) = parse_derivative(expr);
    }
    t
}

/// `parse_expression(terms, pattern)`: the terms left over, the ones that
/// match the factors of `pattern`, and whether a derivative was seen.
/// (`common_expo` is computed but never used by SymPy.) `exact` is false
/// for SymPy's `exact is False` only.
fn parse_expression(
    terms: &[Term],
    pattern: &Expr,
    exact: bool,
) -> Option<(Vec<Term>, Vec<Term>, bool)> {
    let pattern = pattern.mul_args();
    if terms.len() < pattern.len() {
        // pattern is longer than matched product
        // so no chance for positive parsing result
        return None;
    }
    let pattern: Vec<Term> = pattern.iter().map(parse_term).collect();
    let mut terms: Vec<Option<Term>> = terms.iter().cloned().map(Some).collect();
    let mut elems = Vec::new();
    let mut has_deriv = false;

    for elem in &pattern {
        if elem.base.is_Number() && elem.rat.is_cls(C::One) && elem.sym.is_none() {
            // a constant is a match for everything
            continue;
        }
        let mut found = false;
        for slot in terms.iter_mut() {
            let Some(term) = slot.as_ref() else { continue };
            // keeping track of whether one of the terms had
            // a derivative or not as this will require rebuilding
            // the expression later
            if term.deriv.is_some() {
                has_deriv = true;
            }
            let sym_ok = || match (&term.sym, &elem.sym) {
                (None, None) => true,
                (Some(t), Some(e)) => t == e || t.match_(e).is_some(),
                _ => false,
            };
            if term.base.match_(&elem.base).is_some() && sym_ok() {
                // when exact, all fields of interest must match in every
                // detail
                if exact && (elem.rat != term.rat || elem.deriv != term.deriv) {
                    continue;
                }
                // found common term so remove it from the expression
                // and try to match next element in the pattern
                elems.extend(slot.take());
                found = true;
                break;
            }
        }
        if !found {
            // pattern element not found
            return None;
        }
    }
    Some((terms.into_iter().flatten().collect(), elems, has_deriv))
}

/// `rcollect(expr, *vars)`: recursively collects the sums in `expr`.
pub fn rcollect(expr: &Expr, vars: &[Expr]) -> Expr {
    let patterns: Vec<Pattern> = vars.iter().cloned().map(Pattern::Expr).collect();
    if expr.is_Atom() || !has(expr, &patterns) {
        return expr.clone();
    }
    let expr = expr.func(expr.args().iter().map(|a| rcollect(a, vars)).collect());
    if expr.is_Add() {
        collect(&expr, vars, None, false)
    } else {
        expr
    }
}

/// `x.is_Pow and x.exp.is_Rational and x.exp.q == 2`.
fn is_half_power(x: &Expr) -> bool {
    x.is_Pow() && x.arg(1).is_Rational() && x.arg(1).q() == Int::small(2)
}

/// The first steps of `collect_sqrt`: the content of `expr`, the rest, and
/// the rest with the terms of common square roots collected.
fn collect_roots(expr: &Expr) -> (Expr, Expr, Expr) {
    // this step will help to standardize any complex arguments
    // of sqrts
    let (coeff, expr) = expr.as_content_primitive(false, true);
    let mut vars: Vec<Expr> = Vec::new();
    for a in expr.add_args() {
        for m in a.args_cnc(true).0 {
            if m.is_number()
                && (is_half_power(&m) || m.is_cls(C::ImaginaryUnit))
                && !vars.contains(&m)
            {
                vars.push(m);
            }
        }
    }
    // we only want radicals, so exclude Number handling; in this case
    // d will be evaluated
    let d = collect_const(&expr, &vars, false);
    (coeff, expr, d)
}

/// `collect_sqrt(expr, evaluate=True)`: `expr` with the terms that have
/// common square roots collected together.
pub fn collect_sqrt(expr: &Expr) -> Expr {
    let (coeff, _, d) = collect_roots(expr);
    ops::mul(&coeff, &d)
}

/// `collect_sqrt(expr, evaluate=False)`: the terms, and how many of them
/// contain a square root.
pub fn collect_sqrt_terms(expr: &Expr) -> (Vec<Expr>, usize) {
    let (coeff, expr, d) = collect_roots(expr);
    let hit = expr != d;
    // make the evaluated args canonical
    let mut args = ordered(d.add_args());
    let mut nrad = 0;
    for m in &mut args {
        let radical = |ci: &Expr| is_half_power(ci) || ci.is_cls(C::ImaginaryUnit);
        if m.args_cnc(true).0.iter().any(radical) {
            nrad += 1;
        }
        *m = ops::mul(m, &coeff);
    }
    if !(hit || nrad > 0) {
        args = vec![add(args)];
    }
    (args, nrad)
}

/// `collect_abs(expr)`: `expr` with the arguments of multiple Abs in a term
/// collected under a single instance.
pub fn collect_abs(expr: &Expr) -> Expr {
    let e = replace_where(expr, &|x| x.is_Mul(), &collect_abs_term);
    replace_where(&e, &|x| x.is_Pow(), &collect_abs_term)
}

/// `_abs(mul)` in `collect_abs`.
fn collect_abs_term(term: &Expr) -> Expr {
    let (c, nc) = term.args_cnc(true);
    let mut a = Vec::new();
    let mut o = Vec::new();
    for i in c {
        if i.is_cls(C::Abs) {
            a.push(i.arg(0).clone());
        } else if i.is_Pow() && i.arg(0).is_cls(C::Abs) && yes(i.arg(1).is_real()) {
            a.push(ops::pow(i.arg(0).arg(0), i.arg(1)));
        } else {
            o.push(i);
        }
    }
    let inverted = |i: &Expr| i.is_Pow() && yes(i.arg(1).is_negative());
    if a.len() < 2 && !a.iter().any(inverted) {
        return term.clone();
    }
    let absarg = mul(a);
    let mut abs = call(C::Abs, vec![absarg.clone()]);
    if !abs.has_cls(C::Abs) {
        let mut args = vec![abs];
        args.extend(o);
        args.extend(nc);
        return mul(args);
    }
    if !abs.is_cls(C::Abs) {
        // reevaluate and make it unevaluated
        abs = call_with(C::Abs, vec![absarg], Some(false));
    }
    let mut args = vec![abs];
    args.extend(o);
    crate::compare::sort_args(&mut args);
    let commutative = nc.is_empty();
    args.extend(nc); // nc always go last
    crate::mul::from_args(args, Some(Some(commutative)))
}

/// `collect_const(expr, *vars, Numbers=numbers)`: a non-greedy collection
/// of terms with similar number coefficients in an Add. With no `vars`,
/// every number that occurs as a factor is tried.
pub fn collect_const(expr: &Expr, vars: &[Expr], numbers: bool) -> Expr {
    if !expr.is_Add() {
        return expr.clone();
    }
    let recurse = vars.is_empty();
    let mut vars = vars.to_vec();
    if recurse {
        for a in expr.args() {
            for m in a.mul_args() {
                if m.is_number() && !vars.contains(&m) {
                    vars.push(m);
                }
            }
        }
    }
    if !numbers {
        vars.retain(|v| !v.is_Number());
    }

    let mut expr = expr.clone();
    let mut vars = ordered(vars);
    // (a sum of coefficients is appended to the list being iterated)
    let mut index = 0;
    while let Some(v) = vars.get(index).cloned() {
        index += 1;
        let mut terms: PyDict<Expr, Vec<Expr>> = PyDict::new();
        let fv = Factors::from_expr(&v);
        for m in expr.add_args() {
            match divided_term(&m, &fv) {
                Some(q) => terms.setdefault_with(v.clone(), Vec::new).push(q),
                None => terms.setdefault_with(s::one(), Vec::new).push(m),
            }
        }

        let mut args = Vec::new();
        let mut hit = false;
        let mut uneval = false;
        for k in ordered(terms.keys().cloned().collect()) {
            let v = terms.get(&k).expect("a key").clone();
            if k.is_cls(C::One) {
                args.extend(v);
                continue;
            }
            let v = if v.len() > 1 {
                let v = add(v);
                hit = true;
                if recurse && v != expr {
                    vars.push(v.clone());
                }
                v
            } else {
                v[0].clone()
            };
            // be careful not to let uneval become True unless
            // it must be because it's going to be more expensive
            // to rebuild the expression as an unevaluated one
            if numbers && k.is_Number() && v.is_Add() {
                args.push(keep_coeff(&k, &v, true, true));
                uneval = true;
            } else {
                args.push(ops::mul(&k, &v));
            }
        }

        if hit {
            expr = if uneval {
                unevaluated_add(args)
            } else {
                add(args)
            };
            if !expr.is_Add() {
                break;
            }
        }
    }
    expr
}

/// `m` divided by the factors `fv` in `collect_const`, if they are true
/// factors of it: the division must not change an exponent from an Integer
/// to a non-Integer, e.g. 2/sqrt(2) -> sqrt(2).
fn divided_term(m: &Expr, fv: &Factors) -> Option<Expr> {
    let is_integer = |e: &Exponent| match e {
        Exponent::Expr(e) => e.is_Integer(),
        _ => raise(
            ErrorKind::AttributeError,
            "'int' object has no attribute 'is_Integer'",
        ),
    };
    let f = Factors::from_expr(m);
    let (q, r) = f.div(fv);
    if !r.is_one() {
        return None;
    }
    let changed = q.factors.iter().any(|(k, now)| {
        f.factors
            .get(k)
            .is_some_and(|was| is_integer(was) && !is_integer(now))
    });
    (!changed).then(|| q.as_expr())
}

// ---------------------------------------------------------------------------
// radsimp

/// `radsimp(expr, symbolic, max_terms)`: rationalizes the denominator by
/// removing square roots. SymPy's defaults are `true` and 4.
pub fn radsimp(expr: &Expr, symbolic: bool, max_terms: usize) -> Expr {
    radsimp_with(expr, symbolic, &MaxTerms::Count(max_terms))
}

/// `max_terms` of `radsimp`: a count, or a SymPy object that `nrad >
/// max_terms` compares with (a symbol makes that comparison raise).
#[derive(Clone)]
pub enum MaxTerms {
    Count(usize),
    Object(Expr),
}

impl MaxTerms {
    /// `nrad > max_terms`.
    fn exceeded(&self, nrad: usize) -> bool {
        match self {
            MaxTerms::Count(m) => nrad > *m,
            MaxTerms::Object(m) => crate::relational::lt(m, &Expr::integer(nrad as i64)).truthy(),
        }
    }
}

/// [`radsimp`] with any `max_terms`.
pub fn radsimp_with(expr: &Expr, symbolic: bool, max_terms: &MaxTerms) -> Expr {
    if !expr.is_a(Tag::Expr) {
        let args = expr.args().iter();
        return expr.func(args.map(|a| radsimp_with(a, symbolic, max_terms)).collect());
    }
    let max_terms = max_terms.clone();

    let (coeff, expr) = expr.as_coeff_Add(false);
    let expr = expr.normal();
    let old = fraction(&expr, false);
    let rationalizer = Rationalizer {
        symbolic,
        max_terms,
    };
    let (mut n, mut d) = fraction(&rationalizer.handle(&expr), false);
    if old != (n.clone(), d.clone()) {
        if !d.is_Atom() {
            let was = (n.clone(), d.clone());
            n = signsimp(&n, Some(false));
            d = signsimp(&d, Some(false));
            let u = Factors::from_expr(&unevaluated_mul(vec![n, inverse(&d)]));
            let powers = u.factors.iter().map(|(k, v)| ops::pow(k, &v.to_expr()));
            (n, d) = fraction(&unevaluated_mul(powers.collect()), false);
            if old == (n.clone(), d.clone()) {
                (n, d) = was;
            }
        }
        n = expand_mul(&n, true);
        if d.is_Number() || d.is_Add() {
            let u = unevaluated_mul(vec![n.clone(), inverse(&d)]);
            let (n2, d2) = fraction(&gcd_terms(&u, false, true, true), false);
            if d2.is_Number() || count_ops(&d2) <= count_ops(&d) {
                (n, d) = (signsimp(&n2, None), signsimp(&d2, None));
                if n.is_Mul() && n.arg(0).is_Number() {
                    n = n.func(n.args().to_vec());
                }
            }
        }
    }
    ops::add(&coeff, &unevaluated_mul(vec![n, inverse(&d)]))
}

/// The options of `radsimp` that its inner functions see.
struct Rationalizer {
    symbolic: bool,
    max_terms: MaxTerms,
}

impl Rationalizer {
    /// `ispow2(d)`: whether `d` is a power with the denominator 2 in its
    /// exponent.
    fn is_pow2(&self, d: &Expr) -> bool {
        d.is_Pow() && (is_half_power(d) || self.symbolic && denom(d.arg(1)) == Expr::integer(2))
    }

    /// `ispow2(d, log2=True)`: any power of 2 as the denominator.
    fn is_pow2_log2(&self, d: &Expr) -> bool {
        if !d.is_Pow() {
            return false;
        }
        if self.is_pow2(d) {
            return true;
        }
        let e = d.arg(1);
        let q = if e.is_Rational() {
            e.q()
        } else if self.symbolic {
            match denom(e) {
                d if d.is_Integer() => d.p(),
                _ => return false,
            }
        } else {
            return false;
        };
        // q != 1 and log(q, 2).is_Integer
        !q.is_one() && q == Int::small(2).pow(q.bit_length() - 1)
    }

    /// `handle(expr)`: first reduces to the case `expr = 1/d`, where `d` is
    /// an Add or `base**(p/2)`, by calling itself on each piece.
    fn handle(&self, expr: &Expr) -> Expr {
        if expr.is_Atom() {
            return expr.clone();
        }
        if !expr.is_a(Tag::Expr) {
            return self.handle_args(expr);
        }

        let (n, d) = fraction(expr, false);
        if d.is_Atom() && n.is_Atom() {
            return expr.clone();
        } else if !n.is_Atom() {
            let n = self.handle_args(&n);
            return unevaluated_mul(vec![n, self.handle(&inverse(&d))]);
        } else if !n.is_cls(C::One) {
            return unevaluated_mul(vec![n, self.handle(&inverse(&d))]);
        } else if d.is_Mul() {
            let args = d.args().iter();
            return unevaluated_mul(args.map(|d| self.handle(&inverse(d))).collect());
        }

        // By this step, expr is 1/d, and d is not a mul.
        if !self.symbolic && !d.free_symbols().is_empty() {
            return expr.clone();
        }

        if self.is_pow2(&d) {
            let d2 = ops::pow(&sqrtdenest(&sqrt(d.arg(0)), 3), &numer(d.arg(1)));
            if d2 != d {
                return self.handle(&inverse(&d2));
            }
        } else if d.is_Pow() && (yes(d.arg(1).is_integer()) || yes(d.arg(0).is_positive())) {
            // (1/d**i) = (1/d)**i
            return ops::pow(&self.handle(&inverse(d.arg(0))), d.arg(1));
        }

        if !(d.is_Add() || self.is_pow2(&d)) {
            return inverse(&self.handle_args(&d));
        }

        self.rationalize(expr, n, &d)
    }

    /// `expr.func(*[handle(a) for a in expr.args])`.
    fn handle_args(&self, expr: &Expr) -> Expr {
        expr.func(expr.args().iter().map(|a| self.handle(a)).collect())
    }

    /// The last part of `handle`: `1/d` treating `d` as an Add (though it
    /// may not be), for `expr = n/d`.
    fn rationalize(&self, expr: &Expr, mut n: Expr, d: &Expr) -> Expr {
        // flatten it and collect radicals after checking for special
        // conditions
        let mut d = mexpand(d);

        // did it change?
        if d.is_Atom() {
            return inverse(&d);
        }

        // is it a number that might be handled easily?
        if d.is_number()
            && let Some(number) = equal_simple_rational(&d)
        {
            return inverse(&number);
        }

        loop {
            // collect similar terms
            let rterms = self.radical_terms(&d);
            let nrad = rterms.len() - usize::from(rterms[0].0.is_cls(C::One));
            if nrad < 1 {
                break;
            } else if self.max_terms.exceeded(nrad) {
                // there may have been invalid operations leading to this point
                // so don't keep changes, e.g. this expression is troublesome
                // in collecting terms so as not to raise the issue of 2834:
                // r = sqrt(sqrt(5) + 5)
                // eq = 1/(sqrt(5)*r + 2*sqrt(5)*sqrt(-sqrt(5) + 5) + 5*r)
                return expr.clone();
            }
            if rterms.len() > 4 {
                // in general, only 4 terms can be removed with repeated squaring
                // but other considerations can guide selection of radical terms
                // so that radicals are removed
                let rational = |(x, y): &(Expr, Expr)| x.is_Integer() && square(y).is_Rational();
                if !rterms.iter().all(rational) {
                    // is there anything else that might be attempted?
                    return expr.clone();
                }
                let args = rterms.iter().map(|(x, y)| ops::mul(&sqrt(x), y));
                let den = crate::add::from_args(args.collect(), None);
                let (nd, dd) = rad_rationalize(&s::one(), &den);
                n = ops::mul(&n, &nd);
                d = dd;
                break;
            }
            let num = powsimp(&multiplier(&rterms), Combine::All);
            n = ops::mul(&n, &num);
            d = ops::mul(&d, &num);
            d = powdenest_with(&mexpand(&d), self.symbolic, false);
            if [s::zero(), s::nan(), s::complex_infinity()]
                .iter()
                .any(|i| d.has(i))
            {
                return expr.clone();
            }
            if d.is_Atom() {
                break;
            }
        }
        unevaluated_mul(vec![n, inverse(&d)])
    }

    /// `rterms`: the radicands in the terms of `d`, with the coefficient of
    /// each: `[(sqrt arg, coeff), ... ]`.
    fn radical_terms(&self, d: &Expr) -> Vec<(Expr, Expr)> {
        let mut collected: PyDict<Vec<Expr>, Vec<Expr>> = PyDict::new();
        for m in d.add_args() {
            let mut p2 = Vec::new();
            let mut other = Vec::new();
            for i in m.mul_args() {
                if self.is_pow2_log2(&i) {
                    p2.push(if i.arg(1).is_cls(C::Half) {
                        i.arg(0).clone()
                    } else {
                        ops::pow(i.arg(0), &ops::mul(&Expr::integer(2), i.arg(1)))
                    });
                } else if i.is_cls(C::ImaginaryUnit) {
                    p2.push(s::negative_one());
                } else {
                    other.push(i);
                }
            }
            collected
                .setdefault_with(ordered(p2), Vec::new)
                .push(mul(other));
        }
        // list(ordered(list(collected.items()))), each item sorted as the
        // tuple of its radicands and its coefficients
        let tuple = |args: Vec<Expr>| crate::construct::raw(C::Tuple, args);
        let items = collected
            .into_iter()
            .map(|(k, v)| tuple(vec![tuple(k), tuple(v)]));
        ordered(items.collect())
            .iter()
            .map(|t| (mul(t.arg(0).args().to_vec()), add(t.arg(1).args().to_vec())))
            .collect()
    }
}

/// `nsimplify(d)`, for the one use `radsimp` has for it: the Number it
/// gives if that is equal to the number `d`.
///
/// `nsimplify` looks for relations with coefficients below 1000, a fraction
/// first, and only a `d` that is rational can pass `_d.equals(d)`. So a `d`
/// that is no fraction of moderate size to 45 digits has none, and nothing
/// is searched for.
fn equal_simple_rational(d: &Expr) -> Option<Expr> {
    let value = crate::evalf::evalf(d, 60);
    let candidate = if value.is_Float() {
        nearby_fraction(&crate::numbers::float_to_rational(&value))?
    } else if value.is_cls(C::Zero) {
        value
    } else {
        return None;
    };
    let limit = Int::small(1000);
    if candidate.p().abs() < limit && candidate.q() < limit && is_radical_number(d) {
        return Some(candidate);
    }
    let found = crate::polyhooks::nsimplify(d);
    (found.is_Number() && crate::polyhooks::equals(&found, d) == Some(true)).then_some(found)
}

/// Whether `e` is made of Rationals with sums, products and rational powers:
/// `Expr.equals` can decide for these whether they are a given Rational.
fn is_radical_number(e: &Expr) -> bool {
    e.is_Rational()
        || (e.is_Add() || e.is_Mul()) && e.args().iter().all(is_radical_number)
        || e.is_Pow() && e.arg(1).is_Rational() && is_radical_number(e.arg(0))
}

/// The fraction with a denominator below `10**15` that differs from `x` by
/// less than `10**-45`, found among the convergents of `x`.
fn nearby_fraction(x: &Expr) -> Option<Expr> {
    let (p, q) = (x.p(), x.q());
    let limit = Int::small(10).pow(15);
    let precision = Int::small(10).pow(45);
    let (mut a, mut b) = (p.clone(), q.clone());
    let (mut h, mut h1) = (Int::ONE, Int::ZERO);
    let (mut k, mut k1) = (Int::ZERO, Int::ONE);
    while !b.is_zero() {
        let (t, r) = a.div_mod(&b).expect("b is not zero");
        (h, h1) = (&(&t * &h) + &h1, h);
        (k, k1) = (&(&t * &k) + &k1, k);
        if k > limit {
            return None;
        }
        // |p/q - h/k| < 10**-45
        let error = (&(&p * &k) - &(&h * &q)).abs();
        if &error * &precision < &k * &q {
            return Some(Expr::rational(h, k));
        }
        (a, b) = (b, r);
    }
    None
}

/// `_num(rterms)`: the multiplier that will simplify the expression
/// described by `rterms`.
fn multiplier(rterms: &[(Expr, Expr)]) -> Expr {
    let symbols = |names: [&str; 4]| names.map(crate::symbol::symbol);
    let small = symbols(["a", "b", "c", "d"]);
    let capital = symbols(["A", "B", "C", "D"]);
    let mut reps: PyDict<Expr, Expr> = PyDict::new();
    for (i, (radicand, coeff)) in rterms.iter().enumerate().take(4) {
        reps.insert(capital[i].clone(), radicand.clone());
        reps.insert(small[i].clone(), coeff.clone());
    }
    let [a, b, c, d] = &small;
    let [ca, cb, cc, cd] = &capital;

    // Python's operators, left to right
    let product = |args: &[&Expr]| {
        let first = args[0].clone();
        args[1..].iter().fold(first, |acc, x| ops::mul(&acc, x))
    };
    let term = |radicand: &Expr, coeff: &Expr| ops::mul(&sqrt(radicand), coeff);
    let power = |x: &Expr, n: i64| ops::pow(x, &Expr::integer(n));
    let two = Expr::integer(2);
    let template = match rterms.len() {
        1 => return sqrt(&rterms[0].0),
        2 => ops::sub(&term(ca, a), &term(cb, b)),
        3 => {
            let first = ops::sub(&ops::add(&term(ca, a), &term(cb, b)), &term(cc, c));
            let mut second = product(&[&two, &sqrt(ca), &sqrt(cb), a, b]);
            second = ops::sub(&second, &ops::mul(ca, &power(a, 2)));
            second = ops::sub(&second, &ops::mul(cb, &power(b, 2)));
            second = ops::add(&second, &ops::mul(cc, &power(c, 2)));
            ops::mul(&first, &second)
        }
        4 => {
            let mut first = ops::add(&term(ca, a), &term(cb, b));
            first = ops::sub(&first, &term(cc, c));
            first = ops::sub(&first, &term(cd, d));

            let mut second = product(&[&two, &sqrt(ca), &sqrt(cb), a, b]);
            second = ops::sub(&second, &ops::mul(ca, &power(a, 2)));
            second = ops::sub(&second, &ops::mul(cb, &power(b, 2)));
            second = ops::sub(&second, &product(&[&two, &sqrt(cc), &sqrt(cd), c, d]));
            second = ops::add(&second, &ops::mul(cc, &power(c, 2)));
            second = ops::add(&second, &ops::mul(cd, &power(d, 2)));

            let fourth = |x: &Expr, y: &Expr| ops::mul(&power(x, 2), &power(y, 4));
            let mixed = |x1: &Expr, x2: &Expr, y1: &Expr, y2: &Expr| {
                product(&[&two, x1, x2, &power(y1, 2), &power(y2, 2)])
            };
            let roots = [sqrt(ca), sqrt(cb), sqrt(cc), sqrt(cd)];
            let [ra, rb, rc, rd] = &roots;
            let mut third = product(&[&Expr::integer(-8), ra, rb, rc, rd, a, b, c, d]);
            third = ops::add(&third, &fourth(ca, a));
            third = ops::sub(&third, &mixed(ca, cb, a, b));
            third = ops::sub(&third, &mixed(ca, cc, a, c));
            third = ops::sub(&third, &mixed(ca, cd, a, d));
            third = ops::add(&third, &fourth(cb, b));
            third = ops::sub(&third, &mixed(cb, cc, b, c));
            third = ops::sub(&third, &mixed(cb, cd, b, d));
            third = ops::add(&third, &fourth(cc, c));
            third = ops::sub(&third, &mixed(cc, cd, c, d));
            third = ops::add(&third, &fourth(cd, d));
            ops::mul(&ops::mul(&first, &second), &third)
        }
        _ => raise(ErrorKind::NotImplementedError, ""),
    };
    template.xreplace(&reps)
}

/// `rad_rationalize(num, den)`: rationalizes `num/den` by removing square
/// roots in the denominator; both are sums of terms whose squares are
/// positive rationals.
pub fn rad_rationalize(num: &Expr, den: &Expr) -> (Expr, Expr) {
    let (mut num, mut den) = (num.clone(), den.clone());
    while den.is_Add() {
        let (g, a, b) = split_surds(&den);
        let a = ops::mul(&a, &sqrt(&g));
        num = mexpand(&ops::mul(&ops::sub(&a, &b), &num));
        den = mexpand(&ops::sub(&square(&a), &square(&b)));
    }
    (num, den)
}

/// `hints.get('exact', False)` for `fraction`, and `hints` with `name` on.
fn expand_part(expr: &Expr, name: &str, deep: bool, hints: &Hints) -> Expr {
    let mut hints = hints.clone();
    hints.set(name, HintValue::Bool(true));
    expr.expand(deep, &hints)
}

/// `fraction_expand(expr, deep=deep, **hints)`, also `expand_fraction`.
pub fn fraction_expand(expr: &Expr, deep: bool, hints: &Hints) -> Expr {
    expand_part(expr, "frac", deep, hints)
}

/// `numer_expand(expr, deep=deep, **hints)`, also `expand_numer`.
pub fn numer_expand(expr: &Expr, deep: bool, hints: &Hints) -> Expr {
    // default matches fraction's default
    let (a, b) = fraction(expr, hints.is_set("exact"));
    ops::div(&expand_part(&a, "numer", deep, hints), &b)
}

/// `denom_expand(expr, deep=deep, **hints)`, also `expand_denom`.
pub fn denom_expand(expr: &Expr, deep: bool, hints: &Hints) -> Expr {
    // default matches fraction's default
    let (a, b) = fraction(expr, hints.is_set("exact"));
    ops::div(&a, &expand_part(&b, "denom", deep, hints))
}

/// `split_surds(expr)`: `(g, a, b)` for a sum of terms whose squares are
/// positive rationals: `expr = sqrt(g)*a + b`, where the squared surds of
/// the terms in `sqrt(g)*a` have the gcd `g` and those of `b` are prime
/// with `g`.
pub fn split_surds(expr: &Expr) -> (Expr, Expr, Expr) {
    let mut args = expr.args().to_vec();
    crate::compare::sorted_default(&mut args);
    let coeff_muls: Vec<(Expr, Expr)> = args.iter().map(|x| x.as_coeff_Mul(false)).collect();
    let mut surds: Vec<Expr> = coeff_muls
        .iter()
        .filter(|(_, x)| x.is_Pow())
        .map(|(_, x)| square(x))
        .collect();
    crate::compare::sorted_default(&mut surds);
    let (g, b1, b2) = split_gcd(&surds);
    let mut g2 = g.clone();
    if b2.is_empty() && b1.len() >= 2 {
        let mut b1n: Vec<Expr> = b1.iter().map(|x| ops::div(x, &g)).collect();
        b1n.retain(|x| !x.is_cls(C::One));
        // only a common factor has been factored; split again
        // (what else this split gives is not used)
        g2 = ops::mul(&g, &split_gcd(&b1n).0);
    }
    let mut a1v = Vec::new();
    let mut a2v = Vec::new();
    for (c, x) in &coeff_muls {
        if x.is_Pow() && x.arg(1).is_cls(C::Half) && b1.contains(x.arg(0)) {
            a1v.push(ops::mul(c, &sqrt(&ops::div(x.arg(0), &g2))));
        } else {
            a2v.push(ops::mul(c, x));
        }
    }
    (g2, add(a1v), add(a2v))
}

/// `_split_gcd(*a)`: `(g, a1, a2)` where `g = gcd(a1)` and the elements of
/// `a2` are not divisible by `g`.
pub fn split_gcd(a: &[Expr]) -> (Expr, Vec<Expr>, Vec<Expr>) {
    let Some((first, rest)) = a.split_first() else {
        raise(ErrorKind::IndexError, "tuple index out of range");
    };
    let mut g = first.clone();
    let mut b1 = vec![g.clone()];
    let mut b2 = Vec::new();
    for x in rest {
        let zero = g.is_cls(C::Zero) || x.is_cls(C::Zero);
        // (Rational.gcd says 0 for a 0, the gcd of polytools does not)
        let g1 = if g.is_Rational() && x.is_Rational() && !zero {
            number_gcd(&g, x)
        } else {
            crate::polyhooks::gcd(&g, x)
        };
        if g1.is_cls(C::One) {
            b2.push(x.clone());
        } else {
            g = g1;
            b1.push(x.clone());
        }
    }
    (g, b1, b2)
}
