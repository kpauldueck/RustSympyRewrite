//! The helpers from `sympy.simplify` and `sympy.core.function` that the
//! pattern matcher calls: `count_ops` and `_coeff_isneg`
//! (`core/function.py`), `signsimp` (`simplify/simplify.py`) with `sub_pre`
//! and `sub_post` (`simplify/cse_opts.py`), and `collect`
//! (`simplify/radsimp.py`).

use rsympy_num::Int;

use crate::basic::{Pattern, atoms, xreplace};
use crate::compare::{ordered, sorted_default};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::exprtools::fraction;
use crate::generated::{ClassId as C, Method, Tag};
use crate::matching::replace_where;
use crate::numbers::s;
use crate::ops;
use crate::py::PyDict;
use crate::traversal::{Keys, preorder_traversal};

/// `_coeff_isneg(a)`: whether the leading Number of `a` is negative.
pub fn coeff_isneg(a: &Expr) -> bool {
    let a = if a.is_Mul() { a.arg(0) } else { a };
    a.is_Number() && a.is_extended_negative() == Some(true)
}

// ---------------------------------------------------------------------------
// count_ops

/// The sum `count_ops` builds: each operation's Symbol name and how often
/// it occurs, in the order SymPy appends them.
#[derive(Default)]
struct Ops(PyDict<String, i64>);

impl Ops {
    fn push(&mut self, name: &str) {
        self.push_n(name, 1);
    }

    fn push_n(&mut self, name: &str, n: i64) {
        *self.0.setdefault_with(name.to_string(), || 0) += n;
    }

    fn extend(&mut self, other: Ops) {
        for (k, n) in other.0 {
            self.push_n(&k, n);
        }
    }

    /// `sum(int((a.args or [1])[0]) for a in Add.make_args(ops))`: the sum
    /// of the coefficients.
    fn total(&self) -> i64 {
        self.0.values().sum()
    }
}

/// `count_ops(expr)`: how many operations `expr` has.
pub fn count_ops(expr: &Expr) -> i64 {
    count(expr).total()
}

/// `count_ops(expr, visual=True)`: the operations as a sum of Symbols
/// (`ADD + 2*MUL`).
pub fn count_ops_visual(expr: &Expr) -> Expr {
    let terms = count(expr)
        .0
        .into_iter()
        .map(|(name, n)| ops::mul(&Expr::integer(n), &crate::symbol::symbol(&name)))
        .collect();
    crate::add::add(terms)
}

fn count(expr: &Expr) -> Ops {
    let mut out = Ops::default();
    if expr.is_a(Tag::Expr) && !expr.is_Relational() {
        count_expr(expr, &mut out);
    } else if matches!(expr.cls(), C::Tuple | C::FiniteSet | C::EmptySet) {
        // iterable(expr)
        for i in expr.args() {
            out.extend(count(i));
        }
    } else if matches!(expr.cls(), C::Union | C::Intersection | C::Complement) {
        not_ported(format!("count_ops of a {}", expr.class_name()));
    } else if expr.is_Relational() || expr.is_a(Tag::BooleanFunction) {
        for arg in expr.args() {
            out.extend(count(arg));
        }
        // func_name(expr, short=True).upper()
        let name = match expr.cls() {
            C::GreaterThan => "GE".to_string(),
            C::StrictGreaterThan => "GT".to_string(),
            C::LessThan => "LE".to_string(),
            C::StrictLessThan => "LT".to_string(),
            C::Equality => "EQ".to_string(),
            C::Unequality => "NE".to_string(),
            _ => expr.class_name().to_uppercase(),
        };
        out.push(&name);
    } else {
        // it's Basic not isinstance(expr, Expr)
        let mut args = vec![expr.clone()];
        while let Some(a) = args.pop() {
            if !a.args().is_empty() {
                let o = a.class_name().to_uppercase();
                let n = if a.is_Boolean() {
                    a.args().len() as i64 - 1
                } else {
                    1
                };
                out.push_n(&o, n);
                args.extend(a.args().iter().cloned());
            }
        }
    }
    out
}

/// The branch of `count_ops` for an Expr.
fn count_expr(expr: &Expr, out: &mut Ops) {
    let mut args = vec![expr.clone()];
    while let Some(mut a) = args.pop() {
        // if the following fails because the object is
        // not Basic type, then the object should be fixed
        // since it is the intention that all args of Basic
        // should themselves be Basic
        if a.is_Rational() {
            // -1/3 = NEG + DIV
            if !a.is_cls(C::One) {
                if a.p().is_negative() {
                    out.push("NEG");
                }
                if !a.q().is_one() {
                    out.push("DIV");
                }
                continue;
            }
        } else if a.is_Mul() {
            if coeff_isneg(&a) {
                out.push("NEG");
                a = if a.arg(0).is_cls(C::NegativeOne) {
                    crate::mul::as_two_terms(&a).1
                } else {
                    ops::neg(&a)
                };
            }
            let (n, d) = fraction(&a, false);
            if n.is_Integer() {
                out.push("DIV");
                if n.p() < Int::ZERO {
                    out.push("NEG");
                }
                args.push(d);
                continue; // won't be -Mul but could be Add
            } else if !d.is_cls(C::One) {
                if !d.is_Integer() {
                    args.push(d);
                }
                out.push("DIV");
                args.push(n);
                continue; // could be -Mul
            }
        } else if a.is_Add() {
            let aargs = a.args();
            let mut negs = 0;
            for (i, ai) in aargs.iter().enumerate() {
                if coeff_isneg(ai) {
                    negs += 1;
                    args.push(ops::neg(ai));
                    if i > 0 {
                        out.push("SUB");
                    }
                } else {
                    args.push(ai.clone());
                    if i > 0 {
                        out.push("ADD");
                    }
                }
            }
            if negs == aargs.len() {
                // -x - y = NEG + SUB
                out.push("NEG");
            } else if coeff_isneg(&aargs[0]) {
                // -x + y = SUB, but already recorded ADD
                out.push("SUB");
                out.push_n("ADD", -1);
            }
            continue;
        }
        if a.is_Pow() && a.arg(1).is_cls(C::NegativeOne) {
            out.push("DIV");
            args.push(a.arg(0).clone()); // won't be -Mul but could be Add
            continue;
        }
        if a.is_cls(C::Exp1) {
            out.push("EXP");
            continue;
        }
        if a.is_Pow() && a.arg(0).is_cls(C::Exp1) {
            out.push("EXP");
            args.push(a.arg(1).clone());
            continue;
        }
        if a.is_Mul() || a.is_a(Tag::LatticeOp) {
            // count the args
            out.push_n(&a.class_name().to_uppercase(), a.args().len() as i64 - 1);
        } else if !a.args().is_empty()
            && (a.is_Pow()
                || a.is_Function()
                || matches!(a.cls(), C::Derivative | C::Integral | C::Sum))
        {
            // if it's not in the list above we don't
            // consider a.func something to count, e.g.
            // Tuple, MatrixSymbol, etc...
            let name = a.class_name().to_uppercase();
            if a.is_a(Tag::AppliedUndef) {
                out.push(&format!("FUNC_{name}"));
            } else {
                out.push(&name);
            }
        }

        if !a.is_Symbol() {
            args.extend(a.args().iter().cloned());
        }
    }
}

// ---------------------------------------------------------------------------
// signsimp

/// `sub_pre(e)`: replaces `y - x` with `-(x - y)` if -1 can be extracted
/// from `y - x`.
fn sub_pre(e: &Expr) -> Expr {
    let add = [Pattern::Class(C::Add)];
    // replacing Add, A, from which -1 can be extracted with -1*-A
    // (`atoms` gives a set; only the contents of `reps` and `ignore`
    // matter, so its order does not)
    let mut reps: PyDict<Expr, Expr> = PyDict::new();
    let mut ignore: Vec<Expr> = Vec::new();
    for a in atoms(e, &add) {
        if !a.could_extract_minus_sign() {
            continue;
        }
        let na = ops::neg(&a);
        if na.is_Mul() {
            // e.g. MatExpr
            ignore.push(a);
            continue;
        }
        let v = crate::mul::from_args(vec![s::negative_one(), na], None);
        reps.insert(a, v);
    }

    let e = xreplace(e, &reps);

    // repeat again for persisting Adds but mark these with a leading 1, -1
    // e.g. y - x -> 1*-1*(x - y)
    let mut negs: PyDict<Expr, Expr> = PyDict::new();
    let mut adds = atoms(&e, &add);
    sorted_default(&mut adds);
    for a in adds {
        if ignore.contains(&a) {
            continue;
        }
        if let Some(v) = reps.get(&a) {
            negs.insert(a, v.clone());
        } else if a.could_extract_minus_sign() {
            let v = vec![s::one(), s::negative_one(), ops::neg(&a)];
            negs.insert(a, crate::mul::from_args(v, None));
        }
    }
    xreplace(&e, &negs)
}

/// `sub_post(e)`: replaces `1*-1*x` with `-x`.
fn sub_post(e: &Expr) -> Expr {
    let mut replacements: Vec<(Expr, Expr)> = Vec::new();
    for node in preorder_traversal(e, Keys::None) {
        if node.is_Mul() && node.arg(0).is_cls(C::One) && node.arg(1).is_cls(C::NegativeOne) {
            let rest = crate::mul::from_args(node.args()[2..].to_vec(), None);
            replacements.push((node, ops::neg(&rest)));
        }
    }
    let mut e = e.clone();
    for (node, replacement) in replacements {
        e = xreplace(&e, &[(node, replacement)].into_iter().collect());
    }
    e
}

/// `signsimp(expr)`: makes every Add in `expr` canonical with respect to
/// sign (`global_parameters.evaluate` picks `evaluate`).
pub fn signsimp(expr: &Expr) -> Expr {
    signsimp_with(expr, crate::ctx::evaluate())
}

/// `signsimp(expr, evaluate=evaluate)`.
pub fn signsimp_with(expr: &Expr, evaluate: bool) -> Expr {
    let atomic = |e: &Expr| !(e.is_a(Tag::Expr) || e.is_a(Tag::Relational)) || e.is_Atom();
    if atomic(expr) {
        return expr.clone();
    }
    // get rid of an pre-existing unevaluation regarding sign
    let unneg = |e: &Expr| {
        replace_where(e, &|x| x.is_Mul() && ops::neg(&ops::neg(x)) != *x, &|x| {
            ops::neg(&ops::neg(x))
        })
    };
    let e = sub_post(&sub_pre(&unneg(expr)));
    if atomic(&e) {
        return e;
    }
    if e.is_Add() {
        // signsimp(a) for the args: with the default `evaluate`
        let rv = e.func(e.args().iter().map(signsimp).collect());
        if !evaluate && rv.is_Add() && rv.could_extract_minus_sign() {
            return crate::mul::mul_with(vec![s::negative_one(), ops::neg(&rv)], false);
        }
        return rv;
    }
    if evaluate { unneg(&e) } else { e }
}

// ---------------------------------------------------------------------------
// collect

/// `parse_term`'s result: base, rational exponent, symbolic exponent and
/// derivative `(variable, order)`.
#[derive(Clone)]
struct Term {
    base: Expr,
    rat: Expr,
    sym: Option<Expr>,
    deriv: Option<(Expr, i64)>,
}

/// `collect(expr, syms, evaluate=evaluate, exact=exact)`: the terms of
/// `expr` collected by the powers of `syms`, tried in order. `evaluate`
/// defaults to `global_parameters.evaluate`.
///
/// Ported for `syms` that are Symbols, negated Symbols or expressions with
/// Wilds; anything else goes through `assumptions(expr)` in SymPy.
pub fn collect(expr: &Expr, syms: &[Expr], evaluate: Option<bool>, exact: bool) -> Expr {
    if !evaluate.unwrap_or_else(crate::ctx::evaluate) {
        // the dict collect returns; only `_matches_commutative` and the
        // like call it under evaluate(False), and they need an Expr
        not_ported("collect(evaluate=False) used as an expression");
    }
    collect_check_syms(syms);
    collect_evaluated(expr, syms, exact)
}

/// `collect(expr, syms, evaluate=False, exact=exact)`: the dict of
/// generators and collected coefficients.
pub fn collect_dict(expr: &Expr, syms: &[Expr], exact: bool) -> PyDict<Expr, Expr> {
    collect_check_syms(syms);
    collect_terms(expr, syms, exact)
}

fn collect_check_syms(syms: &[Expr]) {
    // replace syms[i] if it is not x, -x or has Wild symbols
    for x in syms {
        if !(x.is_Symbol() || ops::neg(x).is_Symbol() || x.has_cls(C::Wild)) {
            not_ported("collect on something that is not a Symbol (needs assumptions(expr))");
        }
    }
}

/// `expr.getO()`, for expressions without an Order.
fn no_order(expr: &Expr) {
    if expr.is_Order() || expr.is_Add() && expr.args().iter().any(Expr::is_Order) {
        not_ported("collect with an Order term");
    }
}

fn collect_evaluated(expr: &Expr, syms: &[Expr], exact: bool) -> Expr {
    let mut expr = expr.clone();
    if expr.is_Add() {
        no_order(&expr);
        let args = expr
            .args()
            .iter()
            .map(|a| collect_evaluated(a, syms, exact))
            .collect();
        expr = ops::add(&expr.func(args), &s::zero());
    } else if expr.is_Mul() {
        let args = expr
            .args()
            .iter()
            .map(|t| collect_evaluated(t, syms, exact))
            .collect();
        return expr.func(args);
    } else if expr.is_Pow() {
        let b = collect_evaluated(expr.arg(0), syms, exact);
        return crate::power::pow(&b, expr.arg(1));
    }
    let collected = collect_terms(&expr, syms, exact);
    crate::add::add(
        collected
            .iter()
            .map(|(key, val)| ops::mul(key, val))
            .collect(),
    )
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
fn collect_terms(expr: &Expr, syms: &[Expr], exact: bool) -> PyDict<Expr, Expr> {
    let syms: Vec<Expr> = syms.iter().map(expand_power_base_shallow).collect();
    no_order(expr);

    let mut collected: PyDict<Expr, Vec<Expr>> = PyDict::new();
    let mut disliked = s::zero();
    for product in expr.add_args() {
        let product = expand_power_base_shallow(&product);
        let (c, nc) = product.args_cnc(false);
        let mut args = ordered(c);
        args.extend(nc);
        let terms: Vec<Term> = args.iter().map(parse_term).collect();

        let mut found = false;
        for symbol in &syms {
            // (a Derivative among syms is not a Symbol: see
            // collect_check_syms)
            let Some((rest, elems, has_deriv)) = parse_expression(&terms, symbol, exact) else {
                continue;
            };
            if symbol.is_commutative() != Some(true) {
                raise(
                    ErrorKind::AttributeError,
                    "Can not collect noncommutative symbol",
                );
            }
            // when there was derivative in current pattern we
            // will need to rebuild its expression from scratch
            let index = if !has_deriv {
                let margs = elems
                    .iter()
                    .map(|t| {
                        let e = match &t.sym {
                            None => t.rat.clone(),
                            Some(sym) => ops::mul(&t.rat, sym),
                        };
                        crate::power::pow(&t.base, &e)
                    })
                    .collect();
                crate::mul::mul(margs)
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
    let mut collected: PyDict<Expr, Expr> = collected
        .into_iter()
        .map(|(k, v)| (k, crate::add::add(v)))
        .collect();
    if !disliked.is_cls(C::Zero) {
        collected.insert(s::one(), disliked);
    }
    collected
}

/// `make_expression(terms)`.
fn make_expression(terms: &[Term]) -> Expr {
    let product = terms
        .iter()
        .map(|t| {
            if t.deriv.is_some() {
                not_ported("collect: rebuilding a Derivative");
            }
            match &t.sym {
                None if t.rat.is_cls(C::One) => t.base.clone(),
                None => crate::power::pow(&t.base, &t.rat),
                Some(sym) => crate::power::pow(&t.base, &ops::mul(&t.rat, sym)),
            }
        })
        .collect();
    crate::mul::mul(product)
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
/// (`common_expo` is computed but never used by SymPy.)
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
