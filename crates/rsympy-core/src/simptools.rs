//! The helpers from `sympy.simplify` and `sympy.core.function` that the
//! pattern matcher calls: `count_ops` and `_coeff_isneg`
//! (`core/function.py`), and `collect`
//! (`simplify/radsimp.py`).

use rsympy_num::Int;

use crate::compare::ordered;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::exprtools::fraction;
use crate::facts::Fact;
use crate::generated::{ClassId as C, Method, Tag};
use crate::numbers::s;
use crate::ops;
use crate::py::PyDict;
use crate::symbol::dummy;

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
    } else if expr.is_cls(C::Dict) {
        for i in expr.args().iter().flat_map(|kv| kv.args()) {
            out.extend(count(i));
        }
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
/// `syms` that are not Symbols, negated Symbols or expressions with Wilds
/// are replaced by Dummies first, as in SymPy.
pub fn collect(expr: &Expr, syms: &[Expr], evaluate: Option<bool>, exact: bool) -> Expr {
    if !evaluate.unwrap_or_else(crate::ctx::evaluate) {
        // the dict collect returns; only `_matches_commutative` and the
        // like call it under evaluate(False), and they need an Expr
        not_ported("collect(evaluate=False) used as an expression");
    }
    match collect_mask(expr, syms) {
        Some((e, syms, urep)) => collect_evaluated(&e, &syms, None, exact).xreplace(&urep),
        None => collect_evaluated(expr, syms, None, exact),
    }
}

/// `collect(expr, syms, func=func, evaluate=True)`: `func` is applied to
/// each collected coefficient.
pub fn collect_func(expr: &Expr, syms: &[Expr], func: CoeffFunc<'_>) -> Expr {
    match collect_mask(expr, syms) {
        Some((e, syms, urep)) => collect_evaluated(&e, &syms, Some(func), false).xreplace(&urep),
        None => collect_evaluated(expr, syms, Some(func), false),
    }
}

/// The `func` of `collect`.
pub type CoeffFunc<'a> = &'a dyn Fn(&Expr) -> Expr;

/// `collect(expr, syms, evaluate=False, exact=exact)`: the dict of
/// generators and collected coefficients.
pub fn collect_dict(expr: &Expr, syms: &[Expr], exact: bool) -> PyDict<Expr, Expr> {
    match collect_mask(expr, syms) {
        Some((e, syms, urep)) => collect_terms(&e, &syms, exact)
            .iter()
            .map(|(k, v)| (k.xreplace(&urep), v.xreplace(&urep)))
            .collect(),
        None => collect_terms(expr, syms, exact),
    }
}

/// Replaces each of `syms` that is not `x`, `-x` or has Wild symbols by a
/// Dummy with its assumptions: the new expression and symbols, and how to
/// undo it. `None` when there is nothing to replace.
fn collect_mask(expr: &Expr, syms: &[Expr]) -> Option<(Expr, Vec<Expr>, PyDict<Expr, Expr>)> {
    let cond = |x: &Expr| x.is_Symbol() || ops::neg(x).is_Symbol() || x.has_cls(C::Wild);
    let mut reps: PyDict<Expr, Expr> = PyDict::new();
    for x in syms.iter().filter(|x| !cond(x)) {
        reps.insert(x.clone(), dummy(None, &assumptions(x)));
    }
    if reps.is_empty() {
        return None;
    }
    let new_syms = syms
        .iter()
        .map(|s| reps.get(s).unwrap_or(s).clone())
        .collect();
    let pairs = reps.iter().map(|(k, v)| (k.clone(), v.clone())).collect();
    let e = crate::basic::subs(expr, crate::basic::SubsArgs::Unordered(pairs), false);
    let urep = reps.iter().map(|(k, v)| (v.clone(), k.clone())).collect();
    Some((e, new_syms, urep))
}

/// `assumptions(expr)` (`core/assumptions.py`): the facts about `expr`
/// that are known to be true or false.
pub fn assumptions(expr: &Expr) -> Vec<(Fact, bool)> {
    if let Some(d) = expr.symbol_data() {
        let items = d.assumptions0.items(false);
        return items
            .into_iter()
            .map(|(f, v)| (f, v == Some(true)))
            .collect();
    }
    Fact::all()
        .filter_map(|f| expr.is(f).map(|v| (f, v)))
        .collect()
}

/// `expr.getO()`, for expressions without an Order.
fn no_order(expr: &Expr) {
    if expr.is_Order() || expr.is_Add() && expr.args().iter().any(Expr::is_Order) {
        not_ported("collect with an Order term");
    }
}

fn collect_evaluated(expr: &Expr, syms: &[Expr], func: Option<CoeffFunc<'_>>, exact: bool) -> Expr {
    let mut expr = expr.clone();
    if expr.is_Add() {
        no_order(&expr);
        let args = expr
            .args()
            .iter()
            .map(|a| collect_evaluated(a, syms, func, exact))
            .collect();
        expr = ops::add(&expr.func(args), &s::zero());
    } else if expr.is_Mul() {
        let args = expr
            .args()
            .iter()
            .map(|t| collect_evaluated(t, syms, func, exact))
            .collect();
        return expr.func(args);
    } else if expr.is_Pow() {
        let b = collect_evaluated(expr.arg(0), syms, func, exact);
        return crate::power::pow(&b, expr.arg(1));
    }
    let mut collected = collect_terms(&expr, syms, exact);
    if let Some(func) = func {
        for (_, val) in collected.iter_mut() {
            *val = func(val);
        }
    }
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
            let mut term = t.base.clone();
            if let Some((var, order)) = &t.deriv {
                for _ in 0..*order {
                    term = crate::derivative::derivative(&term, std::slice::from_ref(var));
                }
            }
            match &t.sym {
                None if t.rat.is_cls(C::One) => term,
                None => crate::power::pow(&term, &t.rat),
                Some(sym) => crate::power::pow(&term, &ops::mul(&t.rat, sym)),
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
