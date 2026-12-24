//! `sympy.codegen.rewriting`: optimizations that rewrite an expression in
//! terms of functions that are faster or more precise.
//!

use std::rc::Rc;

use crate::basic::Pattern;
use crate::compare::py_sort_by;
use crate::expand::expand_log;
use crate::expr::{Expr, WildProperty};
use crate::exprtools::py_gt;
use crate::functions::exponential::is_exp;
use crate::functions::{abs, call, exp, log, minmax, sign, sin};
use crate::generated::ClassId as C;
use crate::matching::{ReplaceQuery, ReplaceValue, replace_where};
use crate::numbers::{py_eq, s};
use crate::ops;
use crate::power::pow;
use crate::symbol;

/// An `Optimization`: a callable on expressions with a cost function and a
/// priority.
pub trait Optimization {
    /// `self(expr)`.
    fn apply(&self, expr: &Expr) -> Expr;

    /// `self.value(expr)`, or `self.replace_in_Add(expr)`: what replaces a
    /// part that was found.
    fn value(&self, _: &Expr) -> Option<Expr> {
        None
    }

    /// `self.cost_function(expr)`; `None` when there is no such function.
    fn cost(&self, expr: &Expr) -> Option<i64> {
        let _ = expr;
        None
    }

    /// `self.priority`.
    fn priority(&self) -> i64 {
        1
    }
}

/// `Optimization.cheapest(*args)`: the first of the cheapest.
fn cheapest(optim: &dyn Optimization, a: Expr, b: Expr) -> Expr {
    if optim.cost(&b) < optim.cost(&a) {
        b
    } else {
        a
    }
}

/// An optimization in the order of `optimize`'s argument.
pub type Optim = Rc<dyn Optimization>;

/// `optimize(expr, optimizations)`: applies them, the highest priority
/// first.
pub fn optimize(expr: &Expr, optimizations: &[Optim]) -> Expr {
    let mut optims = optimizations.to_vec();
    // sorted(..., reverse=True) keeps the order of equal ones
    py_sort_by(&mut optims, |a, b| a.priority() > b.priority());
    let mut expr = expr.clone();
    for optim in optims {
        let new = optim.apply(&expr);
        expr = if optim.cost(&expr).is_none() {
            new
        } else {
            cheapest(&*optim, expr, new)
        };
    }
    expr
}

/// `ReplaceOptim(query, value, cost_function=..., priority=...)`: the
/// optimization that calls `expr.replace(query, value)`.
pub struct ReplaceOptim {
    pub rule: Rule,
    pub cost_function: Option<fn(&Expr) -> i64>,
    pub priority: i64,
}

/// The arguments `ReplaceOptim` hands to `replace`.
pub enum Rule {
    /// Two expressions with Wilds.
    Exprs(Expr, Expr),
    /// A filter and what it makes of an expression.
    Callables(fn(&Expr) -> bool, fn(&Expr) -> Expr),
}

impl Optimization for ReplaceOptim {
    fn apply(&self, expr: &Expr) -> Expr {
        match &self.rule {
            Rule::Exprs(query, value) => expr.replace(
                &ReplaceQuery::Expr(query.clone()),
                &ReplaceValue::Expr(value.clone()),
            ),
            Rule::Callables(query, value) => replace_where(expr, query, value),
        }
    }

    fn cost(&self, expr: &Expr) -> Option<i64> {
        self.cost_function.map(|f| f(expr))
    }

    fn priority(&self) -> i64 {
        self.priority
    }
}

pub(crate) fn replace_optim(rule: Rule) -> ReplaceOptim {
    ReplaceOptim {
        rule,
        cost_function: None,
        priority: 1,
    }
}

/// What [`create_expand_pow_optimization`] makes.
struct ExpandPow {
    limit: i64,
    base_req: BaseReq,
}

/// What a base has to be to be expanded.
pub type BaseReq = Rc<dyn Fn(&Expr) -> bool>;

/// `create_expand_pow_optimization(limit, base_req=...)`: powers of a base
/// that `base_req` holds for, with an integer exponent up to `limit`, as
/// products.
pub fn create_expand_pow_optimization(limit: i64, base_req: BaseReq) -> Optim {
    Rc::new(ExpandPow { limit, base_req })
}

impl Optimization for ExpandPow {
    fn apply(&self, expr: &Expr) -> Expr {
        let exponent = |e: &Expr| match e.is_Pow() && (self.base_req)(e.arg(0)) {
            true => e.arg(1).as_int().and_then(|n| n.as_i64()),
            false => None,
        };
        let query = |e: &Expr| exponent(e).is_some_and(|n| n.abs() <= self.limit);
        let value = |e: &Expr| {
            let n = exponent(e).expect("found by the query");
            let factors = vec![e.arg(0).clone(); n.unsigned_abs() as usize];
            let product = crate::mul::mul_with(factors, false);
            let product = crate::construct::raw(C::UnevaluatedExpr, vec![product]);
            match n > 0 {
                true => product,
                false => ops::div(&s::one(), &product),
            }
        };
        replace_where(expr, &query, &value)
    }
}

/// `_matinv_predicate(expr)`.
fn matinv_predicate(e: &Expr) -> bool {
    use crate::matrices::expressions::shape;
    // TODO: We should be able to support more than 2 elements
    if !e.is_cls(C::MatMul) {
        return false;
    }
    let [left, right] = e.args() else {
        return false;
    };
    left.is_cls(C::MatInverse)
        && shape(right).1 == s::one()
        && left.arg(0).is_cls(C::MatrixSymbol)
        && {
            let full_rank = crate::assumptions::q(C::FullRankPredicate, left.arg(0));
            crate::assumptions::ask(&full_rank, &s::true_()) == Some(true)
        }
}

/// `FuncMinusOneOptim(func, func_m_1, opportunistic)`: `f(x) - 1` by the
/// function made for it.
pub struct FuncMinusOneOptim {
    pub func: C,
    pub func_m_1: C,
    pub opportunistic: bool,
}

impl FuncMinusOneOptim {
    /// `arg.func == self.func`.
    fn is_func(&self, arg: &Expr) -> bool {
        arg.is_cls(self.func)
    }

    /// `self.replace_in_Add(e)`.
    fn replace_in_add(&self, e: &Expr) -> Expr {
        // _group_Add_terms
        let (numbers, non_num): (Vec<Expr>, Vec<Expr>) =
            e.args().iter().cloned().partition(Expr::is_number);
        let mut numsum = numbers.iter().fold(s::zero(), |a, b| ops::add(&a, b));
        let func = [Pattern::Class(self.func)];
        let (with_func, other): (Vec<Expr>, Vec<Expr>) = non_num
            .into_iter()
            .partition(|a| crate::basic::has(a, &func));

        if py_eq(&numsum, &s::zero()) {
            return e.clone();
        }
        let (mut substituted, mut untouched) = (Vec::new(), Vec::new());
        for term in with_func {
            let split = if term.is_Mul() {
                let (func, coeff): (Vec<&Expr>, Vec<&Expr>) =
                    term.args().iter().partition(|a| self.is_func(a));
                match (func.as_slice(), coeff.as_slice()) {
                    ([f], [c]) => Some(((*f).clone(), (*c).clone())),
                    _ => None,
                }
            } else {
                self.is_func(&term).then(|| (term.clone(), s::one()))
            };
            if let Some((func, coeff)) = split
                && coeff.is_number()
                && sign(&coeff) == ops::neg(&sign(&numsum))
            {
                let sum = ops::add(&coeff, &numsum);
                let substitute = if self.opportunistic {
                    // abs(coeff + numsum) < abs(numsum)
                    py_gt(&abs(&numsum), &abs(&sum))
                } else {
                    py_eq(&sum, &s::zero())
                };
                if substitute {
                    // advantageous substitution
                    numsum = sum;
                    let f = call(self.func_m_1, func.args().to_vec());
                    substituted.push(ops::mul(&coeff, &f));
                    continue;
                }
            }
            untouched.push(term);
        }
        let mut args = vec![numsum];
        args.extend(substituted);
        args.extend(untouched);
        args.extend(other);
        e.func(args)
    }

    fn replace(&self, expr: &Expr) -> Expr {
        replace_where(expr, &Expr::is_Add, &|e| self.replace_in_add(e))
    }
}

impl Optimization for FuncMinusOneOptim {
    fn apply(&self, expr: &Expr) -> Expr {
        let alt1 = self.replace(expr);
        let alt2 = self.replace(&super::factor(expr));
        cheapest(self, alt1, alt2)
    }

    fn value(&self, e: &Expr) -> Option<Expr> {
        Some(self.replace_in_add(e))
    }

    fn cost(&self, expr: &Expr) -> Option<i64> {
        let weight = 10; // <-- this is an arbitrary number (heuristic)
        let n = expr.count(&ReplaceQuery::Type(Pattern::Class(self.func_m_1)));
        Some(crate::simptools::count_ops(expr) - weight * n as i64)
    }
}

// ---------------------------------------------------------------------------
// the instances

fn wild(name: &str) -> Expr {
    symbol::wild_with(name, vec![], vec![], &[])
}

fn wild_that(name: &str, property: fn(&Expr) -> bool) -> Expr {
    let property = WildProperty::new(name, property);
    symbol::wild_with(name, vec![], vec![property], &[])
}

fn two() -> Expr {
    Expr::integer(2)
}

fn exp2_opt() -> ReplaceOptim {
    replace_optim(Rule::Callables(
        |p| p.is_Pow() && py_eq(p.arg(0), &two()),
        |p| call(C::Exp2, vec![p.arg(1).clone()]),
    ))
}

fn sinc_opts() -> (ReplaceOptim, ReplaceOptim) {
    let sinc = |x: &Expr| call(C::Sinc, vec![x.clone()]);
    let w = wild("w");
    let n = wild_that("n", Expr::is_number);
    let nw = ops::mul(&n, &w);
    (
        replace_optim(Rule::Exprs(ops::div(&sin(&w), &w), sinc(&w))),
        replace_optim(Rule::Exprs(
            ops::div(&sin(&nw), &w),
            ops::mul(&n, &sinc(&nw)),
        )),
    )
}

/// The cost of `log2_opt`: division and the evaluation of transcendentals
/// are expensive floating point operations.
pub(crate) fn log2_cost(expr: &Expr) -> i64 {
    let costly = |e: &Expr| {
        (e.is_Pow() && e.arg(1).is_negative() == Some(true))
            || ((e.is_cls(C::Log) || e.is_cls(C::Log2)) && !e.arg(0).is_number())
    };
    expr.count(&ReplaceQuery::Callable(&costly)) as i64
}

fn log2(x: &Expr) -> Expr {
    call(C::Log2, vec![x.clone()])
}

fn log2_opt() -> ReplaceOptim {
    let (v, w) = (wild("v"), wild("w"));
    let query = ops::div(&ops::mul(&v, &log(&w)), &log(&two()));
    ReplaceOptim {
        rule: Rule::Exprs(query, ops::mul(&v, &log2(&w))),
        cost_function: Some(log2_cost),
        priority: 1,
    }
}

fn log2const_opt() -> ReplaceOptim {
    let w = wild("w");
    replace_optim(Rule::Exprs(ops::mul(&log(&two()), &log2(&w)), log(&w)))
}

/// `[e.args[0] for e in l.args[0].args]`.
fn exponents(l: &Expr) -> Vec<Expr> {
    let terms = l.arg(0).args();
    terms.iter().map(|e| e.arg(0).clone()).collect()
}

fn logsumexp_2terms_opt() -> ReplaceOptim {
    replace_optim(Rule::Callables(
        |l| {
            l.is_cls(C::Log)
                && l.arg(0).is_Add()
                && l.arg(0).args().len() == 2
                && l.arg(0).args().iter().all(is_exp)
        },
        |l| {
            let min = minmax::min(exponents(l));
            let rest = call(C::Log1p, vec![exp(&min)]);
            ops::add(&minmax::max(exponents(l)), &rest)
        },
    ))
}

fn log1p_opt() -> ReplaceOptim {
    replace_optim(Rule::Callables(
        |e| e.is_cls(C::Log),
        |l| {
            let factored = l.replace(
                &ReplaceQuery::Type(Pattern::Class(C::Log)),
                &ReplaceValue::Args(&|args| Some(log(&super::factor(&args[0])))),
            );
            let u = wild_that("u", |x| !x.is_number() && !x.is_Add());
            expand_log(&factored, true, false, false).replace(
                &ReplaceQuery::Expr(log(&ops::add(&u, &s::one()))),
                &ReplaceValue::Expr(call(C::Log1p, vec![u])),
            )
        },
    ))
}

fn logaddexp_opt() -> ReplaceOptim {
    let (v, w) = (wild("v"), wild("w"));
    let query = log(&ops::add(&exp(&v), &exp(&w)));
    replace_optim(Rule::Exprs(query, call(C::Logaddexp, vec![v, w])))
}

fn logaddexp2_opt() -> ReplaceOptim {
    let (v, w) = (wild("v"), wild("w"));
    let query = log(&ops::add(&pow(&two(), &v), &pow(&two(), &w)));
    let value = ops::mul(&call(C::Logaddexp2, vec![v, w]), &log(&two()));
    replace_optim(Rule::Exprs(query, value))
}

/// The optimization, or the collection of them, that the module calls
/// `name` (`expm1_opt`, `optims_c99`, ...).
pub fn named(name: &str) -> Option<Vec<Optim>> {
    let minus_one = |func, func_m_1| -> Vec<Optim> {
        vec![Rc::new(FuncMinusOneOptim {
            func,
            func_m_1,
            opportunistic: true,
        })]
    };
    let all = |names: &[&str]| {
        let v = names.iter().flat_map(|n| named(n).expect("a name"));
        Some(v.collect())
    };
    Some(vec![Rc::new(match name {
        "exp2_opt" => exp2_opt(),
        "sinc_opt1" => sinc_opts().0,
        "sinc_opt2" => sinc_opts().1,
        "log2_opt" => log2_opt(),
        "log2const_opt" => log2const_opt(),
        "logsumexp_2terms_opt" => logsumexp_2terms_opt(),
        "log1p_opt" => log1p_opt(),
        "logaddexp_opt" => logaddexp_opt(),
        "logaddexp2_opt" => logaddexp2_opt(),
        "expm1_opt" => return Some(minus_one(C::Exp, C::Expm1)),
        "cosm1_opt" => return Some(minus_one(C::Cos, C::Cosm1)),
        "powm1_opt" => return Some(minus_one(C::Pow, C::Powm1)),
        "matinv_opt" => replace_optim(Rule::Callables(matinv_predicate, |e| {
            super::matrix_nodes::matrix_solve(e.arg(0).arg(0), e.arg(1))
        })),
        "sinc_opts" => return all(&["sinc_opt1", "sinc_opt2"]),
        "optims_c99" => {
            return all(&[
                "expm1_opt",
                "log1p_opt",
                "exp2_opt",
                "log2_opt",
                "log2const_opt",
            ]);
        }
        "optims_numpy" => {
            return all(&["optims_c99", "logaddexp_opt", "logaddexp2_opt", "sinc_opts"]);
        }
        "optims_scipy" => return all(&["cosm1_opt", "powm1_opt"]),
        _ => return None,
    })])
}
