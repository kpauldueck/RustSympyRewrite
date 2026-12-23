//! `sympy.assumptions.sathandlers`: what holds of an expression because of
//! its class.

use super::{P, q};
use crate::basic::{SubsArgs, subs};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::logic::boolalg::{and, equivalent, implies, not, or};
use crate::numbers::s;

/// `allargs(symbol, fact, expr)`: the fact about each argument of `expr`.
pub fn allargs(symbol: &Expr, fact: &Expr, expr: &Expr) -> Expr {
    and(each_arg(symbol, fact, expr))
}

/// `anyarg(symbol, fact, expr)`: the fact about any argument of `expr`.
pub fn anyarg(symbol: &Expr, fact: &Expr, expr: &Expr) -> Expr {
    or(each_arg(symbol, fact, expr))
}

/// `exactlyonearg(symbol, fact, expr)`: the fact about exactly one argument
/// of `expr`.
pub fn exactlyonearg(symbol: &Expr, fact: &Expr, expr: &Expr) -> Expr {
    exactly_one(&each_arg(symbol, fact, expr))
}

fn each_arg(symbol: &Expr, fact: &Expr, expr: &Expr) -> Vec<Expr> {
    let args = expr.args().iter();
    args.map(|arg| subs(fact, SubsArgs::Pair(symbol.clone(), arg.clone()), false))
        .collect()
}

fn exactly_one(pred_args: &[Expr]) -> Expr {
    let one = |i: usize| {
        let others = pred_args.iter().enumerate().filter(|(j, _)| *j != i);
        let mut lits = vec![pred_args[i].clone()];
        lits.extend(others.map(|(_, lit)| not(lit)));
        and(lits)
    };
    or((0..pred_args.len()).map(one).collect())
}

/// `class_fact_registry(expr)`, a set, without the order of one.
pub fn class_facts(expr: &Expr) -> Vec<Expr> {
    let imp = |a: Expr, b: Expr| implies(vec![a, b]);
    let eqv = |a: Expr, b: Expr| equivalent(vec![a, b]);
    let of = |p: P| q(p, expr);
    let each = |p: P| expr.args().iter().map(|a| q(p, a)).collect::<Vec<_>>();
    let all = |p: P| and(each(p));
    let any = |p: P| or(each(p));
    let one = |p: P| exactly_one(&each(p));
    let one_not = |p: P| exactly_one(&each(p).iter().map(not).collect::<Vec<_>>());
    // allargs(x, Q.p(x), expr) >> Q.p(expr)
    let closed = |p: P| imp(all(p), of(p));
    let irrational = || imp(all(P::Real), imp(one(P::Irrational), of(P::Irrational)));

    if expr.is_cls(C::Abs) {
        let arg = expr.arg(0);
        let same = |p: P| imp(q(p, arg), of(p));
        vec![
            of(P::Nonnegative),
            eqv(not(&q(P::Zero, arg)), not(&of(P::Zero))),
            same(P::Even),
            same(P::Odd),
            same(P::Integer),
        ]
    } else if expr.is_cls(C::Add) {
        vec![
            closed(P::Positive),
            closed(P::Negative),
            closed(P::Real),
            closed(P::Rational),
            closed(P::Integer),
            imp(one_not(P::Integer), not(&of(P::Integer))),
            irrational(),
        ]
    } else if expr.is_cls(C::Mul) {
        let imag_or_real = expr
            .args()
            .iter()
            .map(|a| or(vec![q(P::Imaginary, a), q(P::Real, a)]));
        vec![
            eqv(of(P::Zero), any(P::Zero)),
            closed(P::Positive),
            closed(P::Real),
            closed(P::Rational),
            closed(P::Integer),
            imp(one_not(P::Rational), not(&of(P::Integer))),
            closed(P::Commutative),
            // Implicitly assumes Mul has more than one arg
            imp(all(P::Prime), not(&of(P::Prime))),
            // General Case: Odd number of imaginary args implies mul is
            // imaginary (To be implemented)
            imp(
                and(imag_or_real.collect()),
                imp(one(P::Imaginary), of(P::Imaginary)),
            ),
            irrational(),
            imp(all(P::Integer), eqv(any(P::Even), of(P::Even))),
        ]
    } else if expr.class_name() == "MatMul" {
        vec![imp(
            all(P::Square),
            eqv(of(P::Invertible), all(P::Invertible)),
        )]
    } else if expr.is_cls(C::Pow) {
        let (base, exp) = (expr.arg(0), expr.arg(1));
        let power = |base_is: P, exp_is: P, is: P| {
            let given = vec![q(base_is, base), q(exp_is, exp), q(P::Nonnegative, exp)];
            imp(and(given), of(is))
        };
        vec![
            power(P::Real, P::Even, P::Nonnegative),
            power(P::Nonnegative, P::Odd, P::Nonnegative),
            power(P::Nonpositive, P::Odd, P::Nonpositive),
            eqv(
                of(P::Zero),
                and(vec![q(P::Zero, base), q(P::Positive, exp)]),
            ),
        ]
    } else if expr.is_a(Tag::Number)
        || expr.is_a(Tag::NumberSymbol)
        || expr.is_cls(C::ImaginaryUnit)
    {
        let old = [
            (P::Positive, expr.is_positive()),
            (P::Zero, expr.is_zero()),
            (P::Negative, expr.is_negative()),
            (P::Rational, expr.is_rational()),
            (P::Irrational, expr.is_irrational()),
            (P::Even, expr.is_even()),
            (P::Odd, expr.is_odd()),
            (P::Imaginary, expr.is_imaginary()),
            (P::Prime, expr.is_prime()),
            (P::Composite, expr.is_composite()),
        ];
        old.into_iter()
            .filter_map(|(p, prop)| {
                let prop = if prop? { s::true_() } else { s::false_() };
                Some(eqv(of(p), prop))
            })
            .collect()
    } else {
        vec![]
    }
}
