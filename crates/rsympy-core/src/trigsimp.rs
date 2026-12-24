//! `sympy/simplify/trigsimp.py`: `trigsimp` with its default method
//! (`'matching'`), that is `futrig`.

use crate::basic::{Pattern, atoms, has};
use crate::error::{ErrorKind, raise};
use crate::expand::{expand_mul, expand_multinomial};
use crate::expr::Expr;
use crate::exprtools::factor_terms;
use crate::fu;
use crate::generated::{ClassId as C, Tag};
use crate::mul::mul;
use crate::numbers::s;
use crate::ops;
use crate::polys::polytools::factor;
use crate::py::PyDict;
use crate::simptools::{coeff_isneg, count_ops};
use crate::traversal::bottom_up;

/// `trigsimp(expr)`.
pub fn trigsimp(e: &Expr) -> Expr {
    trigsimp_with(e, false)
}

/// `trigsimp(expr, inverse=inverse)`.
pub fn trigsimp_with(e: &Expr, inverse: bool) -> Expr {
    // expr._eval_trigsimp(): without `inverse`
    if let Some(m) = e.as_mat() {
        return m.applyfunc(&mut |i| trigsimp(i)).to_expr();
    }
    if e.is_Relational() {
        return e.func(e.args().iter().map(trigsimp).collect());
    }
    if crate::vector::basisdependent::Family::of(e).is_some() {
        return crate::vector::basisdependent::trigsimp(e);
    }
    let e = futrig(e);
    if inverse { trigsimp_inverse(&e) } else { e }
}

/// `_trigsimp_inverse(rv)`, what `trigsimp(expr, inverse=True)` ends with:
/// `asin(sin(x))` to `x`.
fn trigsimp_inverse(rv: &Expr) -> Expr {
    fn step(rv: &Expr) -> Expr {
        let inverse = match rv.cls() {
            C::Asin => C::Sin,
            C::Acos => C::Cos,
            C::Atan => C::Tan,
            C::Acot => C::Cot,
            C::Asec => C::Sec,
            C::Acsc => C::Csc,
            C::Atan2 => return of_two(rv),
            _ => return rv.clone(),
        };
        if rv.arg(0).is_cls(inverse) {
            return rv.arg(0).arg(0).clone();
        }
        rv.clone()
    }
    // for atan2 simplifications, harder because atan2 has 2 args
    fn of_two(rv: &Expr) -> Expr {
        let (y, x) = (rv.arg(0), rv.arg(1));
        let atan2 = |y: &Expr, x: &Expr| {
            step(&crate::functions::call(
                C::Atan2,
                vec![y.clone(), x.clone()],
            ))
        };
        if coeff_isneg(y) {
            return ops::neg(&atan2(&ops::neg(y), x));
        }
        if coeff_isneg(x) {
            return ops::sub(&s::pi(), &atan2(y, &ops::neg(x)));
        }
        if let (Some(a), Some(b)) = (x.args().first(), y.args().first())
            && a == b
        {
            if y.is_cls(C::Sin) && x.is_cls(C::Cos) {
                return a.clone();
            }
            if y.is_cls(C::Cos) && x.is_cls(C::Sin) {
                return ops::sub(&ops::div(&s::pi(), &Expr::integer(2)), a);
            }
        }
        rv.clone()
    }
    bottom_up(rv, &step, false)
}

fn has_trig(e: &Expr) -> bool {
    has(e, &[Pattern::Tag(Tag::TrigonometricFunction)])
}

/// `futrig(e)`: simplified `e` using Fu-like transformations. Hyperbolic
/// subexpressions are simplified too.
pub fn futrig(e: &Expr) -> Expr {
    if e.args().is_empty() {
        return e.clone();
    }
    let old = e;
    let mut e = bottom_up(e, &futrig_step, false);
    if has(&e, &[Pattern::Tag(Tag::HyperbolicFunction)]) {
        let (trig, back) = hyper_as_trig(&e);
        e = back(&bottom_up(&trig, &futrig_step, false));
    }
    if e != *old && e.is_Mul() && e.arg(0).is_Rational() {
        // redistribute leading coeff on 2-arg Add
        let (c, m) = e.as_coeff_Mul(false);
        e = mul(vec![c, m]);
    }
    e
}

/// `hyper_as_trig(rv)`: `rv` with trigonometric functions for the
/// hyperbolic ones (those already there masked by Dummies), and the function
/// that undoes it.
fn hyper_as_trig(rv: &Expr) -> (Expr, impl Fn(&Expr) -> Expr + use<>) {
    let dummy = || crate::symbol::dummy(None, &[]);
    // mask off trig functions
    let mut mask = PyDict::new();
    let mut unmask = PyDict::new();
    for t in atoms(rv, &[Pattern::Tag(Tag::TrigonometricFunction)]) {
        let d = dummy();
        unmask.insert(d.clone(), t.clone());
        mask.insert(t, d);
    }
    let masked = rv.xreplace(&mask);
    let d = dummy();
    let trig = fu::osborne(&masked, &d);
    (trig, move |x: &Expr| {
        let x = fu::osbornei(x, &d).xreplace(&unmask);
        let x = crate::simplify::signsimp(&x, None);
        if !x.is_a(Tag::Expr) {
            // (what collect asks for)
            raise(
                ErrorKind::AttributeError,
                format!("'{}' object has no attribute 'getO'", x.class_name()),
            );
        }
        crate::simptools::collect(&x, &[s::imaginary_unit()], None, false)
    })
}

/// `_nodes(e)`, doubled (a Float counts for a half).
fn nodes(e: &Expr) -> i64 {
    fn count(e: &Expr) -> i64 {
        if e.is_Float() {
            return 1;
        }
        2 + e.args().iter().map(count).sum::<i64>()
    }
    if e.is_cls(C::Derivative) {
        // variable_count: Tuples of a variable and its count
        let of = |vc: &Expr| {
            let n = vc.arg(1);
            if n.is_Integer() && n.p().as_i64().is_some() {
                2 * n.p().as_i64().expect("small")
            } else {
                nodes(n)
            }
        };
        return nodes(e.arg(0)) + e.args()[1..].iter().map(of).sum::<i64>();
    }
    count(e)
}

/// `Lops(x)`.
fn measure(x: &Expr) -> (usize, i64, i64, usize, bool) {
    (
        length(x),
        count_ops(x),
        nodes(x),
        x.args().len(),
        x.is_Add(),
    )
}

/// `min(choices, key=Lops)`: the first of the least.
fn best(choices: [Expr; 2]) -> Expr {
    let [a, b] = &choices;
    if a == b {
        return a.clone();
    }
    choices.into_iter().min_by_key(measure).expect("a choice")
}

/// `_is_Expr(e)`: whether `e` and all its args are Exprs.
fn all_exprs(e: &Expr) -> bool {
    if e.is_cls(C::Derivative) {
        return all_exprs(e.arg(0));
    }
    e.is_a(Tag::Expr) && e.args().iter().all(all_exprs)
}

/// `_eapply(func, e, cond)`: apply `f` to `e` if all args are Exprs else
/// only apply it to those args that *are* Exprs.
fn eapply(f: &dyn Fn(&Expr) -> Expr, e: &Expr, cond: Option<&dyn Fn(&Expr) -> bool>) -> Expr {
    if !e.is_a(Tag::Expr) {
        return e.clone();
    }
    if all_exprs(e) || e.args().is_empty() {
        return f(e);
    }
    let apply = |a: &Expr| {
        if cond.is_none_or(|c| c(a)) {
            eapply(f, a, None)
        } else {
            a.clone()
        }
    };
    e.func(e.args().iter().map(apply).collect())
}

/// `_futrig(e)`.
fn futrig_step(e: &Expr) -> Expr {
    if !has_trig(e) {
        return e.clone();
    }
    if e.is_Mul() {
        let (coeff, e) = e.as_independent(&[Pattern::Tag(Tag::TrigonometricFunction)], None);
        return ops::mul(&coeff, &transform(&e));
    }
    transform(e)
}

/// The tree of `_futrig`, under `greedy`.
fn transform(e: &Expr) -> Expr {
    let on_trig = |f: &dyn Fn(&Expr) -> Expr, x: &Expr| eapply(f, x, Some(&has_trig));
    // _mexpand
    let expanded = |x: &Expr| on_trig(&|x| expand_mul(&expand_multinomial(x, true), true), x);
    let factored = |x: &Expr| on_trig(&factor, x);
    let multiplied = |x: &Expr| on_trig(&|x| expand_mul(x, true), x);
    let squares = |f: fn(&Expr) -> Expr, x: &Expr| f(x); // max=4, pow=False

    let x = fu::tr3(e); // canonical angles
    let x = fu::tr1(&x); // sec-csc -> cos-sin
    let x = fu::tr12(&x); // expand tan of sum
    let x = factored(&x);
    let x = fu::tr2(&x); // tan-cot -> sin-cos
    let x = best([x.clone(), expanded(&x)]);
    let x = fu::tr2i(&x); // sin-cos ratio -> tan
    let x = on_trig(&|i| factor(&crate::radsimp::normal(i)), &x);
    let x = fu::tr14(&x); // factored identities
    let x = squares(fu::tr5, &x); // sin-pow -> cos_pow
    let x = fu::tr10(&x); // sin-cos of sums -> sin-cos prod
    // reduce double angles and rewrite cos pows
    let x = fu::tr11(&x);
    let x = fu::tr11_half(&x);
    let x = squares(fu::tr6, &x);
    let x = factored(&x);
    let x = fu::tr14(&x); // factored powers of identities
    let x = best([x.clone(), expanded(&x)]);
    let x = fu::tr10i(&x); // sin-cos products > sin-cos of sums
    let x = fu::tr_morrie(&x);
    let x = best([x.clone(), fu::tr8(&x)]); // sin-cos products -> sin-cos of sums
    let x = best([x.clone(), fu::tr2i(&fu::tr2(&x))]); // tan -> sin-cos -> tan
    // pos/neg powers of sin
    let x = best([
        multiplied(&squares(fu::tr5, &x)),
        multiplied(&squares(fu::tr15, &x)),
    ]);
    // pos/neg powers of cos
    let x = best([
        multiplied(&squares(fu::tr6, &x)),
        multiplied(&squares(fu::tr16, &x)),
    ]);
    let x = fu::tr111(&x); // tan, sin, cos to neg power -> cot, csc, sec
    let x = best([x.clone(), fu::tr2i(&x)]); // sin-cos ratio to tan
    let x = best([x.clone(), multiplied(&squares(fu::tr22, &x))]); // tan-cot to sec-csc
    let x = fu::tr2i(&fu::tr2(&fu::tr1(&x)));
    // expand tan of sum
    let terms = |x: &Expr| factor_terms(x, false, false, false, true);
    let last = on_trig(&terms, &fu::tr12(&x));
    let x = best([x, last]);
    // (greedy chooses between the first entry, identity, and the chain)
    best([e.clone(), x])
}

/// `fu.L(rv)`: the number of trigonometric functions in `rv`.
fn length(rv: &Expr) -> usize {
    let own = usize::from(rv.is_a(Tag::TrigonometricFunction));
    own + rv.args().iter().map(length).sum::<usize>()
}
