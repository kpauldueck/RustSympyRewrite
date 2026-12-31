//! The methods of `Integral` beside the integration itself: `transform`,
//! `as_sum`, `principal_value`, `_eval_simplify`; and `line_integrate`.

use crate::basic::SubsArgs;
use crate::concrete::{self, Limit, limits, variables};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::{AssumptionKey, Expr};
use crate::exprtools::factor_terms;
use crate::functions::{Hints, sign};
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::py::PyDict;
use crate::symbol::{dummy, dummy_keys};
use crate::{Fact, basic};

use super::engine::{IntegrateHints, integrate_1};
use super::needs;

fn value_error(msg: impl Into<String>) -> ! {
    raise(ErrorKind::ValueError, msg)
}

fn rule(a: &Expr, b: &Expr) -> PyDict<Expr, Expr> {
    [(a.clone(), b.clone())].into_iter().collect()
}

/// `self.transform(x, u)`; `uvar` is the second item when `u` is a tuple
/// `(u, uvar)`.
pub fn transform(e: &Expr, x: &Expr, u: &Expr, uvar: Option<&Expr>) -> Expr {
    let d = dummy(Some("d"), &[]);
    let vars = variables(e);

    let xfree: Vec<Expr> = x
        .free_symbols()
        .into_iter()
        .filter(|v| vars.contains(v))
        .collect();
    let xvar = match xfree.as_slice() {
        // (the Dummy is no variable of integration)
        [] => return e.clone(),
        [xvar] => xvar.clone(),
        _ => value_error("F(x) can only contain one of the integration variables"),
    };

    let ufree = u.free_symbols();
    let uvar = match uvar {
        None => match ufree.as_slice() {
            [] => value_error("f(u) cannot be a constant"),
            [v] => v.clone(),
            _ => value_error(
                "When f(u) has more than one free symbol, the one replacing x must be \
                 identified: pass f(u) as (f(u), u)",
            ),
        },
        Some(v) => {
            if !ufree.contains(v) {
                value_error(
                    "Expecting a tuple (expr, symbol) where symbol identified a free symbol in \
                     expr, but symbol is not in expr's free symbols.",
                );
            }
            if !v.is_Symbol() {
                value_error("Expecting a tuple (expr, symbol) but didn't get a symbol");
            }
            v.clone()
        }
    };

    if x.is_Symbol() && u.is_Symbol() {
        return e.xreplace(&rule(x, u));
    }
    if !x.is_Symbol() && !u.is_Symbol() {
        value_error("either x or u must be a symbol");
    }
    if uvar == xvar {
        return transform(e, x, &u.subs(&uvar, &d), Some(&d)).xreplace(&rule(&d, &uvar));
    }
    // (`uvar in self.limits` compares a symbol with Tuples: never true)

    let ops_sub = ops::sub(u, x);
    let (f, big_f): (Vec<Expr>, Vec<Expr>) = if !x.is_Symbol() {
        let soln = needs::solve(&ops_sub, &xvar, false);
        if soln.is_empty() {
            value_error("no solution for solve(F(x) - f(u), x)");
        }
        (
            soln.iter().map(|fi| fi.subs(&uvar, &d)).collect(),
            vec![x.subs(&xvar, &d)],
        )
    } else {
        let (pdiff, reps) = posify(&ops::sub(u, x));
        let back: Vec<(Expr, Expr)> = reps.iter().map(|(k, v)| (v.clone(), k.clone())).collect();
        let puvar = basic::subs(&uvar, SubsArgs::Sequence(back), false);
        let soln: Vec<Expr> = needs::solve(&pdiff, &puvar, true)
            .iter()
            .map(|s| basic::subs(s, SubsArgs::Unordered(reps.clone()), false))
            .collect();
        if soln.is_empty() {
            value_error("no solution for solve(F(x) - f(u), u)");
        }
        (
            vec![u.subs(&uvar, &d)],
            soln.iter().map(|fi| fi.subs(&xvar, &d)).collect(),
        )
    };

    let mut newfuncs: Vec<Expr> = Vec::new();
    for fi in &f {
        let g = ops::mul(&e.arg(0).subs(&xvar, fi), &fi.diff(&d)).subs(&d, &uvar);
        if !newfuncs.contains(&g) {
            newfuncs.push(g);
        }
    }
    let [newfunc] = newfuncs.as_slice() else {
        value_error("The mapping between F(x) and f(u) did not give a unique integrand.")
    };
    let mut newfunc = newfunc.clone();

    // replace d with a, using subs if possible, otherwise limit
    // where sign of b is considered
    let calc_limit = |a: &Expr, b: &Expr| -> Expr {
        let mut avals: Vec<Expr> = Vec::new();
        for g in &big_f {
            let mut wok = g.subs(&d, a);
            if wok.is_cls(C::NaN) || wok.is_finite() == Some(false) && a.is_finite() == Some(true) {
                wok = needs::limit(&ops::mul(&sign(b), g), &d, a, "+");
            }
            if !avals.contains(&wok) {
                avals.push(wok);
            }
        }
        match avals.as_slice() {
            [a] => a.clone(),
            _ => value_error("The mapping between F(x) and f(u) did not give a unique limit."),
        }
    };

    let mut newlimits: Vec<Limit> = Vec::new();
    for xab in limits(e) {
        if *xab.arg(0) != xvar {
            newlimits.push(Limit::Expr(xab.clone()));
            continue;
        }
        let mut lim = vec![Some(uvar.clone())];
        match xab.args() {
            [_, a, b] => {
                let (mut a, mut b) = (calc_limit(a, b), calc_limit(b, a));
                // fuzzy_bool(a - b > 0)
                let gt = ops::gt(&ops::sub(&a, &b), &s::zero());
                if gt.is_cls(C::BooleanTrue) {
                    (a, b) = (b, a);
                    newfunc = ops::neg(&newfunc);
                }
                lim.extend([Some(a), Some(b)]);
            }
            [_, b] => lim.push(Some(calc_limit(b, &s::one()))),
            _ => {}
        }
        newlimits.push(Limit::Seq(lim));
    }
    concrete::new(e.cls(), &newfunc, &newlimits)
}

/// `posify(eq)`: `eq` with positive Dummies for the symbols whose sign is
/// not known, and the pairs that undo it.
fn posify(eq: &Expr) -> (Expr, Vec<(Expr, Expr)>) {
    let mut reps = Vec::new();
    for v in eq.free_symbols() {
        if v.is_positive().is_none() {
            let mut facts = v
                .symbol_data()
                .map_or_else(Vec::new, |d| d.assumptions_orig.clone());
            facts.push((AssumptionKey::Fact(Fact::Positive), true));
            let d = dummy_keys(v.name(), None, &facts);
            reps.push((v, d));
        }
    }
    let new = basic::subs(eq, SubsArgs::Unordered(reps.clone()), false);
    (new, reps.into_iter().map(|(v, d)| (d, v)).collect())
}

/// `self.as_sum(n, method, evaluate)`: a Riemann sum with `n` parts (`None`:
/// a Dummy).
pub fn as_sum(e: &Expr, n: Option<&Expr>, method: &str, evaluate: bool) -> Expr {
    let [limit] = limits(e) else {
        raise(
            ErrorKind::NotImplementedError,
            "Multidimensional midpoint rule not implemented yet",
        )
    };
    let [x, a, b] = limit.args() else {
        value_error("Expecting a definite integral over a finite interval.")
    };
    if a.is_finite() == Some(false) || b.is_finite() == Some(false) {
        value_error("Expecting a definite integral over a finite interval.");
    }
    let counter = [(Fact::Integer, true), (Fact::Positive, true)];
    let n = n.cloned().unwrap_or_else(|| dummy(Some("n"), &counter));
    if [n.is_positive(), n.is_integer(), n.is_finite()].contains(&Some(false)) {
        value_error(format!("n must be a positive integer, got {n}"));
    }
    let dx = ops::div(&ops::sub(b, a), &n);
    let k = dummy(Some("k"), &counter);
    let f = e.arg(0);
    let one = s::one();
    // Sum(f(a + j*dx + shift), (k, 1, last))
    let sum = |j: &Expr, shift: Option<Expr>, last: &Expr| {
        let mut at = ops::add(a, &ops::mul(j, &dx));
        if let Some(shift) = shift {
            at = ops::sub(&at, &shift);
        }
        let lim = Limit::Seq(vec![Some(k.clone()), Some(one.clone()), Some(last.clone())]);
        concrete::sum(&f.subs(x, &at), &[lim])
    };
    let result = match method {
        "left" => ops::mul(&dx, &sum(&ops::sub(&k, &one), None, &n)),
        "right" => ops::mul(&dx, &sum(&k, None, &n)),
        "midpoint" => {
            let half = ops::div(&dx, &Expr::integer(2));
            ops::mul(&dx, &sum(&k, Some(half), &n))
        }
        "trapezoid" => {
            let ends = ops::div(&ops::add(&f.subs(x, a), &f.subs(x, b)), &Expr::integer(2));
            let rest = sum(&k, None, &ops::sub(&n, &one));
            ops::mul(&dx, &ops::add(&ends, &rest))
        }
        _ => value_error(format!("Unknown method {method}")),
    };
    if evaluate {
        result.doit(&Hints::default())
    } else {
        result
    }
}

/// `self.principal_value(**kwargs)`: the Cauchy principal value.
pub fn principal_value(e: &Expr, kwargs: &IntegrateHints) -> Expr {
    let [lim] = limits(e) else {
        value_error("You need to insert a variable, lower_limit, and upper_limit correctly")
    };
    let [x, a, b] = lim.args() else {
        value_error("You need to insert a variable, lower_limit, and upper_limit correctly")
    };
    if !(a.is_comparable() && b.is_comparable() && ops::le(a, b).truthy()) {
        value_error("The lower_limit must be smaller than or equal to the upper_limit");
    }
    if a == b {
        return s::zero();
    }
    let r = dummy(Some("r"), &[]);
    let f = e.arg(0);
    let inside: Vec<Expr> = needs::singularities(f, x)
        .into_iter()
        .filter(|s| s.is_comparable() && ops::le(a, s).truthy() && ops::le(s, b).truthy())
        .collect();
    if inside.iter().any(|i| i == a || i == b) {
        value_error("The principal value is not defined in the given interval");
    }
    let anti = integrate_1(f, x, kwargs);
    if anti.has_integral() {
        return e.clone();
    }
    let mut total = if a.is_cls(C::NegativeInfinity) && b.is_cls(C::Infinity) {
        let diff = ops::sub(&anti, &anti.subs(x, &ops::neg(x)));
        needs::limit(&diff, x, &s::infinity(), "+")
    } else {
        ops::sub(
            &needs::limit(&anti, x, b, "-"),
            &needs::limit(&anti, x, a, "+"),
        )
    };
    for s in inside {
        let jump = ops::sub(
            &anti.subs(x, &ops::sub(&s, &r)),
            &anti.subs(x, &ops::add(&s, &r)),
        );
        total = ops::add(&total, &needs::limit(&jump, &r, &s::zero(), "+"));
    }
    total
}

/// `Integral._eval_simplify(**kwargs)`, with the default keywords.
pub fn eval_simplify(e: &Expr) -> Expr {
    let expr = factor_terms(e, false, false, false, true);
    if expr.is_integral() {
        return expr.func(expr.args().iter().map(needs::simplify).collect());
    }
    needs::simplify(&expr)
}

/// `line_integrate(field, Curve(functions, limits), vars)`.
pub fn line_integrate(field: &Expr, functions: &[Expr], limit: &Expr, vars: &[Expr]) -> Expr {
    if !field.truthy() {
        value_error("Expecting function specifying field as first argument.");
    }
    if functions.len() != vars.len() {
        value_error("Field variable size does not match curve dimension.");
    }
    let parameter = limit.arg(0);
    if vars.contains(parameter) {
        value_error("Curve parameter clashes with field parameters.");
    }

    // Calculate derivatives for line parameter functions
    // F(r) -> F(r(t)) and finally F(r(t)*r'(t))
    let mut ft = field.clone();
    let mut dldt = s::zero();
    for (var, f) in vars.iter().zip(functions) {
        let dn = f.diff(parameter);
        // ...arc length
        dldt = ops::add(&dldt, &ops::mul(&dn, &dn));
        ft = ft.subs(var, f);
    }
    let root = crate::power::pow(&dldt, &s::half());
    let ft = ops::mul(&ft, &root);
    let integral = concrete::integral(&ft, &[Limit::Expr(limit.clone())]);
    if !integral.is_integral() {
        not_ported("line_integrate of such a field");
    }
    integral.doit(&Hints::flags(&[("deep", false)]))
}
