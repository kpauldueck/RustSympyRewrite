//! `sympy.solvers.ode.lie_group`: first order equations by their
//! infinitesimals.

use std::cell::RefCell;
use std::rc::Rc;

use rsympy_core::basic::{Pattern, atoms};
use rsympy_core::error::{ErrorKind, catch_kind, not_ported, raise};
use rsympy_core::expr::Expr;
use rsympy_core::exprtools::factor_terms;
use rsympy_core::functions;
use rsympy_core::parsing::Obj;
use rsympy_core::parsing::eval::{Args, index, sympify_expr, type_name};
use rsympy_core::parsing::protocol::dict_get;
use rsympy_core::powsimp::{Combine, powsimp};
use rsympy_core::py::PyDict;
use rsympy_core::simptools::collect;
use rsympy_core::symbol::symbol;
use rsympy_core::{ClassId as C, Tag, add::add, mul::mul, s};

use super::need_single::{
    Poly, SolveFlags, cancel, checkinfsol, coeff_key, div, integrate, pdsolve, separatevars_dict,
    simplify, solve_linear, solve_one,
};
use super::ode::expand;
use super::single::{
    arg0, diff_n, dummy_named, eq, exp, get, inv, log, not_subscriptable, subs_dict, subs_seq, wild,
};
use crate::deutils::{_preprocess, doit, expr_arg, ode_order, optional_expr};

/// `{xi(x, f(x)): ..., eta(x, f(x)): ...}`, in the order SymPy writes it.
pub type Infinitesimals = PyDict<Expr, Expr>;

/// What the heuristics read of `match`.
pub struct Match {
    h: Expr,
    func: Expr,
    hx: Expr,
    hy: Expr,
    y: Expr,
    hinv: Expr,
}

type Heuristic = fn(&Match, bool) -> Vec<Infinitesimals>;

/// `lie_heuristics`, in its order. A heuristic gives an empty list for
/// SymPy's `None`.
pub const LIE_HEURISTICS: [(&str, Heuristic); 9] = [
    ("abaco1_simple", abaco1_simple),
    ("abaco1_product", abaco1_product),
    ("abaco2_similar", abaco2_similar),
    ("abaco2_unique_unknown", abaco2_unique_unknown),
    ("abaco2_unique_general", abaco2_unique_general),
    ("linear", linear),
    ("function_sum", function_sum),
    ("bivariate", bivariate),
    ("chi", chi),
];

/// `Function(name)(*args)`
fn call(name: &str, args: [&Expr; 2]) -> Expr {
    let f = functions::undefined_function(name, &[]);
    functions::call_undefined(&f, args.map(Expr::clone).to_vec())
}

/// `xi(x, func)`, `eta(x, func)`
fn xi_eta(func: &Expr) -> (Expr, Expr) {
    let x = arg0(func);
    (call("xi", [&x, func]), call("eta", [&x, func]))
}

fn dict<const N: usize>(items: [(&Expr, Expr); N]) -> Infinitesimals {
    items.into_iter().map(|(k, v)| (k.clone(), v)).collect()
}

fn same(a: &Infinitesimals, b: &Infinitesimals) -> bool {
    a.len() == b.len() && a.iter().all(|(k, v)| b.get(k) == Some(v))
}

fn add_new(xieta: &mut Vec<Infinitesimals>, inf: Infinitesimals) {
    if !xieta.iter().any(|i| same(i, &inf)) {
        xieta.push(inf);
    }
}

/// `exp(integrate(f, x))`; `None` if `integrate` raises
/// `NotImplementedError`.
fn exp_integral(f: &Expr, x: &Expr) -> Option<Expr> {
    catch_kind(ErrorKind::NotImplementedError, || exp(&integrate(f, x)))
}

fn first<T: Clone>(v: &[T]) -> T {
    match v.first() {
        Some(e) => e.clone(),
        None => raise(ErrorKind::IndexError, "list index out of range"),
    }
}

/// `solve(f, y)`
fn solve(f: &Expr, y: &Expr) -> Vec<Expr> {
    solve_one(f, y, SolveFlags::default())
}

/// `_ode_lie_group_try_heuristic(eq, heuristic, func, match, inf)`; empty
/// for `None`.
fn _ode_lie_group_try_heuristic(
    eqn: &Expr,
    heuristic: &str,
    func: &Expr,
    (h, y): (&Expr, &Expr),
    inf: &[Infinitesimals],
) -> Vec<Expr> {
    let (xi, eta) = xi_eta(func);
    let x = arg0(func);
    let zero = s::zero();

    let mut tempsol = Vec::new();

    let found;
    let inf = if inf.is_empty() {
        let given = Some((h, y));
        match catch_kind(ErrorKind::ValueError, || {
            infinitesimals(eqn, Some(func), Some(1), heuristic, given)
        }) {
            None => return vec![],
            Some(i) => {
                found = i;
                &found
            }
        }
    } else {
        inf
    };
    let fxy = match func.undef_data() {
        Some(f) => functions::call_undefined(f, vec![x.clone(), y.clone()]),
        None => not_ported("a function that is not undefined"),
    };
    let c1 = symbol("C1");

    for infsim in inf {
        let xiinf = get(infsim, &xi).subs(func, y);
        let etainf = get(infsim, &eta).subs(func, y);
        // This condition creates recursion while using pdsolve.
        // Since the first step while solving a PDE of form
        // a*(f(x, y).diff(x)) + b*(f(x, y).diff(y)) + c = 0
        // is to solve the ODE dy/dx = b/a
        if simplify(&(&etainf / &xiinf)) == *h {
            continue;
        }
        let rpde = fxy.diff(&x) * &xiinf + fxy.diff(y) * &etainf;
        let r = pdsolve(&rpde, &fxy).arg(1).clone();
        let sd = pdsolve(&(&rpde - s::one()), &fxy).arg(1).clone();
        let rcoord = _lie_group_remove(&r);
        let scoord = _lie_group_remove(&sd);
        let r = dummy_named("r");
        let sd = dummy_named("s");
        let sol = catch_kind(ErrorKind::NotImplementedError, || {
            let eqs = [&r - &rcoord, &sd - &scoord];
            crate::need::solve_dicts(&eqs, &[x.clone(), y.clone()])
        });
        let Some(sol) = sol.and_then(|s| s.into_iter().next()) else {
            continue;
        };
        let xsub = get(&sol, &x);
        let ysub = get(&sol, y);
        let num = simplify(&(scoord.diff(&x) + scoord.diff(y) * h));
        let denom = simplify(&(rcoord.diff(&x) + rcoord.diff(y) * h));
        if num.truthy() && denom.truthy() {
            let diffeq = simplify(&subs_seq(&(num / denom), &[(&x, &xsub), (y, &ysub)]));
            let Some(sep) = separatevars_dict(&diffeq, &[r.clone(), sd.clone()]) else {
                continue;
            };
            // Trying to separate, r and s coordinates
            let deq = integrate(&inv(&get(&sep, &sd)), &sd) + &c1
                - integrate(&(get(&sep, &coeff_key()) * get(&sep, &r)), &r);
            // Substituting and reverting back to original coordinates
            let deq = subs_seq(&deq, &[(&r, &rcoord), (&sd, &scoord)]);
            match catch_kind(ErrorKind::NotImplementedError, || solve(&deq, y)) {
                None => tempsol.push(deq),
                Some(sdeq) => return sdeq.iter().map(|sol| eq(func, sol)).collect(),
            }
        } else if denom.truthy() {
            // (ds/dr) is zero which means s is constant
            return vec![eq(func, &first(&solve(&(scoord - &c1), y)))];
        } else if num.truthy() {
            // (dr/ds) is zero which means r is constant
            return vec![eq(func, &first(&solve(&(rcoord - &c1), y)))];
        }
    }

    // If nothing works, return solution as it is, without solving for y
    tempsol
        .iter()
        .map(|sol| eq(&sol.subs(y, func), &zero))
        .collect()
}

/// `match` of [`_ode_lie_group`]: `d` and `e` are `match[match['d']]` and
/// `match[match['e']]`.
pub(crate) struct LieMatch {
    pub xi: Option<Expr>,
    pub eta: Option<Expr>,
    pub y: Option<Expr>,
    pub d: Option<Expr>,
    pub e: Option<Expr>,
}

/// `_ode_lie_group(s, func, order, match)`; empty for `None`. Takes `y` out
/// of the match.
pub(crate) fn _ode_lie_group(sol: &Expr, func: &Expr, m: &mut LieMatch) -> Vec<Expr> {
    let x = arg0(func);
    let df = func.diff(&x);
    let mut inf = Vec::new();
    let mut heuristics: Vec<&str> = LIE_HEURISTICS.iter().map(|h| h.0).collect();

    let (h, y) = if let Some(y) = m.y.take() {
        let (Some(d), Some(e)) = (&m.d, &m.e) else {
            raise(ErrorKind::KeyError, "d");
        };
        (-simplify(&(d / e)), y)
    } else {
        let y = dummy_named("y");
        (sol.subs(func, &y), y)
    };

    let eqn = eq(&df, sol);
    if let (Some(xis), Some(etas)) = (&m.xi, &m.eta) {
        let (xi, eta) = xi_eta(func);
        inf = vec![dict([(&xi, xis.clone()), (&eta, etas.clone())])];
        if checkinfsol(&eqn, &inf[0], func) {
            heuristics.insert(0, "user_defined");
        }
    }

    // This is done so that if any heuristic raises a ValueError
    // another heuristic can be used.
    for heuristic in heuristics {
        let sol = _ode_lie_group_try_heuristic(&eqn, heuristic, func, (&h, &y), &inf);
        if !sol.is_empty() {
            return sol;
        }
    }
    vec![]
}

/// `infinitesimals(eq, func=None, order=None, hint='default', match=None)`;
/// `given` is `match['h'], match['y']`.
pub fn infinitesimals(
    eqn: &Expr,
    func: Option<&Expr>,
    order: Option<i64>,
    hint: &str,
    given: Option<(&Expr, &Expr)>,
) -> Vec<Infinitesimals> {
    let mut eqn = eqn.clone();
    if eqn.is_cls(C::Equality) {
        eqn = eqn.arg(0) - eqn.arg(1);
    }
    let func = match func {
        Some(f) => f.clone(),
        None => {
            let (e, f) = _preprocess(&eqn, None, Some("_Integral"));
            eqn = e;
            f
        }
    };
    let not_implemented = |msg: &str| -> ! { raise(ErrorKind::NotImplementedError, msg) };
    if func.args().len() != 1 {
        raise(
            ErrorKind::ValueError,
            "ODE's have only one independent variable",
        );
    }
    let x = arg0(&func);
    let order = order
        .filter(|o| *o != 0)
        .unwrap_or_else(|| ode_order(&eqn, &func));
    if order != 1 {
        not_implemented("Infinitesimals for only first order ODE's have been implemented");
    }
    let df = func.diff(&x);
    // Matching differential equation of the form a*df + b
    let a = wild("a", &[&df]);
    let b = wild("b", &[&df]);
    let (h, y) = if let Some((h, y)) = given {
        // Used by lie_group hint
        (h.clone(), y.clone())
    } else {
        let collected = collect(&expand(&eqn), std::slice::from_ref(&df), None, false);
        let m = collected.match_(&(&a * &df + &b));
        let h = match m.filter(|m| !m.is_empty()) {
            Some(m) => -simplify(&(get(&m, &b) / get(&m, &a))),
            None => {
                let sol = catch_kind(ErrorKind::NotImplementedError, || solve(&eqn, &df));
                let Some(sol) = sol else {
                    not_implemented("Infinitesimals for the first order ODE could not be found");
                };
                // Find infinitesimals for one solution
                first(&sol)
            }
        };
        let y = dummy_named("y");
        (h.subs(&func, &y), y)
    };

    let u = dummy_named("u");
    // Inverse ODE
    let hinv = subs_seq(&inv(&h), &[(&x, &u), (&y, &x)]).subs(&u, &y);
    let m = Match {
        hx: h.diff(&x),
        hy: h.diff(&y),
        h,
        func,
        y,
        hinv,
    };
    match hint {
        "all" => {
            let mut xieta: Vec<Infinitesimals> = Vec::new();
            for (_, function) in LIE_HEURISTICS {
                let mut inflist = function(&m, true);
                inflist.retain(|inf| !xieta.iter().any(|i| same(i, inf)));
                xieta.extend(inflist);
            }
            if xieta.is_empty() {
                not_implemented("Infinitesimals could not be found for the given ODE");
            }
            xieta
        }
        "default" => LIE_HEURISTICS
            .iter()
            .map(|(_, function)| function(&m, false))
            .find(|xieta| !xieta.is_empty())
            .unwrap_or_else(|| {
                not_implemented("Infinitesimals could not be found for the given ODE")
            }),
        _ => {
            let Some((_, function)) = LIE_HEURISTICS.iter().find(|h| h.0 == hint) else {
                raise(
                    ErrorKind::ValueError,
                    format!("Heuristic not recognized: {hint}"),
                );
            };
            let xieta = function(&m, true);
            if xieta.is_empty() {
                raise(
                    ErrorKind::ValueError,
                    "Infinitesimals could not be found using the given heuristic",
                );
            }
            xieta
        }
    }
}

/// `lie_heuristic_abaco1_simple(match, comp=False)`
fn abaco1_simple(m: &Match, comp: bool) -> Vec<Infinitesimals> {
    let mut xieta = Vec::new();
    let Match {
        h, func, hx, hy, y, ..
    } = m;
    let x = &arg0(func);
    let (xi, eta) = &xi_eta(func);
    let two = Expr::integer(2);

    // Each factor, the symbol it must not have, the one to integrate over,
    // and the infinitesimal that is not zero.
    let cases = [
        (hy.clone(), y, x, eta),
        (hy / h, x, y, eta),
        (-hx / h, y, x, xi),
        (-hx / h.pow(&two), x, y, xi),
    ];
    for (factor, absent, var, which) in cases {
        if factor.free_symbols().contains(absent) {
            continue;
        }
        let Some(mut f) = exp_integral(&factor, var) else {
            continue;
        };
        if var == y {
            f = f.subs(y, func);
        }
        let inf = if which == eta {
            dict([(xi, s::zero()), (eta, f)])
        } else {
            dict([(xi, f), (eta, s::zero())])
        };
        if !comp {
            return vec![inf];
        }
        add_new(&mut xieta, inf);
    }
    xieta
}

/// `lie_heuristic_abaco1_product(match, comp=False)`
fn abaco1_product(m: &Match, comp: bool) -> Vec<Infinitesimals> {
    let mut xieta = Vec::new();
    let Match {
        h, func, y, hinv, ..
    } = m;
    let x = &arg0(func);
    let (xi, eta) = &xi_eta(func);

    // `(fx, gy)` for an h of the form that has them
    let product = |h: &Expr| {
        let e = log(h).diff(y).diff(x) / h.powi(2);
        let inf = separatevars_dict(&e, &[x.clone(), y.clone()])
            .filter(|inf| get(inf, &coeff_key()).truthy())?;
        let fx = get(&inf, x);
        let gy = simplify(&(&fx * inv(&(&fx * h)).diff(x)));
        if gy.free_symbols().contains(x) {
            return None;
        }
        // (an error of integrate is not caught here)
        Some(fx * exp(&integrate(&gy, y)))
    };

    if let Some(e) = product(h) {
        let inf = dict([(eta, s::zero()), (xi, e.subs(y, func))]);
        if !comp {
            return vec![inf];
        }
        add_new(&mut xieta, inf);
    }

    let u1 = dummy_named("u1");
    if let Some(etaval) = product(hinv) {
        let etaval = subs_seq(&etaval, &[(x, &u1), (y, x)]).subs(&u1, y);
        let inf = dict([(eta, etaval.subs(y, func)), (xi, s::zero())]);
        if !comp {
            return vec![inf];
        }
        add_new(&mut xieta, inf);
    }
    xieta
}

/// `Add(*[Symbol(f"{name}_{power}_{i - power}")*x**power*y**(i - power)
/// for power in range(i + 1)])`
fn homogeneous(name: &str, x: &Expr, y: &Expr, i: i64) -> Expr {
    let term = |power: i64| {
        let c = symbol(&format!("{name}_{power}_{}", i - power));
        c * x.powi(power) * y.powi(i - power)
    };
    add((0..=i).map(term).collect())
}

/// `e.free_symbols - {x, y}` of all `exprs`. SymPy's set has no order that
/// its answers may depend on.
fn unknowns(exprs: &[&Expr], x: &Expr, y: &Expr) -> Vec<Expr> {
    let mut all: Vec<Expr> = Vec::new();
    for sym in exprs.iter().flat_map(|e| e.free_symbols()) {
        if sym != *x && sym != *y && !all.contains(&sym) {
            all.push(sym);
        }
    }
    all
}

/// `e.subs(rule)` for a dict.
fn subs_rule(e: &Expr, rule: &PyDict<Expr, Expr>) -> Expr {
    subs_dict(e, &rule.iter().collect::<Vec<_>>())
}

/// `dict.fromkeys(syms, 1)`
fn ones(syms: &[Expr]) -> PyDict<Expr, Expr> {
    syms.iter().map(|k| (k.clone(), s::one())).collect()
}

fn any_value(d: &PyDict<Expr, Expr>) -> bool {
    d.values().any(Expr::truthy)
}

/// `lie_heuristic_bivariate(match, comp=False)`
fn bivariate(m: &Match, _comp: bool) -> Vec<Infinitesimals> {
    let Match {
        h, func, hx, hy, y, ..
    } = m;
    let x = &arg0(func);
    let (xi, eta) = &xi_eta(func);

    if h.is_rational_function(&[]) != Some(true) {
        return vec![];
    }
    // The maximum degree that the infinitesimals can take is
    // calculated by this technique.
    let [etax, etay, etad, xix, xiy, xid] =
        ["etax", "etay", "etad", "xix", "xiy", "xid"].map(symbol);
    let ipde = etax + (etay - xix) * h - xiy * h.powi(2) - xid * hx - etad * hy;
    let num = cancel(&ipde).as_numer_denom().0;
    let deg = Poly::total_degree(&num, x, y);
    let deta = call("deta", [x, y]);
    let dxi = call("dxi", [x, y]);
    let ipde = deta.diff(x) + (deta.diff(y) - dxi.diff(x)) * h
        - dxi.diff(y) * h.powi(2)
        - &dxi * hx
        - &deta * hy;
    let mut xieq = symbol("xi0");
    let mut etaeq = symbol("eta0");
    let mut polyy: Option<Vec<Expr>> = None;

    for i in 0..=deg {
        if i != 0 {
            xieq = xieq + homogeneous("xi", x, y, i);
            etaeq = etaeq + homogeneous("eta", x, y, i);
        }
        let e = doit(&subs_dict(&ipde, &[(&dxi, &xieq), (&deta, &etaeq)]));
        let pden = expand(&e.as_numer_denom().0);

        // If the individual terms are monomials, the coefficients
        // are grouped
        if pden.is_polynomial(&[x.clone(), y.clone()]) == Some(true) && pden.is_Add() {
            polyy = Some(Poly::coeffs_xy(&pden, x, y));
        }
        let Some(coeffs) = &polyy else {
            raise(
                ErrorKind::UnboundLocalError,
                "cannot access local variable 'polyy' where it is not associated with a value",
            );
        };
        if !coeffs.is_empty() {
            let symset = unknowns(&[&xieq, &etaeq], x, y);
            let soldict = solve_linear(coeffs, &symset);
            if any_value(&soldict) {
                // Scaling is done by substituting one for the parameters
                // This can be any number except zero.
                let ones = ones(&symset);
                let value = |e: &Expr| {
                    let red = subs_rule(e, &soldict);
                    subs_rule(&red, &ones).subs(y, func)
                };
                return vec![dict([(eta, value(&etaeq)), (xi, value(&xieq))])];
            }
        }
    }
    vec![]
}

/// `lie_heuristic_chi(match, comp=False)`
fn chi(m: &Match, _comp: bool) -> Vec<Infinitesimals> {
    let Match { h, func, hy, y, .. } = m;
    let x = &arg0(func);
    let (xi, eta) = &xi_eta(func);

    if h.is_rational_function(&[]) != Some(true) {
        return vec![];
    }
    let [schi, schix, schiy] = ["schi", "schix", "schiy"].map(symbol);
    let cpde = schix + h * schiy - hy * schi;
    let num = cancel(&cpde).as_numer_denom().0;
    let deg = Poly::total_degree(&num, x, y);

    let chi = call("chi", [x, y]);
    let cpde = chi.diff(x) + h * chi.diff(y) - hy * &chi;
    let mut chieq = symbol("chi");
    for i in 1..=deg {
        chieq = chieq + homogeneous("chi", x, y, i);
        let e = doit(&subs_dict(&cpde, &[(&chi, &chieq)]));
        let cnum = expand(&cancel(&e).as_numer_denom().0);
        if cnum.is_polynomial(&[x.clone(), y.clone()]) == Some(true) && cnum.is_Add() {
            let cpoly = Poly::coeffs_xy(&cnum, x, y);
            if cpoly.is_empty() {
                continue;
            }
            let solsyms = unknowns(&[&chieq], x, y);
            let soldict = solve_linear(&cpoly, &solsyms);
            if any_value(&soldict) {
                let chieq = subs_rule(&subs_rule(&chieq, &soldict), &ones(&solsyms));
                // After finding chi, the main aim is to find out
                // eta, xi by the equation eta = xi*h + chi
                // One method to set xi, would be rearranging it to
                // (eta/h) - xi = (chi/h). This would mean dividing
                // chi by h would give -xi as the quotient and eta
                // as the remainder. Thanks to Sean Vig for suggesting
                // this method.
                let (xic, etac) = div(&chieq, h);
                return vec![dict([(eta, etac.subs(y, func)), (xi, -xic.subs(y, func))])];
            }
        }
    }
    vec![]
}

/// `lie_heuristic_function_sum(match, comp=False)`
fn function_sum(m: &Match, comp: bool) -> Vec<Infinitesimals> {
    let mut xieta = Vec::new();
    let Match {
        h, func, y, hinv, ..
    } = m;
    let x = &arg0(func);
    let (xi, eta) = &xi_eta(func);

    for odefac in [h, hinv] {
        let factor = odefac * diff_n(&inv(odefac), x, 2);
        let sep = separatevars_dict(&inv(&factor).diff(y), &[x.clone(), y.clone()]);
        let sep = sep.filter(|sep| {
            get(sep, &coeff_key()).truthy() && get(sep, x).has(x) && get(sep, y).has(y)
        });
        if let Some(sep) = sep {
            let k = dummy_named("k");
            let gy = catch_kind(ErrorKind::NotImplementedError, || {
                &k * integrate(&get(&sep, y), y)
            });
            if let Some(mut gy) = gy {
                let fdd = inv(&(&k * get(&sep, x) * get(&sep, &coeff_key())));
                let mut fx = simplify(&(&fdd / &factor - &gy));
                let check = simplify(&(diff_n(&fx, x, 2) - &fdd));
                if fx.truthy() {
                    if !check.truthy() {
                        fx = fx.subs(&k, &s::one());
                        gy = gy / &k;
                    } else {
                        let sol = solve(&check, &k);
                        let Some(sol) = sol.first() else {
                            continue;
                        };
                        fx = fx.subs(&k, sol);
                        gy = gy / &k * sol;
                    }
                    let inverse = odefac == hinv;
                    if inverse {
                        // Inverse ODE
                        fx = fx.subs(x, y);
                        gy = gy.subs(y, x);
                    }
                    let mut etaval = factor_terms(&(fx + gy), false, false, false, true);
                    if etaval.is_Mul() {
                        let has = |arg: &&Expr| arg.has(x) || arg.has(y);
                        etaval = mul(etaval.args().iter().filter(has).cloned().collect());
                    }
                    let etaval = etaval.subs(y, func);
                    let inf = if inverse {
                        dict([(eta, etaval), (xi, s::zero())])
                    } else {
                        dict([(xi, etaval), (eta, s::zero())])
                    };
                    if !comp {
                        return vec![inf];
                    }
                    xieta.push(inf);
                }
            }
        }
        if !xieta.is_empty() {
            return xieta;
        }
    }
    vec![]
}

/// `lie_heuristic_abaco2_similar(match, comp=False)`
fn abaco2_similar(m: &Match, _comp: bool) -> Vec<Infinitesimals> {
    let Match {
        h, func, y, hinv, ..
    } = m;
    let x = &arg0(func);
    let (xi, eta) = &xi_eta(func);

    // `(tau, gx)` for h or its inverse
    let similar = |f: &Expr| -> Option<(Expr, Expr)> {
        let factor = cancel(&(f.diff(y) / diff_n(f, y, 2)));
        let factorx = factor.diff(x);
        let factory = factor.diff(y);
        if !factor.has(x) && !factor.has(y) {
            let a = wild("A", &[y]);
            let b = wild("B", &[y]);
            let c = wild("C", &[x, y]);
            // (h for the inverse too)
            let Some(m) = h.match_(&(&a + &b * exp(&(y / &c)))) else {
                not_subscriptable()
            };
            // tau = exp(-integrate(match[A]/match[C]), x)/match[B]
            // where x went to exp instead of integrate
            return catch_kind(ErrorKind::NotImplementedError, || {
                let e = get(&m, &a) / get(&m, &c);
                let free = e.free_symbols();
                let [sym] = free.as_slice() else {
                    let msg = format!("specify dummy variables for {e}");
                    raise(ErrorKind::ValueError, msg)
                };
                integrate(&e, sym);
                raise(
                    ErrorKind::TypeError,
                    "exp takes exactly 1 argument (2 given)",
                )
            });
        }
        let gamma = cancel(&(factorx / factory));
        if gamma.has(y) {
            return None;
        }
        let tauint = cancel(&((&gamma * f.diff(y) - gamma.diff(x) - f.diff(x)) / (f + &gamma)));
        if tauint.has(y) {
            return None;
        }
        let tau = exp_integral(&tauint, x)?;
        let gx = -&tau * gamma;
        Some((tau, gx))
    };

    if let Some((tau, gx)) = similar(h) {
        return vec![dict([(xi, tau), (eta, gx)])];
    }
    if let Some((tau, gx)) = similar(hinv) {
        return vec![dict([(eta, tau.subs(x, func)), (xi, gx.subs(x, func))])];
    }
    vec![]
}

/// `lie_heuristic_abaco2_unique_unknown(match, comp=False)`
fn abaco2_unique_unknown(m: &Match, _comp: bool) -> Vec<Infinitesimals> {
    let Match {
        h, func, hx, hy, y, ..
    } = m;
    let x = &arg0(func);
    let (xi, eta) = &xi_eta(func);

    // (both are sets in SymPy, so any order may be the one it takes)
    let mut funclist = Vec::new();
    for atom in atoms(h, &[Pattern::Class(C::Pow)]) {
        let (base, exp) = atom.as_base_exp();
        if base.has(x) && base.has(y) && !exp.is_Integer() {
            funclist.push(atom);
        }
    }
    for function in atoms(h, &[Pattern::Tag(Tag::AppliedUndef)]) {
        let syms = function.free_symbols();
        if syms.contains(x) && syms.contains(y) {
            funclist.push(function);
        }
    }

    let vanishes = |e: &Expr| !simplify(e).truthy();
    for f in &funclist {
        let frac = cancel(&(f.diff(y) / f.diff(x)));
        let sep = separatevars_dict(&frac, &[x.clone(), y.clone()]);
        match sep.filter(|sep| get(sep, &coeff_key()).truthy()) {
            Some(sep) => {
                let xitry1 = get(&sep, x);
                let etatry1 = s::negative_one() / (get(&sep, y) * get(&sep, &coeff_key()));
                let pde1 = etatry1.diff(y) * h - xitry1.diff(x) * h - &xitry1 * hx - &etatry1 * hy;
                if vanishes(&pde1) {
                    return vec![dict([(xi, xitry1), (eta, etatry1.subs(y, func))])];
                }
                let xitry2 = inv(&etatry1);
                let etatry2 = inv(&xitry1);
                let pde2 =
                    etatry2.diff(x) - xitry2.diff(y) * h.powi(2) - &xitry2 * hx - &etatry2 * hy;
                if vanishes(&expand(&pde2)) {
                    return vec![dict([(xi, xitry2.subs(y, func)), (eta, etatry2)])];
                }
            }
            None => {
                let etatry = s::negative_one() / &frac;
                let pde = etatry.diff(x) + etatry.diff(y) * h - hx - &etatry * hy;
                if vanishes(&pde) {
                    return vec![dict([(xi, s::one()), (eta, etatry.subs(y, func))])];
                }
                let xitry = -&frac;
                let pde = -xitry.diff(x) * h - xitry.diff(y) * h.powi(2) - &xitry * hx - hy;
                if vanishes(&expand(&pde)) {
                    return vec![dict([(xi, xitry.subs(y, func)), (eta, s::one())])];
                }
            }
        }
    }
    vec![]
}

/// `lie_heuristic_abaco2_unique_general(match, comp=False)`
#[allow(clippy::many_single_char_names)]
fn abaco2_unique_general(m: &Match, _comp: bool) -> Vec<Infinitesimals> {
    let Match {
        func, hx, hy, y, ..
    } = m;
    let x = &arg0(func);
    let n = Expr::integer;

    let a = &hx.diff(y);
    let b = &(hy.diff(y) + hy.powi(2));
    let c = &(hx.diff(x) - hx.powi(2));

    if !(a.truthy() && b.truthy() && c.truthy()) {
        return vec![];
    }

    let ax = &a.diff(x);
    let ay = &a.diff(y);
    let axy = &ax.diff(y);
    let axx = &ax.diff(x);
    let ayy = &ay.diff(y);
    // `x not in etaval`
    let contains = |e: &Expr| -> ! {
        raise(
            ErrorKind::TypeError,
            format!("argument of type '{}' is not iterable", e.class_name()),
        )
    };
    let d =
        simplify(&(n(2) * axy + hx * ay - ax * hy + (hx * hy + n(2) * a) * a)) * a - n(3) * ax * ay;
    if !d.truthy() {
        let e1 = simplify(&(n(3) * ax.powi(2) + ((hx.powi(2) + n(2) * c) * a - n(2) * axx) * a));
        if e1.truthy() {
            let e2 =
                simplify(&((n(2) * ayy + (n(2) * b - hy.powi(2)) * a) * a - n(3) * ay.powi(2)));
            if !e2.truthy() {
                let e3 = simplify(
                    &(&e1 * ((n(28) * ax + n(4) * hx * a) * a.powi(3) - &e1 * (hy * a + ay))
                        - e1.diff(x) * n(8) * a.powi(4)),
                );
                if !e3.truthy() {
                    let num = n(4) * a.powi(3) * (ax - hx * a) + &e1 * (hy * a - ay);
                    contains(&cancel(&(num / (n(2) * a * &e1))));
                }
            }
        }
    } else {
        let e1 = simplify(&((n(2) * ayy + (n(2) * b - hy.powi(2)) * a) * a - n(3) * ay.powi(2)));
        if e1.truthy() {
            let e2 = simplify(
                &(n(4) * a.powi(3) * &d - d.powi(2)
                    + &e1 * ((n(2) * axx - (hx.powi(2) + n(2) * c) * a) * a - n(3) * ax.powi(2))),
            );
            if !e2.truthy() {
                let e3 = simplify(
                    &(-(a * &d) * e1.diff(y)
                        + ((e1.diff(x) - hy * &d) * a
                            + n(3) * ay * &d
                            + (a * hx - n(3) * ax) * &e1)
                            * &e1),
                );
                if !e3.truthy() {
                    let num = (a * hx - ax) * &e1 - (ay + a * hy) * &d;
                    contains(&cancel(&(num / (n(2) * a * &d))));
                }
            }
        }
    }
    vec![]
}

/// `lie_heuristic_linear(match, comp=False)`
fn linear(m: &Match, _comp: bool) -> Vec<Infinitesimals> {
    let Match {
        h, func, hx, hy, y, ..
    } = m;
    let x = &arg0(func);
    let (xi, eta) = &xi_eta(func);

    let mut coeffdict: PyDict<Expr, Expr> = PyDict::new();
    // [next(symbols) for _ in islice(symbols, 6)] of numbered_symbols("c",
    // cls=Dummy): every other one
    let all: Vec<Expr> = (0..12).map(|i| dummy_named(&format!("c{i}"))).collect();
    let symlist: Vec<Expr> = all.into_iter().skip(1).step_by(2).collect();
    let [c0, c1, c2, c3, c4, c5] = symlist.as_slice() else {
        unreachable!("six symbols")
    };
    let pde = c3 + (c4 - c0) * h
        - (c0 * x + c1 * y + c2) * hx
        - (c3 * x + c4 * y + c5) * hy
        - c1 * h.powi(2);
    let pde = pde.as_numer_denom().0;
    let pde = powsimp(&expand(&pde), Combine::All);
    if pde.is_Add() {
        for term in pde.args() {
            let (key, c) = if term.is_Mul() {
                let rem = |m: &&Expr| !(m.has(x) || m.has(y));
                let rem = mul(term.args().iter().filter(rem).cloned().collect());
                (term / &rem, rem)
            } else {
                (term.clone(), s::one())
            };
            let new = match coeffdict.get(&key) {
                Some(old) => old + c,
                None => c,
            };
            coeffdict.insert(key, new);
        }
    }

    let sollist: Vec<Expr> = coeffdict.values().cloned().collect();
    let soldict = solve_linear(&sollist, &symlist);
    if any_value(&soldict) {
        let ones = ones(&symlist);
        let value = |e: &Expr| subs_rule(&subs_rule(e, &soldict), &ones);
        let xival = value(&(c0 * x + c1 * func + c2));
        let etaval = value(&(c3 * x + c4 * func + c5));
        return vec![dict([(xi, xival), (eta, etaval)])];
    }
    vec![]
}

/// `_lie_group_remove(coords)`: `coords` without the undefined functions
/// that `pdsolve` puts into its solution.
pub fn _lie_group_remove(coords: &Expr) -> Expr {
    if coords.is_a(Tag::AppliedUndef) {
        coords.arg(0).clone()
    } else if coords.is_Add() {
        atoms(coords, &[Pattern::Tag(Tag::AppliedUndef)])
            .iter()
            .fold(coords.clone(), |c, func| c.subs(func, &s::zero()))
    } else if coords.is_Pow() {
        let (base, expr) = coords.as_base_exp();
        _lie_group_remove(&base).pow(&_lie_group_remove(&expr))
    } else if coords.is_Mul() {
        mul(coords.args().iter().map(_lie_group_remove).collect())
    } else {
        coords.clone()
    }
}

/// The functions of this module, by the name after `sympy.solvers.ode.lie_group.`.
pub(crate) fn route(name: &str, mut args: Args) -> Result<Obj, Args> {
    let to_obj = |inf: Infinitesimals| {
        let pair = |(k, v)| (Obj::Expr(k), Obj::Expr(v));
        Obj::Dict(Rc::new(RefCell::new(inf.into_iter().map(pair).collect())))
    };
    Ok(match name {
        "infinitesimals" => {
            let [e, func, order, hint, given] =
                args.bind(["eq", "func", "order", "hint", "match"], 1);
            let hint = match hint {
                None => "default".to_string(),
                Some(Obj::Str(h)) => h.to_string(),
                Some(o) => not_ported(format!("a hint that is a {}", type_name(&o))),
            };
            if given.is_some_and(|o| !matches!(o, Obj::None)) {
                not_ported("infinitesimals(match=...)");
            }
            let order = order.filter(|o| !matches!(o, Obj::None)).map(|o| {
                index(&o)
                    .and_then(|i| i.as_i64())
                    .unwrap_or_else(|| not_ported("infinitesimals: an order that is no int"))
            });
            let func = optional_expr(func);
            let xieta = infinitesimals(&expr_arg(e, name), func.as_ref(), order, &hint, None);
            Obj::list(xieta.into_iter().map(to_obj).collect())
        }
        "lie_heuristic_abaco1_simple"
        | "lie_heuristic_abaco1_product"
        | "lie_heuristic_abaco2_similar"
        | "lie_heuristic_abaco2_unique_unknown"
        | "lie_heuristic_abaco2_unique_general"
        | "lie_heuristic_linear"
        | "lie_heuristic_function_sum"
        | "lie_heuristic_bivariate"
        | "lie_heuristic_chi" => {
            let [given, comp] = args.bind(["match", "comp"], 1);
            let Some(Obj::Dict(given)) = given else {
                not_ported(format!("{name} with something that is no dict"));
            };
            let get = |key: &str| match dict_get(&given, &Obj::str(key)) {
                Some(v) => sympify_expr(&v),
                None => raise(ErrorKind::KeyError, format!("'{key}'")),
            };
            let m = Match {
                h: get("h"),
                func: get("func"),
                hx: get("hx"),
                hy: get("hy"),
                y: get("y"),
                hinv: get("hinv"),
            };
            let hint = name.strip_prefix("lie_heuristic_").expect("one of these");
            let (_, function) = (LIE_HEURISTICS.iter())
                .find(|h| h.0 == hint)
                .expect("one of these");
            match function(&m, comp.is_some_and(|c| c.truthy())) {
                xieta if xieta.is_empty() => Obj::None,
                xieta => Obj::list(xieta.into_iter().map(to_obj).collect()),
            }
        }
        "_lie_group_remove" => {
            let [coords] = args.bind(["coords"], 1);
            Obj::Expr(_lie_group_remove(&expr_arg(coords, name)))
        }
        _ => return Err(args),
    })
}
