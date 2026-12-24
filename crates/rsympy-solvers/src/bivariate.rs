//! `sympy.solvers.bivariate`: equations with LambertW solutions, and
//! composite bivariate functions.

use rsympy_core::ErrorKind::NotImplementedError;
use rsympy_core::basic::{Pattern, atoms};
use rsympy_core::compare::ordered;
use rsympy_core::error::{not_ported, raise};
use rsympy_core::expand::expand_log;
use rsympy_core::exprtools::factor_terms;
use rsympy_core::functions::exponential::is_exp;
use rsympy_core::functions::{Hints, call, exp, log, misc::root};
use rsympy_core::matching::ReplaceQuery;
use rsympy_core::numbers::s;
use rsympy_core::ops;
use rsympy_core::parsing::Obj;
use rsympy_core::parsing::eval::{Args, new_set, sympify_expr};
use rsympy_core::powsimp::{Combine, powsimp};
use rsympy_core::simptools::collect;
use rsympy_core::symbol::dummy;
use rsympy_core::{ClassId as C, Expr, Fact, add};

use crate::exprs::mexpand;
use crate::need_solve as need;
use crate::need_solve::solvers::{self as polys, Poly, PolyArgs};
use crate::solvers::{Flags, Sol, invert, poly, replace_where, solve_for, subs_dict, unique};

/// The functions of `sympy.solvers.bivariate` by name.
pub(crate) fn route(name: &str, mut args: Args) -> Result<Obj, Args> {
    let mut exprs = |names: [&'static str; 2]| {
        args.bind(names, 2)
            .map(|o| sympify_expr(&o.expect("required")))
    };
    Ok(match name {
        "_linab" => {
            let [arg, symbol] = exprs(["arg", "symbol"]);
            let (a, b, x) = linab_parts(&arg, &symbol);
            let b = b.map_or(Obj::Int(0.into()), Obj::Expr);
            Obj::tuple(vec![Obj::Expr(a), b, Obj::Expr(x)])
        }
        "_lambert" => {
            let [eq, x] = exprs(["eq", "x"]);
            Obj::list(lambert(&eq, &x).into_iter().map(Obj::Expr).collect())
        }
        "_mostfunc" => {
            let [lhs, func, x] = args.bind(["lhs", "func", "X"], 2);
            let func = match func {
                Some(Obj::Entry(e)) if e.target.ends_with(".log") => C::Log,
                Some(Obj::Entry(e)) if e.target.ends_with(".exp") => C::Exp,
                Some(Obj::Entry(e)) if e.target.ends_with(".Pow") => C::Pow,
                _ => not_ported("_mostfunc: this class"),
            };
            let lhs = sympify_expr(&lhs.expect("required"));
            let x = x.filter(|x| x.truthy()).map(|x| sympify_expr(&x));
            mostfunc(&lhs, func, x.as_ref()).map_or(Obj::None, Obj::Expr)
        }
        "bivariate_type" => {
            let [f, x, y] = args
                .bind(["f", "x", "y"], 3)
                .map(|o| sympify_expr(&o.expect("required")));
            match bivariate_type(&f, &x, &y) {
                Some((g, p, u)) => Obj::tuple([g, p, u].map(Obj::Expr).to_vec()),
                None => Obj::None,
            }
        }
        "_filtered_gens" => {
            let [p, symbol] = args
                .bind(["poly", "symbol"], 2)
                .map(|o| sympify_expr(&o.expect("required")));
            let Some(p) = rsympy_core::polys::poly::Poly::of(&p) else {
                not_ported("_filtered_gens of this")
            };
            let gens = filtered_gens(Poly(p.clone()), &symbol);
            new_set(gens.into_iter().map(Obj::Expr).collect())
        }
        "_solve_lambert" => {
            let [f, symbol, gens] = args.bind(["f", "symbol", "gens"], 3);
            let gens: Vec<Expr> = match gens {
                Some(Obj::List(v)) => v.borrow().iter().map(sympify_expr).collect(),
                Some(Obj::Set(v)) => v.iter().map(sympify_expr).collect(),
                _ => not_ported("_solve_lambert: these gens"),
            };
            let [f, symbol] = [f, symbol].map(|o| sympify_expr(&o.expect("required")));
            let soln = solve_lambert(&f, &symbol, &gens);
            Obj::list(soln.into_iter().map(Obj::Expr).collect())
        }
        _ => return Err(args),
    })
}

/// `_filtered_gens(poly, symbol)`: the generators of `poly` that have
/// `symbol`. If there are two generators that are inverses of each other,
/// prefer the one that has no denominator.
pub(crate) fn filtered_gens(poly: Poly, symbol: &Expr) -> Vec<Expr> {
    let mut gens = unique(poly.gens());
    gens.retain(|g| g.free_symbols().contains(symbol));
    for g in gens.clone() {
        let ag = s::one() / &g;
        if gens.contains(&g) && gens.contains(&ag) {
            let worse = if ag.as_numer_denom().1.is_cls(C::One) {
                g
            } else {
                ag
            };
            gens.retain(|e| *e != worse);
        }
    }
    gens
}

/// `_mostfunc(lhs, func, X)`: the term in `lhs` which contains the most of
/// the `func`-type things (that have `X`, if given), e.g. `log(log(x))` wins
/// over `log(x)` if both terms appear.
pub(crate) fn mostfunc(lhs: &Expr, func: C, x: Option<&Expr>) -> Option<Expr> {
    let class = Pattern::Class(func);
    let mut fterms = atoms(lhs, std::slice::from_ref(&class));
    if let Some(x) = x {
        fterms.retain(|tmp| {
            if x.is_Symbol() {
                tmp.free_symbols().contains(x)
            } else {
                tmp.has(x)
            }
        });
    }
    if fterms.len() < 2 {
        return fterms.pop();
    }
    // max() keeps the first of equals
    let query = ReplaceQuery::Type(class);
    let mut best: Option<(usize, Expr)> = None;
    for t in ordered(fterms) {
        let n = t.count(&query);
        if best.as_ref().is_none_or(|(m, _)| n > *m) {
            best = Some((n, t));
        }
    }
    best.map(|(_, t)| t)
}

/// `_linab(arg, symbol)`: `a, b, X` assuming `arg` can be written as
/// `a*X + b` where `X` is a symbol-dependent factor and `a` and `b` are
/// independent of `symbol`.
pub(crate) fn linab(arg: &Expr, symbol: &Expr) -> (Expr, Expr, Expr) {
    let (a, b, x) = linab_parts(arg, symbol);
    (a, b.unwrap_or_else(s::zero), x)
}

/// The same; `b` is `None` where SymPy gives the int 0.
fn linab_parts(arg: &Expr, symbol: &Expr) -> (Expr, Option<Expr>, Expr) {
    let pats = [Pattern::Expr(symbol.clone())];
    let arg = factor_terms(
        &arg.expand(true, &Hints::default()),
        false,
        false,
        false,
        true,
    );
    let (ind, dep) = arg.as_independent(&pats, None);
    if arg.is_Mul() && dep.is_Add() {
        let (a, b, x) = linab(&dep, symbol);
        return (&ind * a, Some(&ind * b), x);
    }
    let (b, (mut a, mut x)) = if !arg.is_Add() {
        (None, (ind, dep))
    } else {
        let sep = need::separatevars_expr(&dep, false);
        (Some(ind), sep.as_independent(&pats, Some(false)))
    };
    if x.could_extract_minus_sign() {
        a = -&a;
        x = -&x;
    }
    (a, b, x)
}

/// `_lambert(eq, x)`: given an expression assumed to be in the form
/// `F(X, a..f) = a*log(b*X + c) + d*X + f = 0` where `X = g(x)` and
/// `x = g^-1(X)`, the Lambert solution
/// `x = g^-1(-c/b + (a/d)*W(d/(a*b)*exp(c*d/a/b)*exp(-f/a)))`.
pub(crate) fn lambert(eq: &Expr, x: &Expr) -> Vec<Expr> {
    let violated_assumptions = vec![];
    let zero = s::zero();
    let mut eq = mexpand(&expand_log(eq, true, false, false), false);
    let Some(mut mainlog) = mostfunc(&eq, C::Log, Some(x)) else {
        return violated_assumptions;
    };
    let mut other = eq.subs(&mainlog, &zero);
    if (-&other).is_cls(C::Log) {
        eq = (&eq - &other).subs(&mainlog, mainlog.arg(0));
        mainlog = mainlog.arg(0).clone();
        if !mainlog.is_cls(C::Log) {
            return violated_assumptions;
        }
        other = -(-&other).arg(0);
        eq = eq + &other;
    }
    if !other.free_symbols().contains(x) {
        return violated_assumptions;
    }
    let (d, f, x2) = linab(&other, x);
    let logterm = collect(&(&eq - &other), std::slice::from_ref(&mainlog), None, false);
    let a = match logterm.as_coefficient(&mainlog) {
        Some(a) if !a.free_symbols().contains(x) => a,
        _ => return violated_assumptions,
    };
    let (b, c, x1) = linab(mainlog.arg(0), x);
    if x1 != x2 {
        return violated_assumptions;
    }

    // invert the generator X1 so we have x(u)
    let u = dummy(Some("rhs"), &[]);
    let xusolns = solve_for(&(x1 - &u), x, Flags::default());

    // There are infinitely many branches for LambertW
    // but only branches for k = -1 and 0 might be real. The k = 0
    // branch is real and the k = -1 branch is real if the LambertW argument
    // in in range [-1/e, 0]. Since `solve` does not return infinite
    // solutions we will only include the -1 branch if it tests as real.
    // Otherwise, inclusion of any LambertW in the solution indicates to
    //  the user that there are imaginary solutions corresponding to
    // different k values.
    let lambert_real_branches = [-1, 0];
    let mut sol = Vec::new();

    // solution of the given Lambert equation is like
    // sol = -c/b + (a/d)*LambertW(arg, k),
    // where arg = d/(a*b)*exp((c*d-b*f)/a/b) and k in lambert_real_branches.
    // Instead of considering the single arg, `d/(a*b)*exp((c*d-b*f)/a/b)`,
    // the individual `p` roots obtained when writing `exp((c*d-b*f)/a/b)`
    // as `exp(A/p) = exp(A)**(1/p)`, where `p` is an Integer, are used.

    // calculating args for LambertW
    let (num, den) = ((&c * &d - &b * &f) / &a / &b).as_numer_denom();
    let (p, den) = den.as_coeff_Mul(false);
    let e = exp(&(num / den));
    let t = dummy(Some("t"), &[]);
    let roots = need::roots(&(ops::pow(&t, &p) - e), std::slice::from_ref(&t), &[]);
    let args: Vec<Expr> = roots.keys().map(|t| &d / (&a * &b) * t).collect();

    // calculating solutions from args
    for arg in args {
        for k in lambert_real_branches {
            let w = call(C::LambertW, vec![arg.clone(), Expr::integer(k)]);
            if k != 0 && w.is_real() != Some(true) {
                continue;
            }
            let rhs = -&c / &b + (&a / &d) * w;
            sol.extend(xusolns.iter().map(|xu| xu.subs(&u, &rhs)));
        }
    }
    sol
}

/// `_solve_even_degree_expr(expr, t, symbol)` in `_solve_lambert`: the
/// unique solutions of equations derived from `expr` by replacing `t` with
/// `+/- symbol`.
fn solve_even_degree_expr(expr: &Expr, t: &Expr, symbol: &Expr, gens: &[Expr]) -> Vec<Expr> {
    let with = |v: Expr| {
        let rule: Sol = [(t.clone(), v)].into_iter().collect();
        expr.xreplace(&rule)
    };
    let (nlhs, plhs) = (with(-symbol), with(symbol.clone()));
    let mut sols = solve_lambert(&nlhs, symbol, gens);
    if plhs != nlhs {
        sols.extend(solve_lambert(&plhs, symbol, gens));
    }
    // uniq is needed for a case like
    // 2*log(t) - log(-z**2) + log(z + log(x) + log(z))
    // where substituting t with +/-x gives all the same solution;
    // uniq, rather than list(set()), is used to maintain canonical
    // order
    unique(sols)
}

/// `_solve_lambert(f, symbol, gens)`: the solution to `f` if it is a
/// Lambert-type expression, else raises `NotImplementedError`.
pub(crate) fn solve_lambert(f: &Expr, symbol: &Expr, gens: &[Expr]) -> Vec<Expr> {
    let pats = [Pattern::Expr(symbol.clone())];
    let zero = s::zero();
    let log_of = |e: &Expr| log(e);
    let expand = |e: &Expr, force: bool| expand_log(e, true, force, false);

    let (nrhs, mut lhs) = f.as_independent(&pats, Some(true));
    let mut rhs = -&nrhs;
    let lamcheck = gens.iter().any(|tmp| {
        is_exp(tmp)
            || tmp.is_cls(C::Log)
            || tmp.is_Pow() && tmp.arg(1).free_symbols().contains(symbol)
    });
    if !lamcheck {
        raise(NotImplementedError, "");
    }

    if lhs.is_Add() || lhs.is_Mul() {
        // replacing all even_degrees of symbol with dummy variable t
        // since these will need special handling; non-Add/Mul do not
        // need this handling
        let assumptions: Vec<(Fact, bool)> = symbol
            .symbol_data()
            .map(|d| d.assumptions0.items(false))
            .unwrap_or_default()
            .into_iter()
            .filter_map(|(k, v)| Some((k, v?)))
            .collect();
        let t = dummy(Some("t"), &assumptions);
        lhs = replace_where(
            &lhs,
            // find symbol**even
            &|i| i.is_Pow() && i.arg(0) == symbol && i.arg(1).is_even() == Some(true),
            // replace t**even
            &|i| ops::pow(&t, i.arg(1)),
        );

        if lhs.is_Add() && lhs.has(&t) {
            let t_indep = lhs.subs(&t, &zero);
            let t_term = &lhs - &t_indep;
            let new_rhs = &rhs - &t_indep;
            if !t_term.is_Add()
                && new_rhs.truthy()
                && !(t_term.has_cls(C::ComplexInfinity) || t_term.has_cls(C::NaN))
            {
                let eq = expand(&(log_of(&t_term) - log_of(&new_rhs)), false);
                return solve_even_degree_expr(&eq, &t, symbol, gens);
            }
        } else if lhs.is_Mul() && rhs.truthy() {
            // this needs to happen whether t is present or not
            lhs = expand(&log_of(&lhs), true);
            rhs = log_of(&rhs);
            if lhs.has(&t) && lhs.is_Add() {
                // it expanded from Mul to Add
                let eq = &lhs - &rhs;
                return solve_even_degree_expr(&eq, &t, symbol, gens);
            }
        }

        // restore symbol in lhs
        let back: Sol = [(t, symbol.clone())].into_iter().collect();
        lhs = lhs.xreplace(&back);
    }

    lhs = powsimp(&polys::factor_deep(&lhs), Combine::All);

    // make sure we have inverted as completely as possible
    let r = dummy(None, &[]);
    let (i, new) = invert(&(&lhs - &r), std::slice::from_ref(symbol), false);
    lhs = new;
    let rule: Sol = [(r, rhs)].into_iter().collect();
    rhs = i.xreplace(&rule);

    // For the first forms:
    //
    // 1a1) B**B = R will arrive here as B*log(B) = log(R)
    //      lhs is Mul so take log of both sides:
    //        log(B) + log(log(B)) = log(log(R))
    // 1a2) B*(b*log(B) + c)**a = R will arrive unchanged so
    //      lhs is Mul, so take log of both sides:
    //        log(B) + a*log(b*log(B) + c) = log(R)
    // 1b) d*log(a*B + b) + c*B = R will arrive unchanged so
    //      lhs is Add, so isolate c*B and expand log of both sides:
    //        log(c) + log(B) = log(R - d*log(a*B + b))
    let mut soln = Vec::new();
    if let Some(mainlog) = mostfunc(&lhs, C::Log, Some(symbol)) {
        if lhs.is_Mul() && !rhs.is_cls(C::Zero) {
            soln = lambert(&(log_of(&lhs) - log_of(&rhs)), symbol);
        } else if lhs.is_Add() {
            let other = lhs.subs(&mainlog, &zero);
            if other.truthy()
                && !other.is_Add()
                && atoms(&other, &[Pattern::Class(C::Pow)])
                    .iter()
                    .any(|tmp| tmp.free_symbols().contains(symbol))
            {
                let diff = if !rhs.truthy() {
                    log_of(&other) - log_of(&(&other - &lhs))
                } else {
                    log_of(&(&lhs - &other)) - log_of(&(&rhs - &other))
                };
                soln = lambert(&expand(&diff, false), symbol);
            } else {
                //it's ready to go
                soln = lambert(&(&lhs - &rhs), symbol);
            }
        }
    }

    // For the next forms,
    //
    //     collect on main exp
    //     2a) (b*B + c)*exp(d*B + g) = R
    //         lhs is mul, so take log of both sides:
    //           log(b*B + c) + d*B = log(R) - g
    //     2b) g*exp(d*B + h) - b*B = R
    //         lhs is add, so add b*B to both sides,
    //         take the log of both sides and rearrange to give
    //           log(R + b*B) - d*B = log(g) + h
    if soln.is_empty()
        && let Some(mainexp) = mostfunc(&lhs, C::Exp, Some(symbol))
    {
        lhs = collect(&lhs, std::slice::from_ref(&mainexp), None, false);
        if lhs.is_Mul() && !rhs.is_cls(C::Zero) {
            soln = lambert(&expand(&(log_of(&lhs) - log_of(&rhs)), false), symbol);
        } else if lhs.is_Add() {
            // move all but mainexp-containing term to rhs
            let other = lhs.subs(&mainexp, &zero);
            let mut mainterm = &lhs - &other;
            rhs = &rhs - &other;
            if mainterm.could_extract_minus_sign() && rhs.could_extract_minus_sign() {
                mainterm = mainterm * -1;
                rhs = rhs * -1;
            }
            let diff = log_of(&mainterm) - log_of(&rhs);
            soln = lambert(&expand(&diff, false), symbol);
        }
    }

    // For the last form:
    //
    //  3) d*p**(a*B + g) - b*B = c
    //     collect on main pow, add b*B to both sides,
    //     take log of both sides and rearrange to give
    //       a*B*log(p) - log(b*B + c) = -log(d) - g*log(p)
    if soln.is_empty()
        && let Some(mainpow) = mostfunc(&lhs, C::Pow, Some(symbol))
        && mainpow.arg(1).free_symbols().contains(symbol)
    {
        lhs = collect(&lhs, std::slice::from_ref(&mainpow), None, false);
        if lhs.is_Mul() && !rhs.is_cls(C::Zero) {
            // b*B = 0
            soln = lambert(&expand(&(log_of(&lhs) - log_of(&rhs)), false), symbol);
        } else if lhs.is_Add() {
            // move all but mainpow-containing term to rhs
            let other = lhs.subs(&mainpow, &zero);
            let mainterm = &lhs - &other;
            rhs = &rhs - &other;
            let diff = log_of(&mainterm) - log_of(&rhs);
            soln = lambert(&expand(&diff, false), symbol);
        }
    }

    if soln.is_empty() {
        raise(
            NotImplementedError,
            format!("{f} does not appear to have a solution in terms of LambertW"),
        );
    }
    ordered(soln)
}

/// `bivariate_type(f, x, y)`: `(u(x, y), P(u), u)` if `f` is a composite
/// bivariate of `x*y`, `x + y`, `x*y + x` or `x*y + y` (with coefficients).
pub(crate) fn bivariate_type(f: &Expr, x: &Expr, y: &Expr) -> Option<(Expr, Expr, Expr)> {
    let p = poly(f, &[x.clone(), y.clone()], PolyArgs::default());
    let f = p.as_expr();
    let dx = dummy(None, &[]);
    let dy = dummy(None, &[]);
    let to: Sol = [(x.clone(), dx.clone()), (y.clone(), dy.clone())]
        .into_iter()
        .collect();
    let p = poly(
        &subs_dict(&f, &to),
        &[dx.clone(), dy.clone()],
        PolyArgs::default(),
    );
    let (g, p, u) = bivariate_type_of_poly(&p, &dx, &dy)?;
    let reps: Sol = [(dx, x.clone()), (dy, y.clone())].into_iter().collect();
    Some((g.xreplace(&reps), p.xreplace(&reps), u))
}

/// `bivariate_type(f, x, y, first=False)`
fn bivariate_type_of_poly(p: &Poly, x: &Expr, y: &Expr) -> Option<(Expr, Expr, Expr)> {
    let u = dummy(Some("u"), &[(Fact::Positive, true)]);
    let f = p.as_expr();
    let free_of = |new: Expr| {
        let free = new.free_symbols();
        (!free.contains(x) && !free.contains(y)).then_some(new)
    };

    // f(x*y)
    let u_y = &u / y;
    let new: Option<Vec<Expr>> = f
        .add_args()
        .iter()
        .map(|a| free_of(mexpand(&a.subs(x, &u_y), false)))
        .collect();
    if let Some(new) = new {
        return Some((x * y, add::add(new), u));
    }

    let ok = |v: &Expr, c: &Expr| free_of(mexpand(&f.subs(v, c), false));
    let d = p.degree(Some(x));
    if p.degree(Some(y)) != d {
        return None;
    }
    let d = Expr::integer(d.expect("f is not zero"));
    let dth_root = |monom: &Expr| root(&p.coeff_monomial(monom), &d, &s::zero(), None);

    // f(a*x + b*y)
    let a = dth_root(&ops::pow(x, &d));
    let b = dth_root(&ops::pow(y, &d));
    if let Some(new) = ok(x, &((&u - &b * y) / &a)) {
        return Some((a * x + b * y, new, u));
    }

    // f(a*x*y + b*y)
    for (x, y) in [(x, y), (y, x)] {
        let a = dth_root(&(ops::pow(x, &d) * ops::pow(y, &d)));
        let b = dth_root(&ops::pow(y, &d));
        if let Some(new) = ok(x, &((&u - &b * y) / &a / y)) {
            return Some((a * x * y + b * y, new, u));
        }
    }
    None
}
