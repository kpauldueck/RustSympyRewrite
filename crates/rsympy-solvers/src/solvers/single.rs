//! One equation: `_solve`, `_vsolve` and `_tsolve`.

use rsympy_core::ErrorKind::{NotImplementedError, PolynomialError, ValueError};
use rsympy_core::basic::{Pattern, atoms, has_free};
use rsympy_core::compare::ordered;
use rsympy_core::ctx::with_nt;
use rsympy_core::error::{catch, catch_kind, not_ported, raise, reraise};
use rsympy_core::expand::{expand_func, expand_log, expand_mul, expand_power_exp};
use rsympy_core::exprtools::fraction;
use rsympy_core::functions::exponential::is_exp;
use rsympy_core::functions::piecewise::piecewise;
use rsympy_core::functions::{Hints, call, exp, log};
use rsympy_core::logic::boolalg::{and, not};
use rsympy_core::matching::ReplaceQuery;
use rsympy_core::numbers::s;
use rsympy_core::ops;
use rsympy_core::powsimp::powdenest;
use rsympy_core::simplify::logcombine;
use rsympy_core::simptools::count_ops;
use rsympy_core::symbol::dummy;
use rsympy_core::{ClassId as C, ErrorKind, Expr, Tag};
use rsympy_num::Int;

use super::{
    Flags, Sol, add_unique, checksol, checksol_dict, intersects, invert, is_illegal, ispow,
    remove_duplicate_solutions, replace_where, simple_dens, solve_linear, subs_dict, unique, unrad,
    value_of,
};
use crate::bivariate::{bivariate_type, filtered_gens, solve_lambert};
use crate::exprs::equals;
use crate::need_solve::solvers::{self as polys, Poly, PolyArgs, PolyError};
use crate::need_solve::{self as need};

/// `raise NotImplementedError(...)`.
pub(crate) fn no_method(msg: impl Into<String>) -> ! {
    raise(NotImplementedError, msg.into())
}

/// `v[0]`.
fn first(v: Vec<Expr>) -> Expr {
    match v.into_iter().next() {
        Some(e) => e,
        None => raise(ErrorKind::IndexError, "list index out of range"),
    }
}

/// `Poly(e, *gens, **args)` where nothing catches what it raises.
pub(crate) fn poly(e: &Expr, gens: &[Expr], args: PolyArgs) -> Poly {
    match Poly::new(e, gens, args) {
        Ok(p) => p,
        Err(PolyError::Polynomial(msg)) => raise(PolynomialError, msg),
        Err(PolyError::GeneratorsNeeded) => not_ported("GeneratorsNeeded, raised"),
    }
}

/// `[{symbol: v} for v in values]`.
fn dicts(symbol: &Expr, values: impl IntoIterator<Item = Expr>) -> Vec<Sol> {
    values
        .into_iter()
        .map(|v| [(symbol.clone(), v)].into_iter().collect())
        .collect()
}

/// `_solve(f, *symbols, **flags)`: the solutions of `f == 0` in terms of one
/// or more of the symbols.
pub fn solve_one(f: &Expr, symbols: &[Expr], flags: Flags) -> Vec<Sol> {
    match symbols {
        [symbol] => solve_single(f, symbol, flags),
        _ => solve_several(f, symbols, flags),
    }
}

/// `_solve` for other than one symbol: look for solutions for desired
/// symbols that are independent of symbols already solved for.
fn solve_several(f: &Expr, symbols: &[Expr], flags: Flags) -> Vec<Sol> {
    let mut nonlin_s = Vec::new();
    let mut got_s = Vec::new();
    let mut result = Vec::new();
    for s in symbols {
        let (xi, mut v) = solve_linear(f, None, Some(std::slice::from_ref(s)), &[]);
        if xi == *s {
            // no need to check but we should simplify if desired
            if flags.simplify() {
                v = need::simplify(&v);
            }
            if intersects(&v.free_symbols(), &got_s) {
                // was linear, but has redundant relationship
                // e.g. x - y = 0 has y == x is redundant for x == y
                // so ignore
                continue;
            }
            add_unique(&mut got_s, xi.clone());
            result.extend(dicts(&xi, [v]));
        } else if xi.truthy() {
            // there might be a non-linear solution if xi is not 0
            nonlin_s.push(s.clone());
        }
    }
    if nonlin_s.is_empty() {
        return result;
    }
    for s in &nonlin_s {
        // (`_solve` is all that can raise NotImplementedError)
        let one = || solve_single(f, s, flags.clone());
        let Some(soln) = catch_kind(NotImplementedError, one) else {
            continue;
        };
        for sol in soln {
            if intersects(&value_of(&sol, s).free_symbols(), &got_s) {
                // depends on previously solved symbols: ignore
                continue;
            }
            add_unique(&mut got_s, s.clone());
            result.push(sol);
        }
    }
    if got_s.is_empty() {
        no_method(format!(
            "No algorithms are implemented to solve equation {f}"
        ));
    }
    result
}

/// `_vsolve(e, s, **flags)`: list of scalar values for the solution of `e`
/// for symbol `s`.
pub fn vsolve(e: &Expr, s: &Expr, flags: &Flags) -> Vec<Expr> {
    solve_single(e, s, flags.clone())
        .iter()
        .map(|sol| value_of(sol, s))
        .collect()
}

/// `_solve` for a single variable.
fn solve_single(f: &Expr, symbol: &Expr, mut flags: Flags) -> Vec<Sol> {
    let symbols = std::slice::from_ref(symbol);

    // expand binomials only if it has the unknown symbol
    let f = &replace_where(f, &|e| e.is_cls(C::Binomial) && e.has(symbol), &|e| {
        expand_func(e, true)
    });

    // checking will be done unless it is turned off before making a
    // recursive call; the variables `checkdens` and `check` are
    // captured here (for reference below) in case flag value changes
    let checkdens = flags.check.unwrap_or(true);
    let mut check = checkdens;
    flags.check = Some(check);

    let mut msg = String::new(); // there is no failure message
    let mut f_num = f.clone();
    let mut result: Option<Vec<Sol>>;

    if f.is_Mul() {
        // build up solutions if f is a Mul
        let mut found = Vec::new();
        for m in f.args() {
            if is_illegal(m) && !m.is_cls(C::NaN) {
                found.clear();
                break;
            }
            for v in vsolve(m, symbol, &flags) {
                add_unique(&mut found, v);
            }
        }
        let mut found = dicts(symbol, found);
        if check {
            // all solutions have been checked but now we must
            // check that the solutions do not set denominators
            // in any factor to zero
            let dens = simple_dens(f, symbols);
            let dens = flags.denominators.clone().unwrap_or(dens);
            found.retain_mut(|s| {
                !dens
                    .iter()
                    .any(|den| checksol_dict(den, s, &flags) == Some(true))
            });
        }
        result = Some(found);
        // set flags for quick exit at end; solutions for each
        // factor were already checked and simplified
        check = false;
        flags.simplify = Some(false);
    } else if f.is_Piecewise() {
        return solve_piecewise(f, symbol, &flags);
    } else {
        // first see if it really depends on symbol and whether there
        // is only a linear solution
        let sol;
        (f_num, sol) = solve_linear(f, None, Some(symbols), &[]);
        if f_num.is_zero() == Some(true) || sol.is_cls(C::NaN) {
            return vec![];
        } else if f_num.is_Symbol() {
            // no need to check but simplify if desired
            let sol = if flags.simplify() {
                need::simplify(&sol)
            } else {
                sol
            };
            return dicts(&f_num, [sol]);
        }

        let mut p = None;
        // check for a single Add generator
        if !f_num.is_Add() {
            let mut add_args = atoms(&f_num, &[Pattern::Class(C::Add)]);
            add_args.retain(|i| i.free_symbols().contains(symbol));
            if let [generator] = add_args.as_slice() {
                let dep = generator.as_independent(&super::patterns(symbols), None).1;
                let spart = dep.as_base_exp().0;
                if spart == *symbol {
                    match Poly::new(&f_num, &[spart], PolyArgs::default()) {
                        Ok(q) => p = Some(q),
                        Err(PolyError::Polynomial(_)) => {}
                        Err(PolyError::GeneratorsNeeded) => not_ported("GeneratorsNeeded, raised"),
                    }
                }
            }
        }

        // Poly is generally robust enough to convert anything to
        // a polynomial and tell us the different generators that it
        // contains, so we will inspect the generators identified by
        // polys to figure out what to do.

        // try to identify a single generator that will allow us to solve this
        // as a polynomial, followed (perhaps) by a change of variables if the
        // generator is not a symbol
        let p = match p {
            Some(p) => p,
            None => match Poly::new(&f_num, &[], PolyArgs::default()) {
                Ok(p) => p,
                Err(PolyError::Polynomial(msg)) => raise(PolynomialError, msg),
                Err(PolyError::GeneratorsNeeded) => {
                    let simplified_f = need::simplify(&f_num);
                    if simplified_f != f_num {
                        return solve_single(&simplified_f, symbol, flags);
                    }
                    raise(ValueError, "expression appears to be a constant")
                }
            },
        };

        let mut gens = p.gens();
        gens.retain(|g| g.has(symbol));

        result = None; // no solution was obtained
        if gens.len() > 1 {
            // If there is more than one generator, it could be that the
            // generators have the same base but different powers, e.g.
            //   >>> Poly(exp(x) + 1/exp(x))
            //   Poly(exp(-x) + exp(x), exp(-x), exp(x), domain='ZZ')
            //
            // If unrad was not disabled then there should be no rational
            // exponents appearing as in
            //   >>> Poly(sqrt(x) + sqrt(sqrt(x)))
            //   Poly(sqrt(x) + x**(1/4), sqrt(x), x**(1/4), domain='ZZ')
            result = solve_generators(&f_num, symbol, &gens, check, &mut flags, &mut msg);
        } else if let [generator] = gens.as_slice() {
            // There is only one generator that we are interested in, but
            // there may have been more than one generator identified by
            // polys (e.g. for symbols other than the one we are interested
            // in) so recast the poly in terms of our generator of interest.
            // Also use composite=True with f_num since Poly won't update
            // poly as documented in issue 8810.
            let args = PolyArgs {
                composite: Some(true),
                ..PolyArgs::default()
            };
            let p = poly(&f_num, std::slice::from_ref(generator), args);

            // if we aren't on the tsolve-pass, use roots
            if !std::mem::take(&mut flags.tsolve) {
                flags.tsolve = true;
                result = solve_roots(&p, symbol, &mut check, &mut flags);
            }
        }
    }

    // fallback if above fails
    // -----------------------
    if result.is_none() && flags.unrad.take().unwrap_or(true) {
        // try unrad
        let u = match catch(|| unrad(&f_num, symbols, Default::default())) {
            Ok(u) => u,
            Err(e)
                if e.kind.is_subclass_of(ValueError)
                    || e.kind.is_subclass_of(NotImplementedError) =>
            {
                None
            }
            Err(e) => reraise(e),
        };
        if let Some((eq, cov)) = u {
            let rv = if let Some((isym, ieq)) = cov {
                let inv = first(vsolve(&ieq, symbol, &flags));
                // (the values of `xi` are dicts)
                Some(unique(
                    solve_single(&eq, &isym, flags.clone())
                        .iter()
                        .map(|xi| subs_dict(&inv, xi)),
                ))
            } else {
                catch_kind(NotImplementedError, || unique(vsolve(&eq, symbol, &flags)))
            };
            if let Some(rv) = rv {
                result = Some(dicts(symbol, rv));
                // if the flag wasn't set then unset it since unrad results
                // can be quite long or of very high order
                flags.simplify = Some(flags.simplify.unwrap_or(false));
            }
        }
    }

    // try _tsolve
    if result.is_none() {
        flags.tsolve = false; // allow tsolve to be used on next pass
        let soln = catch_kind(PolynomialError, || tsolve(&f_num, symbol, flags.clone()));
        result = soln.flatten().map(|soln| dicts(symbol, soln));
    }
    // ----------- end of fallback ----------------------------

    let Some(result) = result else {
        no_method(format!(
            "{msg}\nNo algorithms are implemented to solve equation {f}"
        ))
    };

    let mut result = remove_duplicate_solutions(result);

    if flags.simplify() {
        for d in result.iter_mut() {
            for (_, v) in d.iter_mut() {
                *v = need::simplify(v);
            }
        }
        // Simplification might reveal more duplicates
        result = remove_duplicate_solutions(result);
        // we just simplified the solution so we now set the flag to
        // False so the simplification doesn't happen again in checksol()
        flags.simplify = Some(false);
    }

    if checkdens {
        // reject any result that makes any denom. affirmatively 0;
        // if in doubt, keep it
        let dens = simple_dens(f, symbols);
        result.retain_mut(|r| {
            !dens
                .iter()
                .any(|d| checksol_dict(d, r, &flags) == Some(true))
        });
    }
    if check {
        // keep only results if the check is not False
        result.retain_mut(|r| checksol_dict(&f_num, r, &flags) != Some(false));
    }
    result
}

/// `_solve` of a Piecewise.
fn solve_piecewise(f: &Expr, symbol: &Expr, flags: &Flags) -> Vec<Sol> {
    let mut f = f.clone();
    if f.args().iter().any(|p| p.arg(0).is_zero() == Some(true)) {
        f = need::simplify(&f); // failure imminent w/o help
        if !f.is_Piecewise() {
            not_ported("a Piecewise that simplify makes something else, in _solve");
        }
    }
    let mut result = Vec::new();
    let mut neg = s::true_();
    for pair in f.args() {
        let (expr, cnd) = (pair.arg(0), pair.arg(1));
        // the explicit condition for this expr is the current cond
        // and none of the previous conditions
        let cond = and(vec![neg.clone(), cnd.clone()]);
        neg = and(vec![neg, not(&cond)]);

        if expr.is_zero() == Some(true) && !need::simplify(&cond).is_cls(C::BooleanFalse) {
            no_method(format!(
                "\nAn expression is already zero when {cond}. This means that in\n\
                 this *region* the solution is zero but solve can only represent\n\
                 discrete, not interval, solutions. If this is a spurious\n\
                 interval it might be resolved with simplification of the\n\
                 Piecewise conditions."
            ));
        }
        for candidate in vsolve(expr, symbol, flags) {
            if result.contains(&candidate) {
                // an unconditional value was already there
                continue;
            }
            let v = catch_kind(ErrorKind::TypeError, || {
                let v = cond.subs(symbol, &candidate);
                if v.is_a(Tag::BooleanFunction) || v.is_Relational() {
                    // unconditionally take the simplification of v
                    polys::simplify_ratio2(&v)
                } else {
                    v
                }
            });
            match v {
                None => {} // incompatible type with condition(s)
                Some(v) if v.is_cls(C::BooleanFalse) => {}
                Some(v) if v.is_cls(C::BooleanTrue) => add_unique(&mut result, candidate),
                Some(v) => add_unique(
                    &mut result,
                    piecewise(vec![(candidate, v), (s::nan(), s::true_())]),
                ),
            }
        }
    }
    // solutions already checked and simplified
    // ****************************************
    dicts(symbol, result)
}

/// `_as_base_q(x)`: `(b**e, q)` for `x = b**(p*e/q)` where `p/q` is the
/// leading Rational of the exponent of `x`, e.g.
/// `exp(-2*x/3) -> (exp(x), 3)`.
fn as_base_q(x: &Expr) -> (Expr, Int) {
    let (b, e) = x.as_base_exp();
    if e.is_Rational() {
        return (b, e.q().clone());
    }
    if !e.is_Mul() {
        return (x.clone(), Int::ONE);
    }
    let (c, ee) = e.as_coeff_Mul(false);
    if c.is_Rational() && !c.is_cls(C::One) {
        // c could be a Float
        return (ops::pow(&b, &ee), c.q().clone());
    }
    (x.clone(), Int::ONE)
}

/// The part of `_solve` for `len(gens) > 1`.
fn solve_generators(
    f_num: &Expr,
    symbol: &Expr,
    gens: &[Expr],
    check: bool,
    flags: &mut Flags,
    msg: &mut String,
) -> Option<Vec<Sol>> {
    let mut result = None;
    let (bases, qs): (Vec<Expr>, Vec<Int>) = gens.iter().map(as_base_q).unzip();
    let bases = unique(bases);

    if bases.len() > 1 || !qs.iter().all(Int::is_one) {
        let mut funcs = bases;
        funcs.retain(|b| b.is_Function());

        let is_trig = |e: &Expr| e.is_a(Tag::TrigonometricFunction);
        let trig: Vec<Expr> = funcs.iter().filter(|f| is_trig(f)).cloned().collect();
        if trig.len() == funcs.len() && trig.len() > 1 {
            let mut newf = None;
            if f_num.is_Add() && f_num.args().len() == 2 {
                // check for sin(x)**p = cos(x)**p
                let mut args = f_num.args().to_vec();
                let mut t: Vec<Vec<Expr>> = args
                    .iter()
                    .map(|i| {
                        let mut found = atoms(i, &[Pattern::Tag(Tag::Function)]);
                        found.retain(|e| trig.contains(e));
                        found
                    })
                    .collect();
                if t.iter().all(|i| i.len() == 1) {
                    if t[0][0].is_cls(C::Cos) {
                        t.reverse();
                        args.reverse();
                    }
                    let (a, b) = (&t[0][0], &t[1][0]);
                    if a.is_cls(C::Sin) && b.is_cls(C::Cos) && a.arg(0) == b.arg(0) {
                        // sin(x) + cos(x) = 0 -> tan(x) + 1 = 0
                        let ratio = need::tr2i(&(&args[0] / &args[1])) + 1;
                        let (n, d) = ratio.as_numer_denom();
                        if d.is_Number() {
                            newf = Some(n);
                        }
                    }
                }
            }
            let newf = newf.unwrap_or_else(|| need::tr1(f_num).rewrite("tan"));
            if newf != *f_num {
                // don't check the rewritten form --check
                // solutions in the un-rewritten form below
                flags.check = Some(false);
                result = Some(solve_single(&newf, symbol, flags.clone()));
                flags.check = Some(check);
            }
        }

        // just a simple case - see if replacement of single function
        // clears all symbol-dependent functions, e.g.
        // log(x) - log(log(x) - 1) - 3 can be solved even though it has
        // two generators.
        if result.is_none() && !funcs.is_empty() {
            let f1 = &ordered(funcs)[0]; // shallowest function first
            let t = dummy(Some("t"), &[]);
            // perform the substitution
            let ftry = f_num.subs(f1, &t);

            // if no Functions left, we can proceed with usual solve
            if !ftry.has(symbol) {
                let cv_sols = solve_single(&ftry, &t, flags.clone());
                let cv_inv = first(ordered(vsolve(&(&t - f1), symbol, flags)));
                result = Some(dicts(
                    symbol,
                    cv_sols.iter().map(|sol| subs_dict(&cv_inv, sol)),
                ));
            }
        }

        if result.is_none() {
            let gens: Vec<String> = gens.iter().map(|g| g.to_string()).collect();
            *msg = format!("multiple generators [{}]", gens.join(", "));
        }
    } else {
        // e.g. case where gens are exp(x), exp(-x)
        let u = &bases[0];
        let t = dummy(Some("t"), &[]);
        let inv = vsolve(&(u - &t), symbol, flags);
        if ispow(u) {
            // this will be resolved by factor in _tsolve but we might
            // as well try a simple expansion here to get things in
            // order so something like the following will work now without
            // having to factor:
            //
            // >>> eq = (exp(I*(-x-2))+exp(I*(x+2)))
            // >>> eq.subs(exp(x),y)  # fails
            // exp(I*(-x - 2)) + exp(I*(x + 2))
            // >>> eq.expand().subs(exp(x),y)  # works
            // y**I*exp(2*I) + y**(-I)*exp(-2*I)
            let expand = |p: &Expr| {
                let (b, e) = p.as_base_exp();
                expand_power_exp(&ops::pow(&b, &expand_mul(&e, true)), true)
            };
            let ftry = replace_where(f_num, &|w| w.is_Pow() || is_exp(w), &expand).subs(u, &t);
            if !ftry.has(symbol) {
                let soln = solve_single(&ftry, &t, flags.clone());
                let values = inv
                    .iter()
                    .flat_map(|i| soln.iter().map(move |s| subs_dict(i, s)));
                result = Some(dicts(symbol, values));
            }
        }
    }
    result
}

/// The part of `_solve` that uses `roots`, for one generator.
fn solve_roots(p: &Poly, symbol: &Expr, check: &mut bool, flags: &mut Flags) -> Option<Vec<Sol>> {
    let deg = p.degree(None);
    let soln = p.roots(&[
        ("cubics", flags.cubics.unwrap_or(false)),
        ("quartics", flags.quartics.unwrap_or(false)),
        ("quintics", flags.quintics.unwrap_or(false)),
    ]);
    let count = soln.values().sum::<usize>() as i64;
    let mut soln: Vec<Expr> = soln.keys().cloned().collect();
    if deg.is_some_and(|deg| count < deg) {
        // e.g. roots(32*x**5 + 400*x**4 + 2032*x**3 +
        //            5000*x**2 + 6250*x + 3189) -> {}
        // so all_roots is used and RootOf instances are
        // returned *unless* the system is multivariate
        // or high-order EX domain.
        match catch_kind(NotImplementedError, || p.all_roots()) {
            Some(all) => soln = all,
            None if !flags.incomplete.unwrap_or(true) => no_method(
                "\nNeither high-order multivariate polynomials nor sorting of EX-\n\
                 domain polynomials is supported. If you want to see any results,\n\
                 pass keyword incomplete=True to solve; to see numerical values\n\
                 of roots for univariate expressions, use nroots.",
            ),
            None => {}
        }
    }

    let u = p.generator();
    if u != *symbol {
        let t = dummy(Some("t"), &[]);
        // perhaps _tsolve can handle f_num if this is not implemented
        soln = catch_kind(NotImplementedError, || {
            let inv = vsolve(&(&u - &t), symbol, flags);
            unique(
                inv.iter()
                    .flat_map(|i| soln.iter().map(|s| i.subs(&t, s)))
                    .collect::<Vec<_>>(),
            )
        })?;
    } else {
        *check = false; // only dens need to be checked
    }
    if soln.len() > 2 {
        // if the flag wasn't set then unset it since high-order
        // results are quite long. Perhaps one could base this
        // decision on a certain critical length of the
        // roots. In addition, wester test M2 has an expression
        // whose roots can be shown to be real with the
        // unsimplified form of the solution whereas only one of
        // the simplified forms appears to be real.
        flags.simplify = Some(flags.simplify.unwrap_or(false));
    }
    Some(dicts(symbol, soln))
}

/// `strategies.rl.rebuild(expr)`.
fn rebuild(e: &Expr) -> Expr {
    if e.is_Atom() {
        e.clone()
    } else {
        e.func(e.args().iter().map(rebuild).collect())
    }
}

/// `integer_log(n, b)` for `b >= 2`.
fn integer_log(n: &Int, b: &Int) -> (u64, bool) {
    if n.is_negative() {
        if *b != 2 {
            return (0, false);
        }
        return (integer_log(&n.abs(), b).0, false);
    }
    if n.is_zero() {
        raise(ValueError, "n cannot be 0");
    }
    // the largest e with b**e <= n, and whether they are equal
    let (mut e, mut power) = (0, Int::ONE);
    loop {
        let next = &power * b;
        if next > *n {
            return (e, power == *n);
        }
        power = next;
        e += 1;
    }
}

/// `_tsolve(eq, sym, **flags)`: `_solve` for a transcendental equation. None
/// if no method was known to get a solution.
pub fn tsolve(eq: &Expr, sym: &Expr, mut flags: Flags) -> Option<Vec<Expr>> {
    let saw = flags
        .tsolve_saw
        .get_or_insert_with(Default::default)
        .clone();
    if saw.borrow().contains(eq) {
        return None;
    }
    saw.borrow_mut().push(eq.clone());

    let (mut rhs, mut lhs) = invert(eq, std::slice::from_ref(sym), false);

    if lhs == *sym {
        return Some(vec![rhs]);
    }
    let found = catch_kind(NotImplementedError, || {
        tsolve_inverted(eq, &lhs, &rhs, sym, &flags)
    });
    if let Some(Some(done)) = found {
        return done;
    }

    // maybe it is a lambert pattern
    if flags.bivariate.take().unwrap_or(true) {
        // lambert forms may need some help being recognized, e.g. changing
        // 2**(3*x) + x**3*log(2)**3 + 3*x**2*log(2)**2 + 3*x*log(2) + 1
        // to 2**(3*x) + (x*log(2) + 1)**3

        // make generator in log have exponent of 1
        let logs = atoms(eq, &[Pattern::Class(C::Log)]);
        let mut spow: Option<Expr> = None;
        for i in logs
            .iter()
            .flat_map(|j| atoms(j, &[Pattern::Class(C::Pow)]))
            .filter(|i| i.arg(0) == sym)
        {
            let e = i.arg(1);
            if spow.as_ref().is_none_or(|s| ops::lt(e, s).truthy()) {
                spow = Some(e.clone());
            }
        }
        if let Some(spow) = spow.filter(|s| !s.is_cls(C::One)) {
            let p = ops::pow(sym, &spow);
            let u = dummy(Some("bivariate-cov"), &[]);
            let ueq = eq.subs(&p, &u);
            if !has_free(&ueq, &[Pattern::Expr(sym.clone())]) {
                let sol = vsolve(&ueq, &u, &flags);
                let inv = vsolve(&(&p - &u), sym, &Flags::default());
                return Some(
                    inv.iter()
                        .flat_map(|i| sol.iter().map(|s| i.subs(&u, s)))
                        .collect(),
                );
            }
        }

        let mut g = filtered_gens(as_poly(eq), sym);
        let mut up_or_log = Vec::new();
        for gi in &g {
            // (a Pow with base E is exp here)
            if is_exp(gi) || gi.is_cls(C::Log) {
                add_unique(&mut up_or_log, gi.clone());
            } else if gi.is_Pow() {
                let gisimp = powdenest(&expand_power_exp(gi, true));
                if gisimp.is_Pow() && gisimp.arg(1).free_symbols().contains(sym) {
                    add_unique(&mut up_or_log, gi.clone());
                }
            }
        }
        let zeros: Sol = up_or_log.into_iter().map(|g| (g, s::zero())).collect();
        let eq_down = subs_dict(
            &expand_log(&expand_power_exp(eq, true), true, false, false),
            &zeros,
        );
        let eq = expand_power_exp(&(polys::factor_deep(&eq_down) + (eq - &eq_down)), true);
        (rhs, lhs) = invert(&eq, std::slice::from_ref(sym), false);
        if lhs.has(sym) {
            let sols = catch_kind(NotImplementedError, || {
                g = filtered_gens(as_poly(&lhs), sym);
                let eq = &lhs - &rhs;
                let mut sols = solve_lambert(&eq, sym, &g);
                // use a simplified form if it satisfies eq
                // and has fewer operations
                for s in sols.iter_mut() {
                    let ns = need::nsimplify(s);
                    if ns != *s && count_ops(&ns) <= count_ops(s) {
                        let ok = checksol(&eq, sym, &ns, &Flags::default())
                            .or_else(|| equals(&eq.subs(sym, &ns), &s::zero()));
                        if ok == Some(true) {
                            *s = ns;
                        }
                    }
                }
                sols
            });
            if sols.is_some() {
                return sols;
            }
            // maybe it's a convoluted function
            if let [x, y] = g.as_slice() {
                let sols = catch_kind(NotImplementedError, || {
                    let Some((g, p, u)) = bivariate_type(&(&lhs - &rhs), x, y) else {
                        no_method("")
                    };
                    flags.bivariate = Some(false);
                    let inversion = tsolve(&(&g - &u), sym, flags.clone())?;
                    if inversion.is_empty() {
                        return None;
                    }
                    let sol = vsolve(&p, &u, &flags);
                    Some(unique(
                        inversion
                            .iter()
                            .flat_map(|i| sol.iter().map(|s| i.subs(&u, s)))
                            .collect::<Vec<_>>(),
                    ))
                });
                if let Some(Some(sols)) = sols {
                    return Some(sols);
                }
            }
        }
    }

    if flags.force.take().unwrap_or(true) {
        flags.force = Some(false);
        let (pos, reps) = need::posify(&(&lhs - &rhs));
        if rhs.is_cls(C::ComplexInfinity) {
            return Some(vec![]);
        }
        let u = reps
            .iter()
            .find(|(_, s)| *s == sym)
            .map_or(sym, |(u, _)| u)
            .clone();
        if pos.has(&u) {
            let soln = catch_kind(NotImplementedError, || {
                vsolve(&pos, &u, &flags)
                    .iter()
                    .map(|s| subs_dict(s, &reps))
                    .collect()
            });
            if soln.is_some() {
                return soln;
            }
        }
    }
    None
}

/// `e.as_poly()` where the code takes it for granted that there is one.
fn as_poly(e: &Expr) -> Poly {
    match Poly::as_poly(e, &[], PolyArgs::default()) {
        Some(p) => p,
        None => raise(
            ErrorKind::AttributeError,
            "'NoneType' object has no attribute 'gens'",
        ),
    }
}

/// The body of the first `try` in `_tsolve`: None if it falls through,
/// else what is returned.
fn tsolve_inverted(
    eq: &Expr,
    lhs: &Expr,
    rhs: &Expr,
    sym: &Expr,
    flags: &Flags,
) -> Option<Option<Vec<Expr>>> {
    let solve = |e: Expr| Some(Some(vsolve(&e, sym, flags)));
    if lhs.is_Add() {
        // it's time to try factoring; powdenest is used
        // to try get powers in standard form for better factoring
        let f = need::factor(&powdenest(&(lhs - rhs)));
        if f.is_Mul() {
            return solve(f);
        }
        if rhs.truthy() {
            let f = logcombine(lhs, flags.force.unwrap_or(true));
            let query = ReplaceQuery::Type(Pattern::Class(C::Log));
            if f.count(&query) != lhs.count(&query) {
                if f.is_cls(C::Log) {
                    return solve(f.arg(0) - exp(rhs));
                }
                return Some(tsolve(&(&f - rhs), sym, flags.clone()));
            }
        }
    } else if lhs.is_Pow() {
        let (base, e) = (lhs.arg(0), lhs.arg(1));
        if e.is_Integer() && lhs - rhs != *eq {
            return solve(lhs - rhs);
        }

        if !e.free_symbols().contains(sym) {
            return solve(base - ops::pow(rhs, &(s::one() / e)));
        }

        // _tsolve calls this with Dummy before passing the actual number in.
        if rhs.free_symbols().iter().any(|t| t.is_Dummy()) {
            no_method(""); // _tsolve will call here again...
        }

        // a ** g(x) == 0
        if !rhs.truthy() {
            // f(x)**g(x) only has solutions where f(x) == 0 and g(x) != 0 at
            // the same place
            let mut sol_base = vsolve(base, sym, flags);
            sol_base.retain(|s| !e.subs(sym, s).is_cls(C::Zero));
            return Some(Some(sol_base));
        }

        // a ** g(x) == b
        if !base.has(sym) {
            return Some(Some(solve_exponential(base, e, rhs, sym, flags)));
        }
        // f(x) ** g(x) == c
        return Some(Some(solve_general_power(eq, lhs, rhs, sym, flags)));
    } else if lhs.is_Function() && lhs.args().len() == 1 {
        let pi = s::pi();
        // multi_inverses: these are functions that have multiple inverse
        // values per period
        let inverses = match lhs.cls() {
            // sin(x) = 1/3 -> x - asin(1/3) & x - (pi - asin(1/3))
            C::Sin => {
                let a = call(C::Asin, vec![rhs.clone()]);
                Some([a.clone(), pi - a])
            }
            C::Cos => {
                let a = call(C::Acos, vec![rhs.clone()]);
                Some([a.clone(), pi * 2 - a])
            }
            _ => None,
        };
        if let Some(inverses) = inverses {
            let mut soln = Vec::new();
            for i in inverses {
                for v in vsolve(&(lhs.arg(0) - i), sym, flags) {
                    add_unique(&mut soln, v);
                }
            }
            return Some(Some(soln));
        } else if lhs.is_cls(C::LambertW) {
            return solve(lhs.arg(0) - rhs * exp(rhs));
        }
    }

    let rewrite = rebuild(&lhs.rewrite("exp")); // avoid rewrites involving evaluate=False
    if rewrite != *lhs {
        return solve(rewrite - rhs);
    }
    None
}

/// `a**g(x) == b`, in `_tsolve`.
fn solve_exponential(base: &Expr, e: &Expr, rhs: &Expr, sym: &Expr, flags: &Flags) -> Vec<Expr> {
    if base.is_cls(C::Zero) {
        return vsolve(e, sym, flags); // (rhs is not 0 here)
    }

    // Gets most solutions...
    let (rhs_base, rhs_exp) = rhs.as_base_exp();
    let mut sol = if *base == rhs_base {
        // handles case when bases are equal
        vsolve(&(e - rhs_exp), sym, flags)
    } else {
        // handles cases when bases are not equal and exp
        // may or may not be equal
        let f = exp(&(log(base) * e)) - exp(&log(rhs));
        vsolve(&f, sym, flags)
    };

    // Check for duplicate solutions
    let equal = |expr1: &Expr, expr2: &Expr| {
        let d = dummy(None, &[]);
        checksol(&(expr1 - &d), &d, expr2, &Flags::default()).or_else(|| {
            if need::nsimplify(expr1) != need::nsimplify(expr2) {
                return Some(false);
            }
            // they might be coincidentally the same
            // so check more rigorously
            equals(expr1, expr2)
        })
    };

    // Guess a rational exponent
    let e_rat = need::nsimplify(&(log(&ops::abs(rhs)) / log(&ops::abs(base))));
    let e_rat = need::simplify(&need::posify(&e_rat).0);
    let (n, d) = fraction(&e_rat, false);
    let dif = ops::pow(base, &n) - ops::pow(rhs, &d);
    if dif.expand(true, &Hints::default()).is_cls(C::Zero) {
        sol.retain(|s| equal(&e.subs(sym, s), &e_rat) != Some(true));
        sol.extend(vsolve(&(e - &e_rat), sym, flags));
    }
    unique(sol)
}

/// `f(x)**g(x) == c`, in `_tsolve`.
fn solve_general_power(eq: &Expr, lhs: &Expr, rhs: &Expr, sym: &Expr, flags: &Flags) -> Vec<Expr> {
    let (base, e) = (lhs.arg(0), lhs.arg(1));
    let mut sol = Vec::new();
    let logform = e * log(base) - log(rhs);
    if logform != lhs - rhs
        && let Some(found) = catch_kind(NotImplementedError, || vsolve(&logform, sym, flags))
    {
        sol.extend(found);
    }

    // Collect possible solutions and check with substitution later.
    let mut check = Vec::new();
    if rhs.is_cls(C::One) {
        // f(x) ** g(x) = 1 -- g(x)=0 or f(x)=+-1
        check.extend(vsolve(e, sym, flags));
        check.extend(vsolve(&(base - 1), sym, flags));
        check.extend(vsolve(&(base + 1), sym, flags));
    } else if rhs.is_Rational() {
        let (p, q) = (rhs.p().clone(), rhs.q().clone());
        let divisors = |n: &Int| with_nt(|nt| rsympy_ntheory::divisors(nt, &n.abs()));
        for d in divisors(&p).into_iter().filter(|i| !i.is_one()) {
            let (n, t) = integer_log(&p, &d);
            if !t {
                continue; // rhs.p != d**b
            }
            for s in divisors(&q) {
                if s.pow(n) == q {
                    let r = Expr::rational(d.clone(), s);
                    check.extend(vsolve(&(base - &r), sym, flags));
                    check.extend(vsolve(&(base + &r), sym, flags));
                    check.extend(vsolve(&(e - Expr::integer(n)), sym, flags));
                }
            }
        }
    } else if rhs.is_irrational() == Some(true) {
        let (b_l, e_l) = base.as_base_exp();
        let (n, d) = (&e_l * e).as_numer_denom();
        let (rb, re) = need::sqrtdenest(rhs).as_base_exp();
        let denest = |v: Vec<Expr>| v.iter().map(need::sqrtdenest).collect::<Vec<_>>();
        check = denest(vsolve(&(base - rb), sym, flags));
        check.extend(denest(vsolve(&(e - re), sym, flags)));
        let e_ld = &e_l * &d;
        if !e_ld.is_cls(C::One) {
            let f = ops::pow(&b_l, &n) - ops::pow(rhs, &e_ld);
            check.extend(vsolve(&f, sym, flags));
        }
    }
    for s in check {
        let ok = checksol(eq, sym, &s, &Flags::default())
            .or_else(|| equals(&eq.subs(sym, &s), &s::zero()));
        if ok == Some(true) {
            sol.push(s);
        }
    }
    unique(sol)
}
