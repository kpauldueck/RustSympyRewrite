//! `_transolve` (exponential and logarithmic equations), `_is_lambert`, and
//! the equations with one `Mod`.

use rsympy_core::ctx::with_nt;
use rsympy_core::error::{ErrorKind, catch, catch_kind, raise, reraise};
use rsympy_core::expand::expand_log;
use rsympy_core::expr::Expr;
use rsympy_core::facts::Fact;
use rsympy_core::functions::exponential::is_exp;
use rsympy_core::functions::lambda::{self, lambda};
use rsympy_core::functions::{abs, im, log, mod_};
use rsympy_core::numbers::s;
use rsympy_core::powsimp::powdenest;
use rsympy_core::sets::{is_subset, naturals0};
use rsympy_core::simplify::logcombine;
use rsympy_ntheory::divisors;

use super::*;

/// `_is_modular(f, symbol)`. None (which counts as False) if it is not known
/// whether the modulus is an integer.
pub fn is_modular(f: &Expr, symbol: &Expr) -> Option<bool> {
    if !f.has_cls(C::Mod) {
        return Some(false);
    }
    // extract modterms from f.
    let modterms = atoms(f, &[Pattern::Class(C::Mod)]);
    let [modterm] = modterms.as_slice() else {
        return Some(false); // only one Mod should be present
    };
    if !modterm.arg(0).has(symbol) {
        return Some(false); // B-> function of symbol
    }
    if modterm.arg(1).is_integer()? {
        // free from other funcs
        Some(term_factors(f).iter().any(|term| term.is_cls(C::Mod)))
    } else {
        Some(false)
    }
}

/// `e.p` of a Rational.
fn numerator(e: &Expr) -> Int {
    if !e.is_Rational() {
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'p'", e.class_name()),
        );
    }
    e.p()
}

/// `_invert_modular(modterm, rhs, n, symbol)`.
pub fn invert_modular(modterm: &Expr, rhs: &Expr, n: &Expr, symbol: &Expr) -> (Expr, Expr) {
    let [a, m] = modterm.args() else {
        raise(
            ErrorKind::ValueError,
            "a modterm that evaluated is no pair to unpack",
        );
    };
    let unchanged = || (modterm.clone(), rhs.clone());
    let nothing = || (symbol.clone(), s::empty_set());

    if rhs.is_integer() == Some(false) {
        return nothing();
    }
    if rhs.is_real() == Some(false)
        || term_factors(a)
            .iter()
            .any(|term| term.is_real() == Some(false))
    {
        // Check for complex arguments
        return unchanged();
    }
    if ops::ge(&abs(rhs), &abs(m)).truthy() {
        // if rhs has value greater than value of m.
        return nothing();
    }

    // m*n + r
    let every = |r: &Expr| lambda(n, &ops::add(&ops::mul(m, n), r));
    if a == symbol {
        return (symbol.clone(), image_set(&every(rhs), vec![integers()]));
    }

    if a.is_Add() {
        // g + h = a
        let (g, h) = independent(a, symbol, None);
        if !g.is_cls(C::Zero) {
            let x_indep_term = ops::sub(rhs, &mod_(&g, m));
            return invert_modular(&mod_(&h, m), &mod_(&x_indep_term, m), n, symbol);
        }
    }

    if a.is_Mul() {
        // g*h = a
        let (g, h) = independent(a, symbol, None);
        if !g.is_cls(C::One) {
            let x_indep_term = ops::mul(rhs, &need::invert(&g, m));
            return invert_modular(&mod_(&h, m), &mod_(&x_indep_term, m), n, symbol);
        }
    }

    if a.is_Pow() {
        // base**expo = a
        let (base, expo) = (a.arg(0), a.arg(1));
        if expo.has(symbol) && !base.has(symbol) {
            // remainder -> solution independent of n of equation.
            // m, rhs are made coprime by dividing number_gcd(m, rhs)
            if !m.is_Integer() && rhs.is_Integer() && base.is_Integer() {
                return unchanged();
            }
            let (m_p, rhs_p) = (numerator(m), numerator(rhs));
            let mdiv = m_p
                .floor_div(&m_p.gcd(&rhs_p))
                .unwrap_or_else(|_| raise(ErrorKind::ZeroDivisionError, "division by zero"));
            let base_p = numerator(base);
            let Some(remainder) = catch_kind(ErrorKind::ValueError, || {
                need::discrete_log(&mdiv, &rhs_p, &base_p)
            }) else {
                return unchanged(); // log does not exist
            };
            // period -> coefficient of n in the solution and also referred
            // as the least period of expo in which it is repeats itself.
            // (a**(totient(m)) - 1) divides m.
            let mut period = numerator(&call(C::Totient, vec![m.clone()]));
            // there might a lesser period exist than totient(m).
            let modulus = m_p.div_exact(&m_p.gcd(&base_p));
            let least = with_nt(|nt| divisors(nt, &period))
                .into_iter()
                .find(|p| base_p.pow_mod(p, &modulus).is_ok_and(|r| r == 1));
            if let Some(p) = least {
                period = p;
            }
            // recursion is not applied here since _invert_modular is
            // currently not smart enough to handle infinite rhs as here
            // expo has infinite rhs = ImageSet(..., S.Naturals0).
            let body = ops::add(
                &ops::mul(&Expr::integer(period), n),
                &Expr::integer(remainder),
            );
            return (
                expo.clone(),
                image_set(&lambda(n, &body), vec![naturals0()]),
            );
        } else if base.has(symbol) && !expo.has(symbol) {
            let remainder_list = match catch(|| need::nthroot_mod_all(rhs, expo, m)) {
                Ok(l) if l.is_empty() => return nothing(),
                Ok(l) => l,
                Err(e)
                    if e.kind.is_subclass_of(ErrorKind::ValueError)
                        || e.kind.is_subclass_of(ErrorKind::NotImplementedError) =>
                {
                    return unchanged();
                }
                Err(e) => reraise(e),
            };
            let mut g_n = s::empty_set();
            for rem in remainder_list {
                g_n = union(vec![g_n, image_set(&every(&rem), vec![integers()])]);
            }
            return (base.clone(), g_n);
        }
    }
    unchanged()
}

/// `_solve_modular(f, symbol, domain)`.
pub fn solve_modular(f: &Expr, symbol: &Expr, domain: &Expr) -> Expr {
    // extract modterm and g_y from f
    let unsolved_result = unsolved(f, symbol, domain);
    let Some(modterm) = atoms(f, &[Pattern::Class(C::Mod)]).into_iter().next() else {
        raise(ErrorKind::IndexError, "list index out of range")
    };
    let mut rhs = ops::mul(&s::negative_one(), &f.subs(&modterm, &s::zero()));
    match f.as_coefficients_dict(&[]).get(&modterm) {
        // checks if coefficient of modterm is negative in main equation.
        Some(c) if c.is_negative() == Some(true) => rhs = ops::mul(&rhs, &s::negative_one()),
        Some(_) => {}
        None => raise(
            ErrorKind::AttributeError,
            "'int' object has no attribute 'is_negative'",
        ),
    }
    if is_subset(domain, &integers()) != Some(true) {
        return unsolved_result;
    }
    if rhs.has(symbol) {
        // TODO Case: A-> function of symbol, can be extended here
        // in future.
        return unsolved_result;
    }

    let n = dummy(Some("n"), &[(Fact::Integer, true)]);
    let (f_x, g_n) = invert_modular(&modterm, &rhs, &n, symbol);

    if f_x == modterm && g_n == rhs {
        return unsolved_result;
    }
    if f_x == *symbol {
        if !domain.is_cls(C::Integers) {
            return intersection(vec![domain.clone(), g_n]);
        }
        return g_n;
    }

    if g_n.is_cls(C::ImageSet) {
        let lamda_expr = lambda::expr(g_n.arg(0));
        let lamda_vars = tuple(lambda::variables(g_n.arg(0)));
        let base_sets = &g_n.args()[1..];
        let over = |body: &Expr| image_set(&lambda(&lamda_vars, body), base_sets.to_vec());
        let sol_set = solveset_(&ops::sub(&f_x, &lamda_expr), symbol, &integers(), false);
        let sol_set = if is_finite_set(&sol_set) {
            let mut tmp_sol = s::empty_set();
            for sol in sol_set.args() {
                tmp_sol = union(vec![tmp_sol, over(sol)]);
            }
            tmp_sol
        } else {
            over(&sol_set)
        };
        return intersection(vec![domain.clone(), sol_set]);
    }
    unsolved_result
}

/// `_term_factors(f)`: the factors of all the terms of `f`.
pub fn term_factors(f: &Expr) -> Vec<Expr> {
    f.add_args().iter().flat_map(Expr::mul_args).collect()
}

/// `_solve_exponential(lhs, rhs, symbol, domain)`.
pub fn solve_exponential(lhs: &Expr, rhs: &Expr, symbol: &Expr, domain: &Expr) -> Expr {
    let unsolved_result = unsolved(&ops::sub(lhs, rhs), symbol, domain);
    let newlhs = powdenest(lhs);
    if *lhs != newlhs {
        // it may also be advantageous to factor the new expr
        let neweq = need::factor(&ops::sub(&newlhs, rhs));
        if neweq != ops::sub(lhs, rhs) {
            return solveset_(&neweq, symbol, domain, false); // try again with _solveset
        }
    }
    if !(lhs.is_Add() && lhs.args().len() == 2) {
        // solving for the sum of more than two powers is possible
        // but not yet implemented
        return unsolved_result;
    }
    if !rhs.is_cls(C::Zero) {
        return unsolved_result;
    }

    let terms = ordered(lhs.args().to_vec());
    let (a, b) = (&terms[0], &terms[1]);
    let a_term = independent(a, symbol, None).1;
    let b_term = independent(b, symbol, None).1;
    let (a_base, a_exp) = a_term.as_base_exp();
    let (b_base, b_exp) = b_term.as_base_exp();

    let zero = s::zero();
    let conditions = if in_reals(domain) {
        and(vec![
            ops::gt(&a_base, &zero),
            ops::gt(&b_base, &zero),
            equality(&im(&a_exp), &zero),
            equality(&im(&b_exp), &zero),
        ])
    } else {
        and(vec![unequality(&a_base, &zero), unequality(&b_base, &zero)])
    };

    let [l, r] = [a.clone(), ops::neg(b)].map(|i| expand_log(&log(&i), true, true, false));
    let solutions = solveset_(&ops::sub(&l, &r), symbol, domain, false);
    conditionset::new(symbol, &conditions, &solutions)
}

/// `_is_exponential(f, symbol)`: whether `symbol` appears in exponents only
/// (and does appear).
pub fn is_exponential(f: &Expr, symbol: &Expr) -> bool {
    let mut rv = false;
    for expr_arg in term_factors(f) {
        if !expr_arg.free_symbols().contains(symbol) {
            continue;
        }
        if expr_arg.is_Pow() && !expr_arg.arg(0).free_symbols().contains(symbol)
            || is_exp(&expr_arg)
        {
            rv = true; // symbol in exponent
        } else {
            return false; // dependent on symbol in non-exponential way
        }
    }
    rv
}

/// `_solve_logarithm(lhs, rhs, symbol, domain)`.
pub fn solve_logarithm(lhs: &Expr, rhs: &Expr, symbol: &Expr, domain: &Expr) -> Expr {
    let new_lhs = logcombine(lhs, true);
    let new_f = ops::sub(&new_lhs, rhs);
    solveset_(&new_f, symbol, domain, false)
}

/// `_is_logarithmic(f, symbol)`: whether every term of `f` with `symbol`
/// has it in one logarithm only.
pub fn is_logarithmic(f: &Expr, symbol: &Expr) -> bool {
    let mut rv = false;
    for term in f.add_args() {
        let mut saw_log = false;
        for term_arg in term.mul_args() {
            if !term_arg.free_symbols().contains(symbol) {
                continue;
            }
            // more than one log in term, or dependent on symbol in non-log way
            if saw_log || !term_arg.is_cls(C::Log) {
                return false;
            }
            saw_log = true;
        }
        rv |= saw_log;
    }
    rv
}

/// `_is_lambert(f, symbol)`: whether `f` may be solvable with the Lambert
/// W function.
pub fn is_lambert(f: &Expr, symbol: &Expr) -> bool {
    let term_factors = term_factors(&expand(f));
    let with_symbol: Vec<&Expr> = term_factors.iter().filter(|arg| arg.has(symbol)).collect();
    // total number of symbols, and of trigonometric terms in equation
    let no_of_symbols = with_symbol.len();
    let no_of_trig = term_factors
        .iter()
        .filter(|arg| arg.has_a(Tag::HyperbolicFunction) || arg.has_a(Tag::TrigonometricFunction))
        .count();

    if f.is_Add() && no_of_symbols >= 2 {
        // `log`, `HyperbolicFunction`, `TrigonometricFunction` should have
        // symbols and no_of_trig < no_of_symbols
        let lambert_func = |arg: &&Expr| {
            arg.is_cls(C::Log)
                || arg.is_a(Tag::HyperbolicFunction)
                || arg.is_a(Tag::TrigonometricFunction)
        };
        if with_symbol.iter().any(lambert_func) {
            return no_of_trig < no_of_symbols;
        }
        // here, `Pow`, `exp` exponent should have symbols
        return term_factors
            .iter()
            .any(|arg| arg.as_base_exp().1.has(symbol) && (arg.is_Pow() || is_exp(arg)));
    }
    false
}

/// `_transolve(f, symbol, domain)`.
pub fn transolve(f: &Expr, symbol: &Expr, domain: &Expr) -> Expr {
    // invert_complex handles the call to the desired inverter based
    // on the domain specified.
    let (lhs, rhs_s) = invert(f, &s::zero(), symbol, domain);
    if !is_finite_set(&rhs_s) {
        return rhs_s;
    }
    let [rhs] = rhs_s.args() else {
        raise(ErrorKind::AssertionError, "");
    };
    if !lhs.is_Add() {
        return unsolved(f, symbol, domain);
    }
    // add_type(lhs, rhs, symbol, domain)
    if is_exponential(&lhs, symbol) {
        solve_exponential(&lhs, rhs, symbol, domain)
    } else if is_logarithmic(&lhs, symbol) {
        solve_logarithm(&lhs, rhs, symbol, domain)
    } else {
        unsolved(&ops::sub(&lhs, rhs), symbol, domain)
    }
}
