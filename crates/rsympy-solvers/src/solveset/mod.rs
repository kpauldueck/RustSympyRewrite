//! `sympy.solvers.solveset`: equations and systems, with sets as answers.
//!
//! - `invert`: `_invert` and its helpers;
//! - this file: `solveset`, the `_solve_*` helpers it chooses from,
//!   `solve_decomposition`, `solvify`;
//! - `transolve`: exponential, logarithmic and modular equations;
//! - `linear`: `linear_coeffs`, `linear_eq_to_matrix`, `linsolve`;
//! - `nonlin`: `substitution`, `nonlinsolve`;
//! - `route`: the Python arguments.
//!
//! What needs polys, simplify, `calculus.util` or another solver module goes
//! through [`crate::need_solveset`], so those branches raise `NotPortedYet` for now.

mod invert;
mod linear;
mod nonlin;
mod route;
mod transolve;

pub use invert::{
    invert, invert_abs, invert_complex, invert_complex_, invert_real, invert_real_,
    invert_trig_hyp_complex, invert_trig_hyp_real,
};
pub use linear::{
    Symbols, linear_coeffs, linear_coeffs_dict, linear_eq_to_rows, linsolve_dict, linsolve_eqs,
};
pub use nonlin::{nonlinsolve, substitution};
pub(crate) use route::{linsolve_route, route};
pub use transolve::{is_exponential, is_lambert, is_logarithmic, is_modular, transolve};

use rsympy_core::basic::{Pattern, atoms, xreplace};
use rsympy_core::binding::dummy_eq;
use rsympy_core::compare::ordered;
use rsympy_core::error::{ErrorKind, SympyError, catch, catch_kind, not_ported, raise, reraise};
use rsympy_core::expand::{
    expand_complex, expand_log, expand_mul, expand_multinomial, expand_trig,
};
use rsympy_core::expr::{AssumptionKey, Expr};
use rsympy_core::exprtools::fraction;
use rsympy_core::facts::Fact;
use rsympy_core::functions::lambda::{self, lambda};
use rsympy_core::functions::piecewise::{as_expr_set_pairs, piecewise_fold};
use rsympy_core::functions::{Hints, call, im, re};
use rsympy_core::logic::boolalg::and;
use rsympy_core::matching::{ReplaceOptions, ReplaceQuery, ReplaceValue, replace};
use rsympy_core::numbers::s;
use rsympy_core::ops;
use rsympy_core::py::PyDict;
use rsympy_core::relational::{equality, unequality};
use rsympy_core::sets::{
    self, complement, complexes, conditionset, finite_set, image_set, integers, intersection,
    interval_with, product_set, reals, union,
};
use rsympy_core::simplify::signsimp;
use rsympy_core::symbol::{dummy, symbol_with, wild};
use rsympy_core::traversal::{Keys, preorder_traversal};
use rsympy_core::{ClassId as C, Tag, add, mul};
use rsympy_num::InOrder;
use rsympy_num::Int;

use crate::need_solveset::{self as need, Poly};
use invert::{in_reals, independent, int, is_empty_set, is_infinite_constant, tuple};

/// `ConditionSet(symbol, Eq(f, 0), domain)`.
fn unsolved(f: &Expr, symbol: &Expr, domain: &Expr) -> Expr {
    conditionset::new(symbol, &equality(f, &s::zero()), domain)
}

fn is_condition_set(e: &Expr) -> bool {
    e.is_cls(C::ConditionSet)
}

fn is_finite_set(e: &Expr) -> bool {
    e.is_cls(C::FiniteSet)
}

/// `e.expand()`.
fn expand(e: &Expr) -> Expr {
    e.expand(true, &Hints::default())
}

fn dict1(k: &Expr, v: &Expr) -> PyDict<Expr, Expr> {
    [(k.clone(), v.clone())].into_iter().collect()
}

/// `isinstance(e, RootOf)`. (The class comes with polys.)
fn is_root_of(e: &Expr) -> bool {
    matches!(e.class_name(), "RootOf" | "ComplexRootOf")
}

/// Whether `err` is an exception class that `ErrorKind` may not have yet.
fn is_error(err: &SympyError, python_name: &str) -> bool {
    err.kind.python_name() == python_name
}

/// `_mexpand(expr, recursive=True)`.
fn mexpand_recursive(expr: &Expr) -> Expr {
    let mut expr = expr.clone();
    loop {
        let new = expand_mul(&expand_multinomial(&expr, true), true);
        if new == expr {
            return expr;
        }
        expr = new;
    }
}

/// `_masked(f, *atoms)`: `f` with the instances of `types` replaced by
/// Dummy symbols, and the replacements `(dummy, expression)`.
pub fn masked(f: &Expr, types: &[Pattern]) -> (Expr, Vec<(Expr, Expr)>) {
    let swap = |e: &Expr, old: &Expr, new: &Expr| {
        let query = ReplaceQuery::Expr(old.clone());
        let value = ReplaceValue::Expr(new.clone());
        replace(e, &query, &value, ReplaceOptions::default()).0
    };
    let mut mask: Vec<(Expr, Expr)> = Vec::new();
    for mut a in ordered(atoms(f, types)) {
        for (o, n) in &mask {
            a = swap(&a, o, n);
        }
        let name = format!("a{}", mask.len());
        mask.push((a, dummy(Some(&name), &[(Fact::Real, true)])));
    }
    let mut f = f.clone();
    for (o, n) in &mask {
        f = swap(&f, o, n);
    }
    let mask = mask.into_iter().rev().map(|(o, n)| (n, o)).collect();
    (f, mask)
}

/// `domain_check(f, symbol, p)`: False if `p` is infinite or any
/// subexpression of `f` is infinite or becomes so with `p` for `symbol`.
/// None (which counts as False) if `f` is a Piecewise without a case for `p`.
pub fn domain_check(f: &Expr, symbol: &Expr, p: &Expr) -> Option<bool> {
    if p.is_infinite() == Some(true) {
        return Some(false);
    }
    domain_check_(f, symbol, p)
}

/// `_domain_check(f, symbol, p)`.
fn domain_check_(f: &Expr, symbol: &Expr, p: &Expr) -> Option<bool> {
    if f.is_Atom() && f.is_finite() == Some(true) {
        return Some(true);
    } else if f.subs(symbol, p).is_infinite() == Some(true) {
        return Some(false);
    } else if f.is_Piecewise() {
        // Check the cases of the Piecewise in turn. There might be invalid
        // expressions in later cases that don't apply.
        for pair in f.args() {
            let condsubs = pair.arg(1).subs(symbol, p);
            if condsubs.is_cls(C::BooleanFalse) {
                continue;
            } else if condsubs.is_cls(C::BooleanTrue) {
                return domain_check_(pair.arg(0), symbol, p);
            }
            // We don't know which case of the Piecewise holds: give this
            // solution the benefit of the doubt.
            return Some(true);
        }
        // (the function ends without a return)
        return None;
    }
    Some(
        f.args()
            .iter()
            .all(|g| domain_check_(g, symbol, p) == Some(true)),
    )
}

/// `_is_finite_with_finite_vars(f, domain)`.
pub fn is_finite_with_finite_vars(f: &Expr, domain: &Expr) -> Option<bool> {
    let real = in_reals(domain);
    let assumptions = |x: &Expr| -> Vec<(Fact, bool)> {
        let kb = x.symbol_data().expect("a Symbol").assumptions0;
        let mut a: Vec<(Fact, bool)> = kb
            .items(false)
            .into_iter()
            .filter_map(|(k, v)| Some((k, v?)))
            .collect();
        let mut setdefault = |k: Fact, v: bool| {
            if !a.iter().any(|(f, _)| *f == k) {
                a.push((k, v));
            }
        };
        setdefault(Fact::Finite, true);
        // if `real` gets set it will make complex=True, too; but being
        // complex implies nothing about being real
        setdefault(if real { Fact::Real } else { Fact::Complex }, true);
        a
    };
    let reps: PyDict<Expr, Expr> = f
        .free_symbols()
        .into_iter()
        .map(|x| {
            let d = dummy(None, &assumptions(&x));
            (x, d)
        })
        .collect();
    xreplace(f, &reps).is_finite()
}

/// `_is_function_class_equation(func_class, f, symbol)`: whether `f` is
/// linear in, or a product or power of, functions of the class whose
/// arguments are linear in `symbol`.
pub fn is_function_class_equation(func_class: &Pattern, f: &Expr, symbol: &Expr) -> bool {
    if f.is_Mul() || f.is_Add() {
        return f
            .args()
            .iter()
            .all(|arg| is_function_class_equation(func_class, arg, symbol));
    }
    if f.is_Pow() {
        return !f.arg(1).has(symbol) && is_function_class_equation(func_class, f.arg(0), symbol);
    }
    if !f.has(symbol) {
        return true;
    }
    func_class.isinstance(f) && poly_is_linear(f.arg(0), symbol)
}

/// `Poly(e, x).degree() <= 1`, and False where `Poly` raises
/// `PolynomialError`. The easy cases are answered here; the others go to
/// `Poly`.
fn poly_is_linear(e: &Expr, x: &Expr) -> bool {
    if e.is_a(Tag::Expr) && e.is_commutative() == Some(true) {
        let gen_ = std::slice::from_ref(x);
        let linear =
            |e: &Expr| rsympy_core::linear::linear_coeffs(e, std::slice::from_ref(x)).is_some();
        if linear(e) {
            return true;
        }
        let bound = [
            C::Derivative,
            C::Integral,
            C::Sum,
            C::Product,
            C::Subs,
            C::Lambda,
        ];
        let e = expand(e);
        if linear(&e) {
            return true;
        }
        if !bound.iter().any(|c| e.has_cls(*c)) {
            if e.is_polynomial(gen_) != Some(true) {
                // some factor contains an element of the generators set
                return false;
            }
            // a power above 1 that only one term has cannot cancel
            let powers: Vec<Expr> = e
                .add_args()
                .iter()
                .map(|t| t.as_coeff_exponent(x).1)
                .collect();
            let alone = |p: &Expr| powers.iter().filter(|q| *q == p).count() == 1;
            if powers
                .iter()
                .any(|p| p.is_Integer() && p.p() > 1 && alone(p))
            {
                return false;
            }
        }
    }
    let degree = catch_kind(ErrorKind::PolynomialError, || {
        Poly::new(e, std::slice::from_ref(x)).degree()
    });
    degree.is_some_and(|d| ops::le(&d, &s::one()).truthy())
}

/// `_solve_as_rational(f, symbol, domain)`.
fn solve_as_rational(f: &Expr, symbol: &Expr, domain: &Expr) -> Expr {
    let f = need::together_deep(&mexpand_recursive(f));
    let (g, h) = fraction(&f, false);
    if h.has(symbol) {
        let valid_solns = solveset_(&g, symbol, domain, false);
        let invalid_solns = solveset_(&h, symbol, domain, false);
        return complement(&valid_solns, &invalid_solns);
    }
    match catch(|| solve_as_poly(&g, symbol, domain)) {
        Ok(v) => v,
        // The polynomial formed from g could end up having coefficients in
        // a ring over which finding roots isn't implemented yet
        Err(e) if e.kind.is_subclass_of(ErrorKind::NotImplementedError) => {
            unsolved(&f, symbol, domain)
        }
        // contained oo, zoo or nan
        Err(e) if is_error(&e, "CoercionFailed") => s::empty_set(),
        Err(e) => reraise(e),
    }
}

/// `_SolveTrig1Error`.
struct SolveTrig1Error;

/// `_solve_trig(f, symbol, domain)`.
fn solve_trig(f: &Expr, symbol: &Expr, domain: &Expr) -> Expr {
    // If f is composed of a single trig function (potentially appearing
    // multiple times) we should solve by either inverting directly or
    // inverting after a suitable change of variable.
    let mut trig_expr: Option<Expr> = None;
    let mut count = 0;
    for expr in preorder_traversal(f, Keys::None) {
        let trig = expr.is_a(Tag::TrigonometricFunction) || expr.is_a(Tag::HyperbolicFunction);
        if trig && expr.has(symbol) {
            match &trig_expr {
                None => (trig_expr, count) = (Some(expr), 1),
                Some(t) if *t == expr => count += 1,
                Some(_) => {
                    (trig_expr, count) = (None, 0);
                    break;
                }
            }
        }
    }

    if let Some(trig_expr) = &trig_expr {
        if count == 1 {
            // direct inversion
            let (x, sol) = invert(f, &s::zero(), symbol, domain);
            if x != *symbol {
                return unsolved(f, symbol, domain);
            }
            let mut cond = s::true_();
            if trig_expr.free_symbols().iter().any(|x| x != symbol) {
                let (_, h) = independent(trig_expr.arg(0), symbol, Some(true));
                let (m, _) = independent(&h, symbol, Some(false));
                let (num, den) = m.as_numer_denom();
                let zero = s::zero();
                cond = ops::bitand(&unequality(&num, &zero), &unequality(&den, &zero));
            }
            return conditionset::new(symbol, &cond, &sol);
        }
        // solve by change of variable
        let y = dummy(Some("y"), &[]);
        let f_cov = f.subs(trig_expr, &y);
        // (SymPy looks for the value of the function in the domain of its
        // argument: for sin(x) between 0 and 2*pi it finds no -1/2)
        let sol_cov = if rsympy_num::fixes::on() && sets::is_subset(domain, &reals()) == Some(true)
        {
            solveset(&f_cov, Some(&y), &reals())
        } else {
            solveset(&f_cov, Some(&y), domain)
        };
        if is_finite_set(&sol_cov) {
            return union(
                sol_cov
                    .args()
                    .iter()
                    .map(|s_| solve_trig(&ops::sub(trig_expr, s_), symbol, domain))
                    .collect(),
            );
        }
    }

    // multiple trig/hyp functions; solve by rewriting to exp
    solve_trig1(f, symbol, domain).unwrap_or_else(|SolveTrig1Error| {
        // multiple trig/hyp functions; solve by rewriting to tan(x/2)
        catch_kind(ErrorKind::ValueError, || solve_trig2(f, symbol, domain)).unwrap_or_else(|| {
            raise(
                ErrorKind::NotImplementedError,
                "Solution to this kind of trigonometric equations is yet to be implemented",
            )
        })
    })
}

fn above(a: &Expr, b: i64) -> bool {
    ops::gt(a, &int(b)).truthy()
}

/// `_solve_trig1(f, symbol, domain)`: by rewriting to `exp`.
fn solve_trig1(f: &Expr, symbol: &Expr, domain: &Expr) -> Result<Expr, SolveTrig1Error> {
    // Prepare change of variable
    let x = dummy(Some("x"), &[]);
    let exp = |e: &Expr| call(C::Exp, vec![e.clone()]);
    let hyperbolic = is_function_class_equation(&Pattern::Tag(Tag::HyperbolicFunction), f, symbol);
    let cov = if hyperbolic {
        exp(&x)
    } else {
        exp(&ops::mul(&s::imaginary_unit(), &x))
    };
    let inverter = if hyperbolic && in_reals(domain) {
        invert_real
    } else {
        invert_complex
    };

    let f = need::trigsimp(f);
    let trig_functions = atoms(
        &f,
        &[
            Pattern::Tag(Tag::TrigonometricFunction),
            Pattern::Tag(Tag::HyperbolicFunction),
        ],
    );
    let trig_arguments: Vec<Expr> = trig_functions.iter().map(|e| e.arg(0).clone()).collect();
    // trigsimp may have reduced the equation to an expression
    // that is independent of 'symbol' (e.g. cos**2+sin**2)
    if !trig_arguments.iter().any(|a| a.has(symbol)) {
        return Ok(solveset(&f, Some(symbol), domain));
    }

    let (mut denominators, mut numerators) = (Vec::new(), Vec::new());
    for ar in &trig_arguments {
        let Some(poly_ar) = catch_kind(ErrorKind::PolynomialError, || {
            Poly::new(ar, std::slice::from_ref(symbol))
        }) else {
            return Err(SolveTrig1Error); // trig argument is not a polynomial
        };
        let degree = poly_ar.degree();
        if above(&degree, 1) {
            return Err(SolveTrig1Error); // degree of variable must not exceed one
        }
        if degree.is_cls(C::Zero) {
            continue; // degree 0, don't care
        }
        // the coefficient of 'symbol'
        let (n, d) = fraction(&poly_ar.all_coeffs()[0], false);
        numerators.push(n);
        denominators.push(d);
    }

    let mu = ops::div(&need::lcm_list(&denominators), &need::gcd_list(&numerators));
    let f = f.subs(symbol, &ops::mul(&mu, &x));
    let f = need::together(&f.rewrite("exp"));
    let (g, h) = fraction(&f, false);
    let y = dummy(Some("y"), &[]);
    let (g, h) = (expand(&g), expand(&h));
    let (g, h) = (g.subs(&cov, &y), h.subs(&cov, &y));
    if g.has(&x) || h.has(&x) {
        return Err(SolveTrig1Error); // change of variable not possible
    }

    let solns = complement(&solveset_complex(&g, &y), &solveset_complex(&h, &y));
    if is_condition_set(&solns) {
        return Err(SolveTrig1Error); // polynomial has ConditionSet solution
    }
    if is_finite_set(&solns) {
        if solns.args().iter().any(is_root_of) {
            return Err(SolveTrig1Error); // polynomial results in RootOf object
        }
        // revert the change of variable
        let cov = cov.subs(&x, &ops::div(symbol, &mu));
        let result = union(
            solns
                .args()
                .iter()
                .map(|s_| inverter(&cov, s_, symbol).1)
                .collect(),
        );
        // In case of symbolic coefficients, the solution set is only valid
        // if numerator and denominator of mu are non-zero.
        let cond = if mu.has_a(Tag::Symbol) {
            let syms: Vec<Pattern> = atoms(&mu, &[Pattern::Tag(Tag::Symbol)])
                .into_iter()
                .map(Pattern::Expr)
                .collect();
            let (munum, muden) = fraction(&mu, false);
            let condnum = munum.as_independent(&syms, Some(false)).1;
            let condden = muden.as_independent(&syms, Some(false)).1;
            and(vec![
                unequality(&condnum, &s::zero()),
                unequality(&condden, &s::zero()),
            ])
        } else {
            s::true_()
        };
        // Actual conditions are returned as part of the ConditionSet.
        return Ok(if domain.is_cls(C::Complexes) {
            conditionset::new(symbol, &cond, &result)
        } else {
            let set = intersection(vec![result, domain.clone()]);
            conditionset::new(symbol, &cond, &set)
        });
    }
    if is_empty_set(&solns) {
        return Ok(s::empty_set());
    }
    Err(SolveTrig1Error) // polynomial solutions must form FiniteSet
}

/// `_solve_trig2(f, symbol, domain)`: by rewriting to `tan(x/2)`.
fn solve_trig2(f: &Expr, symbol: &Expr, domain: &Expr) -> Expr {
    let f_original = need::trigsimp(f);
    let f = f_original.clone();
    let trig = [C::Sin, C::Cos, C::Tan, C::Sec, C::Cot, C::Csc].map(Pattern::Class);
    let trig_functions = atoms(&f, &trig);
    if trig_functions.is_empty() {
        return unsolved(&f_original, symbol, domain);
    }

    let (mut denominators, mut numerators) = (Vec::new(), Vec::new());
    for t in &trig_functions {
        let Some(poly_ar) = catch_kind(ErrorKind::PolynomialError, || {
            Poly::new(t.arg(0), std::slice::from_ref(symbol))
        }) else {
            raise(
                ErrorKind::ValueError,
                "give up, we cannot solve if this is not a polynomial in x",
            )
        };
        let degree = poly_ar.degree();
        if above(&degree, 1) {
            raise(
                ErrorKind::ValueError,
                "degree of variable inside polynomial should not exceed one",
            );
        }
        if degree.is_cls(C::Zero) {
            continue; // degree 0, don't care
        }
        let c = poly_ar.all_coeffs()[0].clone(); // got the coefficient of 'symbol'
        // Rational(c)
        let c = match c.as_rational() {
            Some(c) => Expr::from_rational(&c),
            None if c.is_Float() => rsympy_core::numbers::float_to_rational(&c),
            None => return unsolved(&f_original, symbol, domain),
        };
        numerators.push(c.p());
        denominators.push(c.q());
    }

    let x = dummy(Some("x"), &[]);
    let lcm = denominators.iter().fold(Int::from(1), |a: Int, b| a.lcm(b));
    let gcd = numerators.iter().fold(Int::from(0), |a: Int, b| a.gcd(b));
    let mu = ops::div(&ops::mul(&int(2), &Expr::integer(lcm)), &Expr::integer(gcd));
    let tan = |e: &Expr| call(C::Tan, vec![e.clone()]);
    let f = f.subs(symbol, &ops::mul(&mu, &x)).rewrite("tan");
    let f = need::together(&expand_trig(&f, true));
    let (g, h) = fraction(&f, false);
    let y = dummy(Some("y"), &[]);
    let (g, h) = (expand(&g), expand(&h));
    let (g, h) = (g.subs(&tan(&x), &y), h.subs(&tan(&x), &y));
    if g.has(&x) || h.has(&x) {
        return unsolved(&f_original, symbol, domain);
    }
    let solns = complement(
        &solveset(&g, Some(&y), &reals()),
        &solveset(&h, Some(&y), &reals()),
    );
    if is_finite_set(&solns) {
        let back = tan(&ops::div(symbol, &mu));
        let mut result = union(
            solns
                .args()
                .iter()
                .map(|s_| invert_real(&back, s_, symbol).1)
                .collect(),
        );
        let dsol = invert_real(&back, &s::infinity(), symbol).1;
        // If degree(denom)>degree(num) then there would be another sol at
        // Lim(denom-->oo)
        if ops::gt(&need::degree(&h, None), &need::degree(&g, None)).truthy() {
            result = union(vec![result, dsol]);
        }
        return intersection(vec![result, domain.clone()]);
    }
    if is_empty_set(&solns) {
        return s::empty_set();
    }
    unsolved(&f_original, symbol, &reals())
}

/// `_solve_as_poly(f, symbol, domain)`: by finding the roots of a
/// polynomial, possibly in a generator that contains `symbol`.
fn solve_as_poly(f: &Expr, symbol: &Expr, domain: &Expr) -> Expr {
    let mut result = None;
    let keys = |d: PyDict<Expr, usize>| -> Vec<Expr> { d.keys().cloned().collect() };
    let gen_ = std::slice::from_ref(symbol);
    if f.is_polynomial(gen_) == Some(true) {
        let solns = need::roots_ex(f, symbol);
        let num_roots: usize = solns.values().sum();
        let count = |n: usize| int(n as i64);
        result = Some(
            if ops::le(&need::degree(f, Some(symbol)), &count(num_roots)).truthy() {
                finite_set(keys(solns))
            } else {
                let poly = Poly::new(f, gen_);
                let solns = poly.all_roots();
                if ops::le(&poly.degree(), &count(solns.len())).truthy() {
                    finite_set(solns)
                } else {
                    unsolved(f, symbol, domain)
                }
            },
        );
    } else {
        let poly = Poly::new(f, &[]);
        let gens: Vec<Expr> = poly.gens().into_iter().filter(|g| g.has(symbol)).collect();
        if let [gen_] = gens.as_slice() {
            let poly = Poly::new(&poly.as_expr(), std::slice::from_ref(gen_));
            let deg = poly.degree();
            let poly = Poly::composite(&poly.as_expr(), gen_);
            let opts = [("cubics", true), ("quartics", true), ("quintics", true)];
            let poly_solns = finite_set(keys(need::roots_poly(&poly, &opts)));
            let len = int(sets::iter::list(&poly_solns).len() as i64);
            if ops::lt(&len, &deg).truthy() {
                result = Some(unsolved(f, symbol, domain));
            }
            if gen_ != symbol {
                let y = dummy(Some("y"), &[]);
                let inverter = if in_reals(domain) {
                    invert_real
                } else {
                    invert_complex
                };
                let (lhs, rhs_s) = inverter(gen_, &y, symbol);
                result = Some(if lhs == *symbol {
                    let r = union(
                        poly_solns
                            .args()
                            .iter()
                            .map(|s_| rhs_s.subs(&y, s_))
                            .collect(),
                    );
                    if is_finite_set(&r) && gen_.is_Pow() && gen_.arg(0).is_Rational() {
                        let logs = r.args().iter().map(|i| expand_log(i, true, false, false));
                        finite_set(logs.collect())
                    } else {
                        r
                    }
                } else {
                    unsolved(f, symbol, domain)
                });
            }
        } else {
            result = Some(unsolved(f, symbol, domain));
        }
    }

    let Some(mut result) = result else {
        return unsolved(f, symbol, domain);
    };
    // this is to simplify solutions like -sqrt(-I) to sqrt(2)/2 -
    // sqrt(2)*I/2. We are not expanding for solution with symbols or
    // undefined functions because that makes the solution more complicated.
    let named = |e: &Expr| e.is_a(Tag::Symbol) || e.is_a(Tag::AppliedUndef);
    if is_finite_set(&result)
        && result
            .args()
            .iter()
            .all(|s_| s_.atoms_where(named).is_empty() && !is_root_of(s_))
    {
        let s_ = dummy(Some("s"), &[]);
        result = invert::image(&s_, &expand_complex(&s_, true), &result);
    }
    if is_finite_set(&result) && *domain != complexes() {
        // Avoid adding gratuitous intersections with S.Complexes.
        result = intersection(vec![result, domain.clone()]);
    }
    result
}

/// `_solve_radical(f, unradf, symbol, solveset_solver)`, where the solver is
/// `_solveset` over `domain`.
fn solve_radical(
    f: &Expr,
    unradf: Option<(Expr, Vec<Expr>)>,
    symbol: &Expr,
    domain: &Expr,
) -> Expr {
    let solver = |f: &Expr, x: &Expr| solveset_(f, x, domain, false);
    let (mut eq, cov) = unradf.unwrap_or_else(|| (f.clone(), vec![]));
    let result = if cov.is_empty() {
        let singular = need::denoms(f, std::slice::from_ref(symbol))
            .iter()
            .map(|g| solver(g, symbol))
            .collect();
        complement(&solver(&eq, symbol), &union(singular))
    } else {
        let [y, yeq] = cov.as_slice() else {
            raise(ErrorKind::ValueError, "not enough values to unpack");
        };
        let (mut y, mut yeq) = (y.clone(), yeq.clone());
        if !solver(&ops::sub(&y, &s::imaginary_unit()), &y).truthy() {
            let yreal = dummy(Some("yreal"), &[(Fact::Real, true)]);
            let rule = dict1(&y, &yreal);
            yeq = xreplace(&yeq, &rule);
            eq = xreplace(&eq, &rule);
            y = yreal;
        }
        let g_y_s = solver(&yeq, symbol);
        let f_y_sols = solver(&eq, &y);
        union(
            sets::iter::list(&g_y_s)
                .iter()
                .map(|g_y| invert::image(&y, g_y, &f_y_sols))
                .collect(),
        )
    };
    check_radical_set(f, symbol, &result)
}

/// `check_set(solutions)` in `_solve_radical`.
fn check_radical_set(f: &Expr, symbol: &Expr, solutions: &Expr) -> Expr {
    match solutions.cls() {
        C::FiniteSet => {
            // solutions for FiniteSet, and for ConditionSet
            let (f_set, c_set): (Vec<Expr>, Vec<Expr>) =
                solutions.args().iter().cloned().partition(|s_| {
                    need::checksol(std::slice::from_ref(f), &mut dict1(symbol, s_), false)
                        == Some(true)
                });
            union(vec![
                finite_set(f_set),
                unsolved(f, symbol, &finite_set(c_set)),
            ])
        }
        C::Complement => {
            let a = check_radical_set(f, symbol, solutions.arg(0));
            complement(&a, solutions.arg(1))
        }
        C::Union => union(
            solutions
                .args()
                .iter()
                .map(|s_| check_radical_set(f, symbol, s_))
                .collect(),
        ),
        // EmptySet, ConditionSet, and what the test suite does not have
        _ => solutions.clone(),
    }
}

/// `_solve_abs(f, symbol, domain)`: `p*Abs(q) + r == 0` over the reals.
fn solve_abs(f: &Expr, symbol: &Expr, domain: &Expr) -> Expr {
    if !in_reals(domain) {
        raise(
            ErrorKind::ValueError,
            "Absolute values cannot be inverted in the complex domain.",
        );
    }
    let [p, q, r] = ["p", "q", "r"].map(|n| wild(n, &[]));
    let pattern = ops::add(&ops::mul(&p, &call(C::Abs, vec![q.clone()])), &r);
    let pattern_match = f.match_(&pattern).unwrap_or_default();
    let [f_p, f_q, f_r] =
        [&p, &q, &r].map(|i| pattern_match.get(i).cloned().unwrap_or_else(s::zero));

    if f_p.is_zero() == Some(true) || f_q.is_zero() == Some(true) {
        return unsolved(f, symbol, domain);
    }
    let domain = need::continuous_domain(&f_q, symbol, domain);
    let nonneg = ops::ge(&f_q, &s::zero());
    let q_pos_cond = need::solve_univariate_inequality(&nonneg, symbol, &domain, true);
    let q_neg_cond = complement(&domain, &q_pos_cond);

    let plus = ops::add(&ops::mul(&f_p, &f_q), &f_r);
    let sols_q_pos = intersection(vec![solveset_real(&plus, symbol), q_pos_cond]);
    let minus = ops::add(&ops::mul(&f_p, &ops::neg(&f_q)), &f_r);
    let sols_q_neg = intersection(vec![solveset_real(&minus, symbol), q_neg_cond]);
    union(vec![sols_q_pos, sols_q_neg])
}

/// `solve_decomposition(f, symbol, domain)`.
pub fn solve_decomposition(f: &Expr, symbol: &Expr, domain: &Expr) -> Expr {
    // decompose the given function
    let g_s = crate::decompogen::decompogen(f, symbol);
    // `y_s` represents the set of values for which the function `g` is to
    // be solved.
    let mut y_s = finite_set(vec![s::zero()]);
    // (Python variables that keep their value from one round to the next)
    let mut iter_iset: Option<Vec<Expr>> = None;
    let mut new_exprs: Option<Expr> = None;
    let unbound = || -> ! { raise(ErrorKind::UnboundLocalError, "local variable not set") };
    for g in g_s {
        let frange = need::function_range(&g, symbol, domain);
        y_s = intersection(vec![frange, y_s]);
        let mut result = s::empty_set();
        if is_finite_set(&y_s) {
            for y in y_s.args() {
                let solutions = solveset(&equality(&g, y), Some(symbol), domain);
                if !is_condition_set(&solutions) {
                    result = union(vec![result, solutions]);
                }
            }
        } else {
            match y_s.cls() {
                C::ImageSet => iter_iset = Some(vec![y_s.clone()]),
                C::Union => iter_iset = Some(y_s.args().to_vec()),
                // y_s is not in the range of g in g_s, so no solution
                // exists in the given domain
                C::EmptySet => return s::empty_set(),
                _ => {}
            }
            for iset in iter_iset.as_ref().unwrap_or_else(|| unbound()) {
                if !iset.is_cls(C::ImageSet) {
                    raise(ErrorKind::AttributeError, "no attribute 'lamda'");
                }
                let expr = lambda::expr(iset.arg(0));
                let new_solutions = solveset(&equality(&expr, &g), Some(symbol), domain);
                let free = expr.free_symbols();
                let [dummy_var] = free.as_slice() else {
                    not_ported("solve_decomposition: an ImageSet with several symbols")
                };
                let [_, base_set] = iset.args() else {
                    raise(ErrorKind::ValueError, "too many values to unpack");
                };
                if is_finite_set(&new_solutions) {
                    new_exprs = Some(new_solutions);
                } else if new_solutions.is_cls(C::Intersection)
                    && is_finite_set(new_solutions.arg(1))
                {
                    new_exprs = Some(new_solutions.arg(1).clone());
                }
                for new_expr in new_exprs.as_ref().unwrap_or_else(|| unbound()).args() {
                    let image = image_set(&lambda(dummy_var, new_expr), vec![base_set.clone()]);
                    result = union(vec![result, image]);
                }
            }
        }
        if is_empty_set(&result) {
            return unsolved(f, symbol, domain);
        }
        y_s = result;
    }
    y_s
}

/// `_solveset(f, symbol, domain, _check)`.
pub(crate) fn solveset_(f: &Expr, symbol: &Expr, domain: &Expr, check: bool) -> Expr {
    if f.is_cls(C::BooleanTrue) {
        return domain.clone();
    }
    let orig_f = f;
    let mut f = f.clone();
    if f.is_Mul() {
        let (coeff, dep) = independent(&f, symbol, Some(false));
        f = if is_infinite_constant(&coeff) {
            need::together(orig_f)
        } else {
            dep
        };
    } else if f.is_Add() {
        let (a, h) = independent(&f, symbol, None);
        let (m, h) = independent(&h, symbol, Some(false));
        if !is_infinite_constant(&m) && !m.is_cls(C::Zero) {
            // XXX condition `m != 0` should be added to soln
            f = ops::add(&ops::div(&a, &m), &h);
        }
    }

    // assign the solver to use
    let solver = |f: &Expr| solveset_(f, symbol, domain, false);

    let mut result = s::empty_set();

    if expand(&f).is_zero() == Some(true) {
        return domain.clone();
    } else if !f.has(symbol) {
        return s::empty_set();
    } else if f.is_Mul()
        && f.args()
            .iter()
            .all(|m| is_finite_with_finite_vars(m, domain) == Some(true))
    {
        // if f(x) and g(x) are both finite we can say that the solution of
        // f(x)*g(x) == 0 is same as Union(f(x) == 0, g(x) == 0)
        result = union(f.args().iter().map(solver).collect());
    } else if [Tag::TrigonometricFunction, Tag::HyperbolicFunction]
        .iter()
        .any(|t| is_function_class_equation(&Pattern::Tag(*t), &f, symbol))
    {
        result = solve_trig(&f, symbol, domain);
    } else if f.is_cls(C::Arg) {
        let a = f.arg(0);
        result = intersection(vec![solver(&ops::gt(&re(a), &s::zero())), solver(&im(a))]);
    } else if f.is_Piecewise() {
        for (expr, mut in_set) in as_expr_set_pairs(&f, Some(domain)) {
            if in_set.is_Relational() {
                in_set = sets::as_set::as_set(&in_set);
            }
            let solns = solveset_(&expr, symbol, &in_set, false);
            result = union(vec![result, solns]);
        }
    } else if f.is_cls(C::Equality) {
        let difference = add::add_with(vec![f.arg(0).clone(), ops::neg(f.arg(1))], false);
        result = solver(&difference);
    } else if f.is_Relational() {
        return catch_kind(ErrorKind::NotImplementedError, || {
            need::solve_univariate_inequality(&f, symbol, domain, false)
        })
        .unwrap_or_else(|| conditionset::new(symbol, &f, domain));
    } else if is_modular(&f, symbol) == Some(true) {
        result = transolve::solve_modular(&f, symbol, domain);
    } else {
        let (lhs, rhs_s) = invert(&f, &s::zero(), symbol, domain);
        if lhs == *symbol {
            // do some very minimal simplification since repeated inversion
            // may have left the result in a state that other solvers (e.g.
            // poly) would have simplified
            result = if is_finite_set(&rhs_s) {
                let tidy = |i: &Expr| {
                    let (c, p) = signsimp(i, None).as_content_primitive(false, true);
                    mul::mul(vec![c, p])
                };
                finite_set(rhs_s.args().iter().map(tidy).collect())
            } else {
                rhs_s
            };
        } else if is_finite_set(&rhs_s) {
            for rhs in rhs_s.args() {
                let equation = ops::sub(&lhs, rhs);
                let part = if equation == f {
                    solve_not_inverted(&equation, symbol, domain)
                } else {
                    solver(&equation)
                };
                result = union(vec![result, part]);
            }
        } else if !is_empty_set(&rhs_s) {
            result = unsolved(&f, symbol, domain);
        }
    }

    if is_condition_set(&result) && f.is_a(Tag::Expr) {
        let (num, den) = f.as_numer_denom();
        if den.has(symbol) {
            let result_ = solver(&num);
            if !is_condition_set(&result_) {
                let singularities = solver(&den);
                result = complement(&result_, &singularities);
            }
        }
    }

    if check {
        if is_condition_set(&result) {
            // it wasn't solved or has enumerated all conditions
            // -- leave it alone
            return result;
        }
        if is_finite_set(&result) {
            // whittle away all but the symbol-containing core
            // to use this for testing
            let fx = if orig_f.is_a(Tag::Expr) {
                let fx = independent(orig_f, symbol, Some(true)).1;
                independent(&fx, symbol, Some(false)).1
            } else {
                orig_f.clone()
            };
            // check the result for invalid solutions
            let valid = |s_: &&Expr| is_root_of(s_) || domain_check(&fx, symbol, s_) == Some(true);
            result = finite_set(result.args().iter().filter(valid).cloned().collect());
        }
    }
    result
}

/// The part of `_solveset` for an equation that `_invert` did not change.
fn solve_not_inverted(equation: &Expr, symbol: &Expr, domain: &Expr) -> Expr {
    let u = need::unrad(equation, std::slice::from_ref(symbol));
    if u.is_some() {
        return solve_radical(equation, u, symbol, domain);
    }
    if equation.has_cls(C::Abs) {
        return solve_abs(equation, symbol, domain);
    }
    let result_rational = solve_as_rational(equation, symbol, domain);
    if !is_condition_set(&result_rational) {
        return result_rational;
    }
    // may be a transcendental type equation
    let mut t_result = transolve(equation, symbol, domain);
    if is_condition_set(&t_result) {
        // might need factoring; this is expensive so we have delayed until
        // now. To avoid recursion errors look for a non-trivial factoring
        // into a product of symbol dependent terms; I think that something
        // that factors as a Pow would have already been recognized by now.
        let factored = need::factor(equation);
        if factored.is_Mul() && *equation != factored {
            let (_, dep) = independent(&factored, symbol, None);
            if !dep.is_Add() {
                // non-trivial factoring of equation but use form with
                // constants in case they need special handling
                let t_results = factored
                    .mul_args()
                    .iter()
                    .filter(|fac| fac.has(symbol))
                    .map(|fac| solveset_(fac, symbol, domain, false))
                    .collect();
                t_result = union(t_results);
            }
        }
    }
    t_result
}

/// `solveset(f, symbol, domain)`.
pub fn solveset(f: &Expr, symbol: Option<&Expr>, domain: &Expr) -> Expr {
    if f.is_cls(C::BooleanTrue) {
        return domain.clone();
    }
    if f.is_cls(C::BooleanFalse) {
        return s::empty_set();
    }
    if !f.is_a(Tag::Expr) && !f.is_Relational() {
        raise(
            ErrorKind::ValueError,
            format!("{f} is not a valid SymPy expression"),
        );
    }
    if let Some(x) = symbol
        && !x.is_a(Tag::Expr)
        && !x.is_Relational()
    {
        raise(
            ErrorKind::ValueError,
            format!("{x} is not a valid SymPy symbol"),
        );
    }
    if !domain.is_a(Tag::Set) {
        raise(
            ErrorKind::ValueError,
            format!("{domain} is not a valid domain"),
        );
    }

    let free_symbols = f.free_symbols();
    let mut f = f.clone();
    if f.has_cls(C::Piecewise) {
        f = piecewise_fold(&f, Some(true));
    }

    let symbol = match symbol {
        None => match free_symbols.as_slice() {
            [] => {
                let b = equality(&f, &s::zero());
                return match b.cls() {
                    C::BooleanTrue => domain.clone(),
                    C::BooleanFalse => s::empty_set(),
                    _ => raise(
                        ErrorKind::NotImplementedError,
                        format!("relationship between value and 0 is unknown: {b}"),
                    ),
                };
            }
            [x] => x.clone(),
            _ => raise(
                ErrorKind::ValueError,
                "The independent variable must be specified for a multivariate equation.",
            ),
        },
        Some(x) if !x.is_Symbol() => {
            let (f, s_, swap) =
                need::recast_to_symbols(std::slice::from_ref(&f), std::slice::from_ref(x));
            // the xreplace will be needed if a ConditionSet is returned
            return xreplace(&solveset(&f[0], Some(&s_[0]), domain), &swap);
        }
        Some(x) => x.clone(),
    };

    // solveset should ignore assumptions on symbols
    let Some(data) = symbol.symbol_data() else {
        let class = symbol.class_name();
        raise(
            ErrorKind::AttributeError,
            format!("'{class}' object has no attribute '_assumptions_orig'"),
        );
    };
    let orig = &data.assumptions_orig;
    let mut newsym = None;
    if in_reals(domain) {
        if orig.as_slice() != [(AssumptionKey::Fact(Fact::Real), true)] {
            newsym = Some(dummy(Some("R"), &[(Fact::Real, true)]));
        }
    } else if sets::is_subset(domain, &complexes()) == Some(true)
        && orig.as_slice() != [(AssumptionKey::Fact(Fact::Complex), true)]
    {
        newsym = Some(dummy(Some("C"), &[(Fact::Complex, true)]));
    }
    if let Some(newsym) = newsym {
        let rv = solveset(
            &xreplace(&f, &dict1(&symbol, &newsym)),
            Some(&newsym),
            domain,
        );
        // try to use the original symbol if possible
        let back = catch_kind(ErrorKind::TypeError, || {
            xreplace(&rv, &dict1(&newsym, &symbol))
        })
        .unwrap_or_else(|| rv.clone());
        return if dummy_eq(&rv, &back, None) { back } else { rv };
    }

    // Abs has its own handling method which avoids the rewriting property
    // that the first piece of abs(x) is for x >= 0 and the 2nd piece for
    // x < 0 -- solutions can look better if the 2nd condition is x <= 0.
    let (f, mask) = masked(&f, &[Pattern::Class(C::Abs)]);
    let mut f = f.rewrite("Piecewise"); // everything that's not an Abs
    for (d, e) in mask {
        // everything *in* an Abs
        let e = e.func(vec![e.arg(0).rewrite("Piecewise")]);
        f = xreplace(&f, &dict1(&d, &e));
    }
    let f = piecewise_fold(&f, Some(true));

    solveset_(&f, &symbol, domain, true)
}

/// `solveset_real(f, symbol)`.
pub fn solveset_real(f: &Expr, symbol: &Expr) -> Expr {
    solveset(f, Some(symbol), &reals())
}

/// `solveset_complex(f, symbol)`.
pub fn solveset_complex(f: &Expr, symbol: &Expr) -> Expr {
    solveset(f, Some(symbol), &complexes())
}

/// `_solveset_multi(eqs, syms, domains)`: None where SymPy's function ends
/// without a `return`.
pub fn solveset_multi(eqs: &[Expr], syms: &[Expr], domains: &[Expr]) -> Option<Expr> {
    let rep: Vec<(Expr, Expr)> = syms
        .iter()
        .zip(domains)
        .filter(|(_, dom)| dom.is_cls(C::Reals))
        .map(|(sym, _)| {
            let name = sym.name().unwrap_or_else(|| {
                raise(ErrorKind::AttributeError, "no attribute 'name'");
            });
            (sym.clone(), symbol_with(name, &[(Fact::Real, true)]))
        })
        .collect();
    let subs = |e: &Expr| {
        rsympy_core::basic::subs(
            e,
            rsympy_core::basic::SubsArgs::Unordered(rep.clone()),
            false,
        )
    };
    let mut eqs: Vec<Expr> = eqs.iter().map(subs).collect();
    let syms: Vec<Expr> = syms.iter().map(subs).collect();

    if eqs.is_empty() {
        return Some(product_set(domains.to_vec()));
    }
    let hints = Hints::default();
    if let [sym] = syms.as_slice() {
        let solsets = eqs
            .iter()
            .map(|eq| solveset(eq, Some(sym), &domains[0]))
            .collect();
        let point = tuple(vec![sym.clone()]);
        let solset = intersection(solsets);
        return Some(image_set(&lambda(&point, &point), vec![solset]).doit(&hints));
    }

    eqs.in_order_by_key(|eq| {
        let free = eq.free_symbols();
        syms.iter().filter(|x| free.contains(x)).count()
    });
    for (n, eq) in eqs.iter().enumerate() {
        let mut sols = Vec::new();
        let mut all_handled = true;
        let free = eq.free_symbols();
        for (i, sym) in syms.iter().enumerate() {
            if !free.contains(sym) {
                continue;
            }
            let sol = solveset(eq, Some(sym), &domains[i]);
            if !is_finite_set(&sol) {
                all_handled = false;
                continue;
            }
            fn without(l: &[Expr], i: usize) -> Vec<Expr> {
                [&l[..i], &l[i + 1..]].concat()
            }
            let (symsp, domainsp, eqsp) =
                (without(&syms, i), without(domains, i), without(&eqs, n));
            for s_ in sol.args() {
                let eqsp_sub: Vec<Expr> = eqsp.iter().map(|eq| eq.subs(sym, s_)).collect();
                let Some(sol_others) = solveset_multi(&eqsp_sub, &symsp, &domainsp) else {
                    raise(
                        ErrorKind::TypeError,
                        "Set arguments to ImageSet should of type Set",
                    );
                };
                let mut point = symsp.clone();
                point.insert(i, s_.clone());
                let fun = lambda(&tuple(vec![tuple(symsp.clone())]), &tuple(point));
                sols.push(image_set(&fun, vec![sol_others]).doit(&hints));
            }
        }
        if all_handled {
            return Some(union(sols));
        }
    }
    None
}

/// `solvify(f, symbol, domain)`: the solutions as a list, or None if there
/// are infinitely many (and `f` is not periodic).
pub fn solvify(f: &Expr, symbol: &Expr, domain: &Expr) -> Option<Vec<Expr>> {
    let solution_set = solveset(f, Some(symbol), domain);
    match solution_set.cls() {
        C::EmptySet => return Some(vec![]),
        C::ConditionSet => raise(
            ErrorKind::NotImplementedError,
            "solveset is unable to solve this equation.",
        ),
        C::FiniteSet => return Some(solution_set.args().to_vec()),
        _ => {}
    }
    if let Some(period) = need::periodicity(f, symbol) {
        let iter_solutions: Vec<Expr> = match solution_set.cls() {
            C::ImageSet => vec![solution_set.clone()],
            C::Union if solution_set.args().iter().all(|i| i.is_cls(C::ImageSet)) => {
                solution_set.args().to_vec()
            }
            _ => vec![],
        };
        let one_period = interval_with(&s::zero(), &period, false, true);
        let mut solutions = s::empty_set();
        for solution in iter_solutions {
            let part = intersection(vec![solution, one_period.clone()]);
            solutions = union(vec![solutions, part]);
        }
        return is_finite_set(&solutions).then(|| solutions.args().to_vec());
    }
    let solution = intersection(vec![solution_set, domain.clone()]);
    if solution.is_cls(C::Union) {
        // concerned about only FiniteSet with Union but not about ImageSet
        let mut finite = solution
            .args()
            .iter()
            .filter(|i| is_finite_set(i))
            .peekable();
        finite.peek()?;
        return Some(finite.flat_map(|i| i.args().to_vec()).collect());
    }
    if is_finite_set(&solution) {
        // result += solution, where result is None
        raise(
            ErrorKind::TypeError,
            "unsupported operand type(s) for +=: 'NoneType' and 'FiniteSet'",
        );
    }
    None
}
