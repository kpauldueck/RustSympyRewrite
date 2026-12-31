//! `sympy.solvers.ode.systems`: systems of ordinary differential
//! equations.

use std::cell::RefCell;
use std::rc::Rc;

use rsympy_core::add::add;
use rsympy_core::basic::{Pattern, SubsArgs, atoms, subs};
use rsympy_core::compare::{default_sort_key, key_eq, key_lt, ordered, py_sort_by};
use rsympy_core::concrete::{Limit, integral};
use rsympy_core::derivative::diff;
use rsympy_core::error::{ErrorKind, catch_kind, not_ported, raise};
use rsympy_core::expand::expand_mul;
use rsympy_core::expr::Expr;
use rsympy_core::functions::application::{FunctionClass, undefined_function_from_symbol};
use rsympy_core::functions::call;
use rsympy_core::functions::factorials::factorial;
use rsympy_core::functions::misc::sqrt;
use rsympy_core::functions::piecewise::piecewise_fold;
use rsympy_core::matching::replace_where;
use rsympy_core::mul::mul;
use rsympy_core::numbers::s;
use rsympy_core::parsing::Obj;
use rsympy_core::parsing::eval::{Args, py_eq, sympify_expr, type_name};
use rsympy_core::powsimp::{Combine, powsimp};
use rsympy_core::py::PyDict;
use rsympy_core::relational::{equality, lhs, rhs};
use rsympy_core::simplify::signsimp;
use rsympy_core::simptools::collect;
use rsympy_core::symbol::{dummy, symbol};
use rsympy_core::{ClassId as C, Tag};

use super::ode::{Sols, constant_renumber, dsolve, expand, solve_ics};
use crate::deutils::{applied_undefs, derivatives, doit, expr_arg, ode_order, optional_expr};
use crate::need::matrix::{Matrix, linear_eq_to_matrix};
use crate::need::{self, PolyTerms};

// ---------------------------------------------------------------------------
// small Python things

/// `factor_terms(e)`.
fn factor_terms(e: &Expr) -> Expr {
    rsympy_core::exprtools::factor_terms(e, false, false, false, true)
}

fn exp(e: &Expr) -> Expr {
    call(C::Exp, vec![e.clone()])
}

/// `e.atoms(exp)`.
fn atoms_exp(e: &Expr) -> Vec<Expr> {
    atoms(e, &[Pattern::Class(C::Exp)])
}

fn patterns(syms: &[Expr]) -> Vec<Pattern> {
    syms.iter().cloned().map(Pattern::Expr).collect()
}

/// `e == 0`.
fn is_zero(e: &Expr) -> bool {
    py_eq(&Obj::Expr(e.clone()), &Obj::Int(0.into()))
}

/// `func.diff(t, n)`.
fn diff_n(func: &Expr, t: &Expr, n: i64) -> Expr {
    diff(func, &[t.clone(), Expr::integer(n)])
}

/// `func.func.__name__`.
fn func_name(func: &Expr) -> String {
    func.class_name().to_string()
}

/// `Function(Dummy(name))(t)`. (Two of the same name are equal: only the
/// Dummy's name and assumptions matter.)
fn new_function(name: &str, t: &Expr) -> Expr {
    FunctionClass::Undefined(undefined_function_from_symbol(
        &dummy(Some(name), &[]),
        &[],
        None,
    ))
    .call(vec![t.clone()])
}

/// `Symbol("{}_".format(t))`.
fn underscored(t: &Expr) -> Expr {
    symbol(&format!("{t}_"))
}

fn value_error(msg: impl Into<String>) -> ! {
    raise(ErrorKind::ValueError, msg)
}

fn key_error(key: impl std::fmt::Display) -> ! {
    raise(ErrorKind::KeyError, key.to_string())
}

/// `seq[0]`, taken out.
fn first<T>(seq: Vec<T>) -> T {
    match seq.into_iter().next() {
        Some(x) => x,
        None => raise(ErrorKind::IndexError, "list index out of range"),
    }
}

/// `expr.subs(d)` for a dict.
fn subs_dict(e: &Expr, d: &PyDict<Expr, Expr>) -> Expr {
    let pairs = d.iter().map(|(k, v)| (k.clone(), v.clone())).collect();
    subs(e, SubsArgs::Unordered(pairs), false)
}

/// `Tuple(*eqs).free_symbols`.
fn free_symbols(eqs: &[Expr]) -> Vec<Expr> {
    rsympy_core::containers::tuple(eqs.to_vec()).free_symbols()
}

/// `a - b` for sets.
fn difference(mut a: Vec<Expr>, b: &[Expr]) -> Vec<Expr> {
    a.retain(|x| !b.contains(x));
    a
}

/// `_get_func_order(eqs, funcs)`.
fn get_func_order(eqs: &[Expr], funcs: &[Expr]) -> PyDict<Expr, i64> {
    funcs
        .iter()
        .map(|func| {
            let order = eqs.iter().map(|eq| ode_order(eq, func)).max();
            let order = order.unwrap_or_else(|| value_error("max() iterable argument is empty"));
            (func.clone(), order)
        })
        .collect()
}

fn order_of(order: &PyDict<Expr, i64>, func: &Expr) -> i64 {
    *order.get(func).unwrap_or_else(|| key_error(func))
}

fn max_order(order: &PyDict<Expr, i64>, funcs: &[Expr]) -> i64 {
    funcs
        .iter()
        .map(|f| order_of(order, f))
        .max()
        .unwrap_or_else(|| value_error("max() iterable argument is empty"))
}

// ---------------------------------------------------------------------------
// simplifying solutions

/// `_simpsol(soleq)`.
pub fn _simpsol(soleq: &Expr) -> Expr {
    let sol = powsimp(&rhs(soleq), Combine::All);
    let gens = atoms_exp(&sol);
    let p = need::poly_terms(&sol, &gens, false);
    let mut gens: Vec<Expr> = gens.iter().map(factor_terms).collect();
    if gens.is_empty() {
        gens = p.gens;
    }
    let syms = [symbol("C1"), symbol("C2")];
    let simp = |c: &Expr| collect(&need::ratsimp(c), &syms, None, false);
    let mut terms = Vec::new();
    for (coeff, monom) in p.coeffs.iter().zip(&p.monoms) {
        let mut coeff = piecewise_fold(coeff, None);
        if coeff.is_cls(C::Piecewise) {
            coeff = rsympy_core::functions::piecewise::piecewise(
                coeff
                    .args()
                    .iter()
                    .map(|pair| (simp(pair.arg(0)), pair.arg(1).clone()))
                    .collect(),
            );
        } else {
            coeff = simp(&coeff);
        }
        let monom = mul(gens.iter().zip(monom).map(|(g, &i)| g.powi(i)).collect());
        terms.push(coeff * monom);
    }
    equality(&lhs(soleq), &add(terms))
}

/// `_solsimp(e, t)`.
pub fn _solsimp(e: &Expr, t: &Expr) -> Expr {
    let (no_t, has_t) = powsimp(&expand_mul(e, true), Combine::All)
        .as_independent(&patterns(std::slice::from_ref(t)), None);
    let no_t = need::ratsimp(&no_t);
    let has_t = {
        use rsympy_core::matching::{ReplaceQuery, ReplaceValue};
        let value = |args: &[Expr]| match args {
            [a] => Some(exp(&factor_terms(a))),
            _ => raise(
                ErrorKind::TypeError,
                "<lambda>() takes 1 positional argument",
            ),
        };
        has_t.replace(
            &ReplaceQuery::Type(Pattern::Class(C::Exp)),
            &ReplaceValue::Args(&value),
        )
    };
    no_t + has_t
}

/// `simpsol(sol, wrt1, wrt2, doit=doit)`: simplifies the solutions of
/// `dsolve_system`.
///
/// The solutions are collected first on the symbols `wrt1`, then on `wrt2`:
/// simple cancellation with `factor_terms`, all brackets multiplied out,
/// each term split into a factor that depends on `wrt1` and a coefficient,
/// and the coefficients of equal factors simplified together.
pub fn simpsol(sol: &[Expr], wrt1: &[Expr], wrt2: &[Expr], doit_: bool) -> Vec<Expr> {
    // There are often repeated integrals. Collect unique integrals and
    // evaluate each once and then substitute into the final result to replace
    // all occurrences in each of the solution equations.
    let mut rep: PyDict<Expr, Expr> = PyDict::new();
    if doit_ {
        for s in sol {
            for i in atoms(s, &[Pattern::Class(C::Integral)]) {
                rep.setdefault_with(i.clone(), || doit(&factor_terms(&i)));
            }
        }
    }
    sol.iter()
        .map(|s| equality(&lhs(s), &simprhs(&rhs(s), &rep, wrt1, wrt2)))
        .collect()
}

/// `simprhs(rhs, rep, wrt1, wrt2)`: simplifies the rhs of an ODE solution.
fn simprhs(rhs: &Expr, rep: &PyDict<Expr, Expr>, wrt1: &[Expr], wrt2: &[Expr]) -> Expr {
    let mut rhs = rhs.clone();
    if !rep.is_empty() {
        rhs = subs_dict(&rhs, rep);
    }
    let rhs = factor_terms(&rhs);
    let rhs = simp_coeff_dep(&rhs, wrt1, Some(wrt2));
    signsimp(&rhs, None)
}

/// `simp_coeff_dep(expr, wrt1, wrt2)`: splits rhs into terms, splits terms
/// into dep and coeff and collects on dep.
fn simp_coeff_dep(expr: &Expr, wrt1: &[Expr], wrt2: Option<&[Expr]>) -> Expr {
    let wrt1_p = patterns(wrt1);
    let has_wrt1 = |e: &Expr| rsympy_core::basic::has(e, &wrt1_p);
    let add_dep_terms = |e: &Expr| e.is_Add() && has_wrt1(e);
    let expandable = |e: &Expr| e.is_Mul() && e.args().iter().any(add_dep_terms);
    let expanded = replace_where(expr, &expandable, &|e| expand_mul(e, false));
    let mut dc: PyDict<Expr, Expr> = PyDict::new();
    for term in expanded.add_args() {
        let (mut coeff, dep) = term.as_independent(&wrt1_p, Some(false));
        // Collect together the coefficients for terms that have the same
        // dependence on wrt1 (after dep is normalised using simpdep).
        let mut dep = simpdep(&dep, wrt1);

        // See if the dependence on t cancels out...
        if !dep.is_cls(C::One) {
            let dep2 = factor_terms(&dep);
            if !has_wrt1(&dep2) {
                coeff = coeff * dep2;
                dep = s::one();
            }
        }

        match dc.get_mut(&dep) {
            None => {
                dc.insert(dep, coeff);
            }
            Some(c) => *c = &*c + coeff,
        }
    }
    // Apply the method recursively to the coefficients but this time
    // collecting on wrt2 rather than wrt2.
    let terms = dc.iter().map(|(d, c)| {
        let mut c = simpcoeff(c, wrt2);
        if let Some(wrt2) = wrt2 {
            c = simp_coeff_dep(&c, wrt2, None);
        }
        c * d
    });
    add(terms.collect())
}

/// `simpdep(term, wrt1)`: normalises factors involving t with powsimp and
/// recombines exp.
fn simpdep(term: &Expr, wrt1: &[Expr]) -> Expr {
    let canonicalise = |a: &Expr| {
        // Using factor_terms here isn't quite right because it leads to things
        // like exp(t*(1+t)) that we don't want. We do want to cancel factors
        // and pull out a common denominator but ideally the numerator would be
        // expressed as a standard form polynomial in t so we expand_mul
        // and collect afterwards.
        let (num, den) = factor_terms(a).as_numer_denom();
        let num = expand_mul(&num, true);
        let num = collect(&num, wrt1, None, false);
        num / den
    };
    let term = powsimp(term, Combine::All);
    let rep: PyDict<Expr, Expr> = atoms_exp(&term)
        .into_iter()
        .map(|e| {
            let v = exp(&canonicalise(e.arg(0)));
            (e, v)
        })
        .collect();
    subs_dict(&term, &rep)
}

/// `simpcoeff(coeff, wrt2)`: brings to a common fraction and cancels with
/// ratsimp.
fn simpcoeff(coeff: &Expr, wrt2: Option<&[Expr]>) -> Expr {
    let mut coeff = need::together(coeff);
    if coeff.is_polynomial(&[]) == Some(true) {
        // Calling ratsimp can be expensive. The main reason is to simplify
        // sums of terms with irrational denominators so we limit ourselves
        // to the case where the expression is polynomial in any symbols.
        // Maybe there's a better approach...
        coeff = need::ratsimp(&need::radsimp(&coeff));
    }
    // collect on secondary variables first and any remaining symbols after
    let wrt2 = wrt2.unwrap_or_default();
    let mut syms = wrt2.to_vec();
    syms.extend(ordered(difference(coeff.free_symbols(), wrt2)));
    let coeff = collect(&coeff, &syms, None, false);
    need::together(&coeff)
}

// ---------------------------------------------------------------------------
// first order systems, X' = A X + b

/// What `_first_order_type5_6_subs` finds for a coefficient matrix that is
/// a function of `t` times a constant matrix.
pub(crate) struct Type56 {
    pub(crate) func_coeff: Matrix,
    pub(crate) tau: Expr,
    pub(crate) t_: Expr,
    pub(crate) type_of_equation: &'static str,
    pub(crate) rhs: Option<Matrix>,
}

/// The dict of `linodesolve_type`.
pub(crate) struct SystemInfo {
    pub(crate) type_of_equation: &'static str,
    pub(crate) antiderivative: Option<Matrix>,
    pub(crate) type56: Option<Type56>,
}

/// `b is None or b.is_zero_matrix`.
fn none_or_zero(b: Option<&Matrix>) -> bool {
    b.is_none_or(|b| b.is_zero_matrix() == Some(true))
}

/// `linodesolve_type(A, t, b=b)`.
pub(crate) fn linodesolve_type(a: &Matrix, t: &Expr, b: Option<&Matrix>) -> SystemInfo {
    let is_non_constant = !matrix_is_constant(a, t);
    let is_non_homogeneous = !none_or_zero(b);
    let mut info = SystemInfo {
        type_of_equation: match (is_non_constant, is_non_homogeneous) {
            (false, false) => "type1",
            (false, true) => "type2",
            (true, false) => "type3",
            (true, true) => "type4",
        },
        antiderivative: None,
        type56: None,
    };
    if is_non_constant {
        let (anti, is_commuting) = _is_commutative_anti_derivative(a, t);
        if !is_commuting {
            raise(
                ErrorKind::NotImplementedError,
                "The system does not have a commutative antiderivative, it cannot be solved by \
                 linodesolve.",
            );
        }
        info.antiderivative = Some(anti);
        info.type56 = first_order_type5_6_subs(a, t, b);
        if let Some(m) = &info.type56 {
            info.type_of_equation = m.type_of_equation;
        }
    }
    info
}

/// `_first_order_type5_6_subs(A, t, b=b)`; `None` is the empty dict.
fn first_order_type5_6_subs(a: &Matrix, t: &Expr, b: Option<&Matrix>) -> Option<Type56> {
    let (term, a_factored) = factor_matrix(a, t)?;
    let is_homogeneous = none_or_zero(b);
    let t_ = underscored(t);
    let f_t = need::integrate(&term, t);
    let inverse = need::solveset(&equality(&t_, &f_t), t);

    // Note: A simple way to check if a function is invertible
    // or not.
    if !inverse.is_cls(C::FiniteSet) || inverse.has_cls(C::Piecewise) || inverse.args().len() != 1 {
        return None;
    }
    let mut b = b.cloned();
    if !is_homogeneous {
        b = b.map(|b| b.div(&term).subs(t, inverse.arg(0)));
    }
    Some(Type56 {
        func_coeff: a_factored,
        tau: f_t,
        t_,
        type_of_equation: if is_homogeneous { "type5" } else { "type6" },
        rhs: b,
    })
}

/// `linear_ode_to_matrix(eqs, funcs, t, order)`: `([A_order, ..., A_0], b)`.
pub(crate) fn linear_ode_to_matrix(
    eqs: &[Expr],
    funcs: &[Expr],
    t: &Expr,
    order: i64,
) -> (Vec<Matrix>, Matrix) {
    let too_high = |eq: &Expr| funcs.iter().any(|func| ode_order(eq, func) > order);
    if eqs.iter().any(too_high) {
        raise(
            ErrorKind::ODEOrderError,
            format!("Cannot represent system in {order}-order form"),
        );
    }

    let mut eqs = eqs.to_vec();
    let mut mats = Vec::new();
    let mut o = order;
    loop {
        // Work from the highest derivative down
        let syms: Vec<Expr> = funcs.iter().map(|func| diff_n(func, t, o)).collect();

        // Ai is the matrix for X(t).diff(t, o)
        // eqs is minus the remainder of the equations.
        let r = catch_kind(ErrorKind::NonlinearError, || {
            linear_eq_to_matrix(&eqs, &syms)
        });
        let Some((ai, b)) = r else {
            raise(
                ErrorKind::ODENonlinearError,
                "The system of ODEs is nonlinear.",
            )
        };
        let ai = ai.applyfunc(|e| expand_mul(e, true));
        mats.push(if o == order { ai } else { ai.neg() });
        if o == 0 {
            return (mats, b);
        }
        eqs = b.flat().iter().map(|eq| -eq).collect();
        o -= 1;
    }
}

/// `matrix_exp(A, t)`.
pub(crate) fn matrix_exp(a: &Matrix, t: &Expr) -> Matrix {
    let (p, exp_j) = matrix_exp_jordan_form(a, t);
    p.mul(&exp_j).mul(&p.inv())
}

/// `matrix_exp_jordan_form(A, t)`: `(P, expJ)`.
pub(crate) fn matrix_exp_jordan_form(a: &Matrix, t: &Expr) -> (Matrix, Matrix) {
    let (n_rows, m_cols) = a.shape();
    if n_rows != m_cols {
        value_error(format!(
            "Needed square matrix but got shape ({n_rows}, {m_cols})"
        ));
    } else if a.has(t) {
        value_error("Matrix A should not depend on t");
    }

    // jordan_chains(A): chains from Jordan normal form analogous to
    // M.eigenvects(), {e1: [[v111,v112,...], [v121, v122,...]], e2:...}
    let mut eigenchains: PyDict<Expr, Vec<Vec<Matrix>>> = PyDict::new();
    {
        let (p, blocks) = a.jordan_cells();
        let basis: Vec<Matrix> = (0..p.shape().1).map(|i| p.col(i)).collect();
        let mut n = 0;
        for b in blocks {
            let size = b.shape().0;
            eigenchains
                .setdefault_with(b.get(0, 0), Vec::new)
                .push(basis[n..n + size].to_vec());
            n += size;
        }
    }

    // Needed for consistency across Python versions:
    // sorted(eigenchains.items(), key=default_sort_key)
    let mut items: Vec<_> = eigenchains
        .iter()
        .map(|(e, chains)| (default_sort_key(e, None), e, chains))
        .collect();
    py_sort_by(&mut items, |x, y| key_lt(&x.0, &y.0));
    if items.windows(2).any(|w| key_eq(&w[0].0, &w[1].0)) {
        not_ported("sorting different eigenvalues with equal sort keys");
    }
    let isreal = !a.has(&s::imaginary_unit());

    // t**(j-i)/factorial(j-i) if j >= i else 0
    let entry = |i: usize, j: usize| {
        if j >= i {
            let k = (j - i) as i64;
            t.powi(k) / factorial(&Expr::integer(k))
        } else {
            s::zero()
        }
    };
    let mut blocks = Vec::new();
    let mut vectors: Vec<Matrix> = Vec::new();
    let mut seen_conjugate: Vec<Expr> = Vec::new();
    for (_, e, chains) in items {
        for chain in chains {
            let n = chain.len();
            let conj = e.conjugate();
            if isreal && *e != conj && eigenchains.contains_key(&conj) {
                if seen_conjugate.contains(e) {
                    continue;
                }
                seen_conjugate.push(conj);
                let exprt = exp(&(call(C::Re, vec![e.clone()]) * t));
                let imrt = call(C::Im, vec![e.clone()]) * t;
                let cos = call(C::Cos, vec![imrt.clone()]);
                let sin = call(C::Sin, vec![imrt]);
                let imblock = [[cos.clone(), sin.clone()], [-sin, cos]];
                // (expJblock2, a matrix of 2x2 matrices, read in place)
                let exp_jblock = Matrix::from_fn(2 * n, 2 * n, |i, j| {
                    let (bi, bj) = (i / 2, j / 2);
                    if bj < bi {
                        return s::zero();
                    }
                    let k = (bj - bi) as i64;
                    &imblock[i % 2][j % 2] * t.powi(k) / factorial(&Expr::integer(k))
                });
                blocks.push(exp_jblock.rscale(&exprt));
                for v in chain {
                    vectors.push(v.re());
                    vectors.push(v.im());
                }
            } else {
                vectors.extend(chain.iter().cloned());
                blocks.push(Matrix::from_fn(n, n, entry).rscale(&exp(&(e * t))));
            }
        }
    }

    let exp_j = Matrix::diag(&blocks);
    let p = Matrix::from_fn(n_rows, n_rows, |i, j| vectors[j].get(i, 0));
    (p, exp_j)
}

/// The keyword arguments of `linodesolve`.
#[derive(Default)]
pub(crate) struct LinodesolveOptions<'a> {
    pub(crate) b: Option<&'a Matrix>,
    /// `B`, the antiderivative
    pub(crate) anti: Option<&'a Matrix>,
    /// `type` (`None`: `"auto"`)
    pub(crate) type_: Option<&'a str>,
    pub(crate) doit: bool,
    pub(crate) tau: Option<&'a Expr>,
}

/// `linodesolve(A, t, b=b, B=B, type=type, doit=doit, tau=tau)`: the
/// solution vector of `X' = A(t) X + b(t)`.
pub(crate) fn linodesolve(a: &Matrix, t: &Expr, options: &LinodesolveOptions) -> Vec<Expr> {
    let mut b = options.b.cloned();
    let mut anti = options.anti.cloned();
    let tau = options.tau;
    let mut type_ = options.type_.unwrap_or("auto");
    let is_square = |m: &Matrix| m.shape().0 == m.shape().1;
    if !is_square(a) {
        raise(
            ErrorKind::NonSquareMatrixError,
            "The coefficient matrix must be a square",
        );
    }
    if let Some(b) = &b
        && a.shape().0 != b.shape().0
    {
        value_error(
            "The system of ODEs should have the same number of non-homogeneous terms and the \
             number of equations",
        );
    }
    if let Some(anti) = &anti {
        if !is_square(anti) {
            raise(
                ErrorKind::NonSquareMatrixError,
                "The antiderivative of the coefficient matrix must be a square",
            );
        }
        if a.shape().0 != anti.shape().0 {
            value_error(
                "The coefficient matrix and its antiderivative should have same dimensions",
            );
        }
    }
    check_type(type_);

    let n = a.shape().0;
    let cvect = Matrix::column((0..n).map(|_| dummy(None, &[])).collect());

    if b.is_none() && matches!(type_, "type2" | "type4" | "type6") {
        b = Some(Matrix::zeros(n, 1));
    }

    let mut is_transformed = tau.is_some();
    let passed_auto = type_ == "auto";
    if passed_auto {
        let info = linodesolve_type(a, t, b.as_ref());
        type_ = info.type_of_equation;
        anti = info.antiderivative;
    }
    if matches!(type_, "type5" | "type6") {
        is_transformed = true;
        if !passed_auto && tau.is_none() {
            let info = first_order_type5_6_subs(a, t, b.as_ref());
            let Some(info) = info else {
                value_error(format!("The system passed isn't {type_}."))
            };
            // tau, t = system_info['tau'], system_info['t_']
            // A = system_info['A'], a key that the dict never has
            let _ = info;
            key_error("'A'");
        }
    }

    let intx_wrtt = |x: &Expr| {
        if x.truthy() {
            integral(x, &[Limit::Expr(t.clone())])
        } else {
            s::zero()
        }
    };
    let b_or_error = || match &b {
        Some(b) => b.clone(),
        None => raise(
            ErrorKind::TypeError,
            "unsupported operand type(s) for *: a matrix and 'NoneType'",
        ),
    };
    let mut sol_vector = if matches!(type_, "type1" | "type2" | "type5" | "type6") {
        let (p, j) = matrix_exp_jordan_form(a, t);
        let p = p.simplify();
        if matches!(type_, "type1" | "type5") {
            p.mul(&j.mul(&cvect))
        } else {
            let jinv = j.subs(t, &-t);
            let inner = jinv.mul(&p.inv()).mul(&b_or_error()).applyfunc(intx_wrtt);
            p.mul(&j).mul(&inner.add(&cvect))
        }
    } else {
        let anti = match anti {
            Some(anti) => anti,
            None => _is_commutative_anti_derivative(a, t).0,
        };
        if type_ == "type3" {
            anti.exp().mul(&cvect)
        } else {
            let inner = anti.neg().exp().mul(&b_or_error()).applyfunc(intx_wrtt);
            anti.exp().mul(&inner.add(&cvect))
        }
    };

    if is_transformed {
        let Some(tau) = tau else {
            raise(ErrorKind::SympifyError, "SympifyError: None")
        };
        sol_vector = sol_vector.subs(t, tau);
    }

    let gens = ordered(sol_vector.atoms_exp());
    let mut sol_vector = sol_vector.flat();
    if type_ != "type1" {
        sol_vector = sol_vector.iter().map(|s| expand_mul(s, true)).collect();
    }
    sol_vector = sol_vector
        .iter()
        .map(|s| collect(s, &gens, None, true))
        .collect();
    if options.doit {
        sol_vector = sol_vector.iter().map(doit).collect();
    }
    sol_vector
}

/// `linodesolve`'s check of its argument `type`.
fn check_type(type_: &str) {
    if !matches!(
        type_,
        "type1" | "type2" | "type3" | "type4" | "type5" | "type6" | "auto"
    ) {
        value_error("The input type should be a valid one");
    }
}

/// `_matrix_is_constant(M, t)`.
fn matrix_is_constant(m: &Matrix, t: &Expr) -> bool {
    let deps = patterns(std::slice::from_ref(t));
    m.flat()
        .iter()
        .all(|coef| is_zero(&coef.as_independent(&deps, Some(true)).1))
}

/// `canonical_odes(eqs, funcs, t)`: the systems solved for the highest
/// derivatives.
pub fn canonical_odes(eqs: &[Expr], funcs: &[Expr], t: &Expr) -> Vec<Vec<Expr>> {
    let order = get_func_order(eqs, funcs);
    let highest: Vec<Expr> = funcs
        .iter()
        .map(|func| diff_n(func, t, order_of(&order, func)))
        .collect();
    need::solve_dicts(eqs, &highest)
        .iter()
        .map(|eq| {
            highest
                .iter()
                .map(|d| equality(d, eq.get(d).unwrap_or_else(|| key_error(d))))
                .collect()
        })
        .collect()
}

/// `_is_commutative_anti_derivative(A, t)`.
pub(crate) fn _is_commutative_anti_derivative(a: &Matrix, t: &Expr) -> (Matrix, bool) {
    let b = a.integrate(t);
    let is_commuting = b
        .mul(a)
        .sub(&a.mul(&b))
        .applyfunc(expand)
        .applyfunc(factor_terms)
        .is_zero_matrix();
    (b, is_commuting.unwrap_or(false))
}

/// `_factor_matrix(A, t)`: `(term, A/term)` if that is constant.
fn factor_matrix(a: &Matrix, t: &Expr) -> Option<(Expr, Matrix)> {
    let deps = patterns(std::slice::from_ref(t));
    let term = a
        .flat()
        .iter()
        .map(|element| element.as_independent(&deps, None).1)
        .find(|temp_term| temp_term.has(t))?;
    let a_factored = a.div(&term).applyfunc(need::ratsimp);
    matrix_is_constant(&a_factored, t).then_some((term, a_factored))
}

// ---------------------------------------------------------------------------
// second order systems

/// `_is_second_order_type2(A, t)`: the term when it is of the type.
fn is_second_order_type2(a: &Matrix, t: &Expr) -> Option<Expr> {
    let (term, _) = factor_matrix(a, t)?;
    let term = s::one() / term;
    if term.is_polynomial(&[]) != Some(true) {
        return None;
    }
    let poly = need::poly_terms(&expand(&term), std::slice::from_ref(t), true);
    if !matches!(poly.monoms[0][0], 2 | 4) {
        return None;
    }
    let cs = get_poly_coeffs(&poly, 4);
    let [a, b, c, d, e] = &cs[..] else {
        unreachable!("order + 1 coefficients")
    };
    let root = |e: &Expr| need::powdenest(&sqrt(e, None), true);
    let a1 = &root(a);
    let c1 = &root(e);
    let b1 = &root(&(c - Expr::integer(2) * a1 * c1));
    let two = Expr::integer(2);
    let is_type2 = *b == &two * a1 * b1 && *d == &two * b1 * c1;
    is_type2.then(|| a1 * t.powi(2) + b1 * t + c1)
}

/// `_get_poly_coeffs(poly, order)`.
fn get_poly_coeffs(poly: &PolyTerms, order: usize) -> Vec<Expr> {
    let mut cs = vec![s::zero(); order + 1];
    for (c, m) in poly.coeffs.iter().zip(&poly.monoms) {
        // cs[-1-m[0]] = c
        match usize::try_from(m[0])
            .ok()
            .and_then(|m| order.checked_sub(m))
        {
            Some(i) => cs[i] = c.clone(),
            None => raise(ErrorKind::IndexError, "list assignment index out of range"),
        }
    }
    cs
}

/// What `_match_second_order_type` found.
enum SecondOrder {
    Type0,
    Type1 {
        a1: Matrix,
    },
    Type2 {
        a0: Matrix,
        g_t: Expr,
        tau: Expr,
        t_: Expr,
    },
}

/// `_match_second_order_type(A1, A0, t)`. (Its argument `b` is never
/// given.)
fn match_second_order_type(a1: &Matrix, a0: &Matrix, t: &Expr) -> SecondOrder {
    let n = a1.shape().0;
    if matrix_is_constant(a1, t) && matrix_is_constant(a0, t) {
        return SecondOrder::Type0;
    }
    let zero = |m: &Matrix| m.is_zero_matrix() == Some(true);
    if zero(&a1.add(&a0.scale(t)).applyfunc(|e| expand_mul(e, true))) {
        return SecondOrder::Type1 { a1: a1.clone() };
    }
    if zero(a1)
        && let Some(term) = is_second_order_type2(a0, t)
    {
        let cs = get_poly_coeffs(&need::poly_terms(&term, std::slice::from_ref(t), true), 2);
        let (a, b, c) = (&cs[0], &cs[1], &cs[2]);
        let shift = b.powi(2) / 4 - a * c;
        let a0 = a0
            .scale(&expand(&term.powi(2)))
            .applyfunc(need::ratsimp)
            .add(&Matrix::eye(n).rscale(&shift));
        let tau = need::integrate(&(s::one() / &term), t);
        return SecondOrder::Type2 {
            a0,
            g_t: sqrt(&term, None),
            tau,
            t_: underscored(t),
        };
    }
    SecondOrder::Type0
}

/// `_second_order_subs_type1(A, b, funcs, t)`.
fn second_order_subs_type1(a: &Matrix, b: &Matrix, funcs: &[Expr], t: &Expr) -> Vec<Expr> {
    let u = funcs.iter().map(|func| t * func.diff(t) - func);
    let tb = b.rscale(t);
    let sol = linodesolve(
        a,
        t,
        &LinodesolveOptions {
            b: Some(&tb),
            ..Default::default()
        },
    );
    let reduced_eqs: Vec<Expr> = sol.iter().zip(u).map(|(s, u)| equality(&u, s)).collect();
    first(canonical_odes(&reduced_eqs, funcs, t))
}

/// `_second_order_subs_type2(A, funcs, t_)`.
fn second_order_subs_type2(a: &Matrix, funcs: &[Expr], t_: &Expr) -> (Vec<Expr>, Vec<Expr>) {
    let new_funcs: Vec<Expr> = funcs
        .iter()
        .map(|f| new_function(&format!("{}_", func_name(f)), t_))
        .collect();
    let rhss = a.mul(&Matrix::column(new_funcs.clone())).flat();
    let new_eqs = new_funcs
        .iter()
        .zip(&rhss)
        .map(|(func, rhs)| equality(&diff_n(func, t_, 2), rhs))
        .collect();
    (new_eqs, new_funcs)
}

/// `_is_euler_system(As, t)`.
fn is_euler_system(mats: &[Matrix], t: &Expr) -> bool {
    mats.iter()
        .enumerate()
        .all(|(i, a)| matrix_is_constant(&a.scale(&t.powi(i as i64)).applyfunc(need::ratsimp), t))
}

// ---------------------------------------------------------------------------
// classification

/// The dict of `_classify_linear_system` for a linear system in canonical
/// form; `None` is a missing key.
#[derive(Default)]
pub(crate) struct LinearMatch {
    pub(crate) eqs: Vec<Expr>,
    pub(crate) funcs: Vec<Expr>,
    pub(crate) order: PyDict<Expr, i64>,
    pub(crate) is_homogeneous: bool,
    /// (type5 systems have the key with whatever `b` was)
    pub(crate) rhs: Option<Matrix>,
    pub(crate) func_coeff: Option<Matrix>,
    pub(crate) is_constant: Option<bool>,
    pub(crate) type_of_equation: &'static str,
    pub(crate) commutative_antiderivative: Option<Matrix>,
    pub(crate) is_second_order: bool,
    pub(crate) is_transformed: bool,
    pub(crate) is_higher_order: bool,
    pub(crate) t_: Option<Expr>,
    pub(crate) tau: Option<Expr>,
    /// `'A1'`
    pub(crate) a1: Option<Matrix>,
    /// `'A0'`
    pub(crate) a0: Option<Matrix>,
    /// `'g(t)'`
    pub(crate) g_t: Option<Expr>,
    /// `'J'`
    pub(crate) j: Option<Matrix>,
    /// `'f(t)'`
    pub(crate) f_t: Option<Expr>,
    /// `'P'`
    pub(crate) p: Option<Matrix>,
}

/// What `_classify_linear_system` returns, when not `None`.
pub(crate) enum Classified {
    /// `{'is_implicit': True, 'canon_eqs': ...}`
    Implicit(Vec<Vec<Expr>>),
    Linear(Box<LinearMatch>),
}

/// `_classify_linear_system(eqs, funcs, t, is_canon=is_canon)`.
pub(crate) fn _classify_linear_system(
    eqs: &[Expr],
    funcs: &[Expr],
    t: &Expr,
    is_canon: bool,
) -> Option<Classified> {
    // Error for i == 0 can be added but isn't for now

    // Check for len(funcs) == len(eqs)
    if funcs.len() != eqs.len() {
        value_error("Number of functions given is not equal to the number of equations");
    }
    // ValueError when functions have more than one arguments
    for func in funcs {
        if func.args().len() != 1 {
            value_error(format!(
                "dsolve() and classify_sysode() work with functions of one variable only, not {func}"
            ));
        }
    }

    // Getting the func_dict and order using the helper
    // function
    let order = get_func_order(eqs, funcs);
    let system_order = max_order(&order, funcs);
    let is_higher_order = system_order > 1;
    let is_second_order = system_order == 2 && funcs.iter().all(|f| order_of(&order, f) == 2);

    // Linearity check
    let linear = catch_kind(ErrorKind::ODENonlinearError, || {
        let mut canon_eqs = if is_canon {
            vec![eqs.to_vec()]
        } else {
            canonical_odes(eqs, funcs, t)
        };
        if canon_eqs.len() == 1 {
            let canon = canon_eqs.remove(0);
            Ok(linear_ode_to_matrix(&canon, funcs, t, system_order))
        } else {
            Err(canon_eqs)
        }
    });
    // When the system of ODEs is non-linear, an ODENonlinearError is raised.
    // This function catches the error and None is returned.
    let (mats, b) = match linear? {
        Ok(m) => m,
        Err(canon_eqs) => return Some(Classified::Implicit(canon_eqs)),
    };

    // Homogeneous check
    let is_homogeneous = b.is_zero_matrix() == Some(true);

    let mut m = Box::new(LinearMatch {
        eqs: eqs.to_vec(),
        funcs: funcs.to_vec(),
        order,
        is_homogeneous,
        ..Default::default()
    });
    if !is_homogeneous {
        m.rhs = Some(b.clone());
    }

    let is_constant = mats.iter().all(|a| matrix_is_constant(a, t));

    // The match['is_linear'] check will be added in the future when this
    // function becomes ready to deal with non-linear systems of ODEs
    if !is_higher_order {
        let Some(a) = mats.get(1) else {
            raise(ErrorKind::IndexError, "list index out of range")
        };
        // Constant coefficient check
        let is_constant = matrix_is_constant(a, t);
        m.is_constant = Some(is_constant);
        // (NotImplementedError: return None)
        let info = catch_kind(ErrorKind::NotImplementedError, || {
            linodesolve_type(a, t, Some(&b))
        })?;
        m.func_coeff = Some(a.clone());
        m.type_of_equation = info.type_of_equation;
        if let Some(sub) = info.type56 {
            m.func_coeff = Some(sub.func_coeff);
            m.tau = Some(sub.tau);
            m.t_ = Some(sub.t_);
            m.rhs = sub.rhs;
        }
        if !is_constant {
            m.commutative_antiderivative = info.antiderivative;
        }
        return Some(Classified::Linear(m));
    }

    m.type_of_equation = "type0";
    if is_second_order {
        match match_second_order_type(&mats[1], &mats[2], t) {
            SecondOrder::Type0 => {}
            SecondOrder::Type1 { a1 } => {
                m.type_of_equation = "type1";
                m.a1 = Some(a1);
            }
            SecondOrder::Type2 { a0, g_t, tau, t_ } => {
                m.type_of_equation = "type2";
                m.a0 = Some(a0);
                m.g_t = Some(g_t);
                m.tau = Some(tau);
                m.is_transformed = true;
                m.t_ = Some(t_);
            }
        }
        m.is_second_order = true;
    }

    // If system is constant, then no need to check if its in euler
    // form or not. It will be easier and faster to directly proceed
    // to solve it.
    if m.type_of_equation == "type0" && !is_constant {
        if is_euler_system(&mats, t) {
            m.is_transformed = true;
            m.type_of_equation = "type1";
            m.t_ = Some(underscored(t));
        } else {
            let is_jordan = |m: &Matrix| m.equals(&Matrix::jordan_block(m.shape().0, &m.get(0, 0)));
            let (last, rest) = mats.split_last().expect("A_0 is always there");
            let terms = factor_matrix(last, t);
            if rest[1..].iter().all(|a| a.is_zero_matrix() == Some(true))
                && let Some((f_t, a)) = terms
                && !is_jordan(&a)
            {
                let (p, j) = a.jordan_form();
                m.type_of_equation = "type2";
                m.j = Some(j);
                m.f_t = Some(f_t);
                m.p = Some(p);
                m.is_transformed = true;
            }
        }
        if m.type_of_equation != "type0" && is_second_order {
            m.is_second_order = false;
        }
    }
    m.is_higher_order = is_higher_order;
    Some(Classified::Linear(m))
}

/// `_preprocess_eqs(eqs)`.
fn preprocess_eqs(eqs: &[Expr]) -> Vec<Expr> {
    eqs.iter()
        .map(|eq| {
            if eq.is_cls(C::Equality) {
                eq.clone()
            } else {
                equality(eq, &s::zero())
            }
        })
        .collect()
}

// ---------------------------------------------------------------------------
// dividing a system into components

/// A dict from each function to a set of functions.
type FuncMap = PyDict<Expr, Vec<Expr>>;
type Edges = Vec<(Expr, Expr)>;

/// `_eqs2dict(eqs, funcs)`: `(eqsmap, eqsorig)`.
fn eqs2dict(eqs: &[Expr], funcs: &[Expr]) -> (FuncMap, PyDict<Expr, Expr>) {
    let mut eqsorig = PyDict::new();
    let mut eqsmap = PyDict::new();
    for eq in eqs {
        // f1, = eq.lhs.atoms(AppliedUndef)
        let Ok([f1]) = <[Expr; 1]>::try_from(applied_undefs(&lhs(eq))) else {
            value_error("not one value to unpack (expected 1)")
        };
        let mut f2s = applied_undefs(&rhs(eq));
        f2s.retain(|f| *f != f1 && funcs.contains(f));
        eqsmap.insert(f1.clone(), f2s);
        eqsorig.insert(f1, eq.clone());
    }
    (eqsmap, eqsorig)
}

/// `_dict2graph(d)`: `(nodes, edges)`. The edges from one node are in the
/// order of a set.
fn dict2graph(d: &FuncMap) -> (Vec<Expr>, Edges) {
    let nodes = d.keys().cloned().collect();
    let edges = d
        .iter()
        .flat_map(|(f1, f2s)| f2s.iter().map(move |f2| (f1.clone(), f2.clone())))
        .collect();
    (nodes, edges)
}

/// `strongly_connected_components(G)` (`utilities/iterables.py`): Tarjan's
/// algorithm without recursion, in reverse topological order.
fn strongly_connected_components(nodes: &[Expr], edges: &Edges) -> Vec<Vec<Expr>> {
    let mut gmap: FuncMap = nodes.iter().map(|v| (v.clone(), Vec::new())).collect();
    for (v1, v2) in edges {
        match gmap.get_mut(v1) {
            Some(l) => l.push(v2.clone()),
            None => key_error(v1),
        }
    }

    struct Tarjan<'a> {
        gmap: &'a FuncMap,
        lowlink: PyDict<Expr, usize>,
        indices: PyDict<Expr, usize>,
        stack: Vec<Expr>,
        /// A vertex and how many of its neighbours are done.
        callstack: Vec<(Expr, usize)>,
        components: Vec<Vec<Expr>>,
    }
    impl Tarjan<'_> {
        fn start(&mut self, v: &Expr) {
            let index = self.stack.len();
            self.indices.insert(v.clone(), index);
            self.lowlink.insert(v.clone(), index);
            self.stack.push(v.clone());
            if !self.gmap.contains_key(v) {
                key_error(v);
            }
            self.callstack.push((v.clone(), 0));
        }

        fn lower(&mut self, v: &Expr, to: usize) {
            let low = self.lowlink.get_mut(v).expect("started");
            *low = to.min(*low);
        }

        fn finish(&mut self, v1: &Expr) {
            // Finished a component?
            if self.lowlink.get(v1) == self.indices.get(v1) {
                let at = self.stack.iter().rposition(|v| v == v1).expect("stacked");
                self.components.push(self.stack.split_off(at));
            }
            let (v2, _) = self.callstack.pop().expect("v1 is there");
            if let Some((v1, _)) = self.callstack.last().cloned() {
                let low = *self.lowlink.get(&v2).expect("started");
                self.lower(&v1, low);
            }
        }
    }

    let mut st = Tarjan {
        gmap: &gmap,
        lowlink: PyDict::new(),
        indices: PyDict::new(),
        stack: Vec::new(),
        callstack: Vec::new(),
        components: Vec::new(),
    };
    for v in nodes {
        if st.indices.contains_key(v) {
            continue;
        }
        st.start(v);
        while let Some((v1, done)) = st.callstack.last_mut() {
            let v1 = v1.clone();
            let next = gmap.get(&v1).expect("a vertex").get(*done);
            *done += 1;
            match next {
                // Finished children of v1?
                None => st.finish(&v1),
                // Recurse on v2
                Some(v2) if !st.indices.contains_key(v2) => st.start(v2),
                Some(v2) if st.stack.contains(v2) => {
                    let index = *st.indices.get(v2).expect("seen");
                    st.lower(&v1, index);
                }
                Some(_) => {}
            }
        }
    }
    st.components
}

/// `connected_components(G)` (`utilities/iterables.py`).
fn connected_components(nodes: &[Expr], edges: &Edges) -> Vec<Vec<Expr>> {
    let undirected = edges
        .iter()
        .flat_map(|(v1, v2)| [(v1.clone(), v2.clone()), (v2.clone(), v1.clone())])
        .collect();
    strongly_connected_components(nodes, &undirected)
}

/// `_component_division(eqs, funcs, t)`: the weakly connected components,
/// each a list of its strongly connected components.
///
/// SymPy goes on to call `_combine_type1_subsystems` with the *lists* of
/// functions for `funcs`. That asks `eq2.has(funcs[i])` for a list, which is
/// false for any expression, so it combines nothing and is not called here.
///
/// The edges come from sets: when a function depends on several others,
/// SymPy's order of the equations within a component can change with the
/// hash seed.
pub fn _component_division(eqs: &[Expr], funcs: &[Expr]) -> Vec<Vec<Vec<Expr>>> {
    let (eqsmap, eqsorig) = eqs2dict(eqs, funcs);
    divide(&eqsmap, &eqsorig)
}

fn divide(eqsmap: &FuncMap, eqsorig: &PyDict<Expr, Expr>) -> Vec<Vec<Vec<Expr>>> {
    let (nodes, edges) = dict2graph(eqsmap);
    connected_components(&nodes, &edges)
        .iter()
        .map(|cc| {
            let eqsmap_c: FuncMap = cc
                .iter()
                .map(|f| (f.clone(), eqsmap.get(f).expect("a node").clone()))
                .collect();
            let (nodes, edges) = dict2graph(&eqsmap_c);
            strongly_connected_components(&nodes, &edges)
                .iter()
                .map(|scc| {
                    let eq = |f| eqsorig.get(f).expect("a node").clone();
                    scc.iter().map(eq).collect()
                })
                .collect()
        })
        .collect()
}

// ---------------------------------------------------------------------------
// solving

/// `_linear_ode_solver(match)`.
fn linear_ode_solver(m: &LinearMatch, t: &Expr) -> Vec<Expr> {
    let t = m.t_.as_ref().unwrap_or(t);
    let Some(a) = &m.func_coeff else {
        key_error("'func_coeff'")
    };
    let sol_vector = linodesolve(
        a,
        t,
        &LinodesolveOptions {
            b: m.rhs.as_ref(),
            // Note: To make B None when the matrix has constant
            // coefficient
            anti: m.commutative_antiderivative.as_ref(),
            type_: Some(m.type_of_equation),
            doit: false,
            tau: m.tau.as_ref(),
        },
    );
    m.funcs
        .iter()
        .zip(&sol_vector)
        .map(|(f, s)| equality(f, s))
        .collect()
}

/// `_select_equations(eqs, funcs, key=key)`.
fn select_equations(eqs: &[Expr], funcs: &[Expr], key: impl Fn(&Expr) -> Expr) -> Vec<Expr> {
    let eq_dict: PyDict<Expr, Expr> = eqs.iter().map(|e| (lhs(e), rhs(e))).collect();
    funcs
        .iter()
        .map(|f| {
            let k = key(f);
            equality(f, eq_dict.get(&k).unwrap_or_else(|| key_error(&k)))
        })
        .collect()
}

/// `try: f() except NotImplementedError: None`, for an `f` that can return
/// `None` itself.
fn try_solve(f: impl FnOnce() -> Option<Vec<Expr>>) -> Option<Vec<Expr>> {
    catch_kind(ErrorKind::NotImplementedError, f).flatten()
}

/// `_higher_order_ode_solver(match)`.
fn higher_order_ode_solver(m: &LinearMatch, t: &Expr) -> Option<Vec<Expr>> {
    let funcs = &m.funcs;
    let type_ = m.type_of_equation;
    let is_euler = m.is_transformed && type_ == "type1";
    let is_higher_order_type2 = m.is_transformed && type_ == "type2" && m.p.is_some();

    let (mut new_eqs, new_funcs) = if m.is_second_order {
        second_order_to_first_order(
            &m.eqs,
            funcs,
            t,
            &SecondOrderOptions {
                type_,
                a1: m.a1.as_ref(),
                a0: m.a0.as_ref(),
                b: m.rhs.as_ref(),
                t_: m.t_.as_ref(),
            },
        )
    } else {
        let kwargs = Type2Options {
            j: m.j.as_ref(),
            f_t: m.f_t.as_ref(),
            p: m.p.as_ref(),
            b: m.rhs.as_ref(),
        };
        higher_order_to_first_order(&m.eqs, &m.order, t, funcs, type_, &kwargs)
    };

    let orig_t = t;
    let mut t = t.clone();
    if m.is_transformed
        && let Some(t_) = &m.t_
    {
        t = t_.clone();
    }

    if !is_higher_order_type2 {
        let derivs: Vec<Expr> = new_funcs.iter().map(|f| f.diff(&t)).collect();
        new_eqs = select_equations(&new_eqs, &derivs, Expr::clone);
    }

    // NotImplementedError may be raised when the system may be actually
    // solvable if it can be just divided into sub-systems
    let mut sol = None;
    if !is_higher_order_type2 {
        sol = try_solve(|| strong_component_solver(&new_eqs, &new_funcs, &t));
    }
    // Dividing the system only when it becomes essential
    if sol.is_none() {
        sol = try_solve(|| Some(component_solver(&new_eqs, &new_funcs, &t)));
    }
    let sol = sol?;

    let is_second_order_type2 = m.is_second_order && type_ == "type2";
    let underscores = if m.is_transformed { "__" } else { "_" };
    let mut sol = select_equations(&sol, funcs, |x| {
        new_function(&format!("{}{underscores}0", func_name(x)), &t)
    });

    if m.is_transformed {
        if is_second_order_type2 {
            let g_t = m.g_t.as_ref().unwrap_or_else(|| key_error("'g(t)'"));
            let tau = m.tau.as_ref().unwrap_or_else(|| key_error("'tau'"));
            sol = sol
                .iter()
                .map(|s| equality(&lhs(s), &(rhs(s).subs(&t, tau) * g_t)))
                .collect();
        } else if is_euler {
            let tau = m.t_.as_ref().unwrap_or_else(|| key_error("'t_'"));
            let log_t = call(C::Log, vec![orig_t.clone()]);
            sol = sol.iter().map(|s| s.subs(tau, &log_t)).collect();
        } else if is_higher_order_type2 {
            let p = m.p.as_ref().expect("checked above");
            let sol_vector = p.mul(&Matrix::column(sol.iter().map(rhs).collect())).flat();
            sol = funcs
                .iter()
                .zip(&sol_vector)
                .map(|(f, s)| equality(f, s))
                .collect();
        }
    }
    Some(sol)
}

/// `_strong_component_solver(eqs, funcs, t)`: `None` when the system cannot
/// be solved as a whole.
fn strong_component_solver(eqs: &[Expr], funcs: &[Expr], t: &Expr) -> Option<Vec<Expr>> {
    // Assuming that we can't get an implicit system
    // since we are already canonical equations from
    // dsolve_system
    let sol = match _classify_linear_system(eqs, funcs, t, true)? {
        Classified::Linear(m) if m.is_higher_order => higher_order_ode_solver(&m, t),
        Classified::Linear(m) => Some(linear_ode_solver(&m, t)),
        Classified::Implicit(_) => None,
    };

    // Note: For now, only linear systems are handled by this function
    // hence, the match condition is added. This can be removed later.
    if sol.is_none() && eqs.len() == 1 {
        let sol = dsolve(&eqs[0], Some(&funcs[0]));
        let variables = free_symbols(eqs);
        let new_constants: Vec<Expr> = (0..ode_order(&eqs[0], &funcs[0]))
            .map(|_| dummy(None, &[]))
            .collect();
        let sol = match sol {
            Sols::One(sol) => sol,
            // (sol = [[eq1, eq2, ...]], whose lhs every caller reads)
            Sols::Many(_) => not_ported(
                "dsolve_system with several solutions for one equation (an AttributeError)",
            ),
        };
        return Some(vec![constant_renumber(
            &sol,
            Some(&variables),
            Some(&new_constants),
        )]);
    }
    // To add non-linear case here in future
    sol
}

/// `_get_funcs_from_canon(eqs)`.
fn get_funcs_from_canon(eqs: &[Expr]) -> Vec<Expr> {
    eqs.iter().map(|eq| lhs(eq).arg(0).clone()).collect()
}

/// `_weak_component_solver(wcc, t)`.
fn weak_component_solver(wcc: &[Vec<Expr>], t: &Expr) -> Vec<Expr> {
    // We will divide the systems into sccs
    // only when the wcc cannot be solved as
    // a whole
    let eqs = wcc.concat();
    let funcs = get_funcs_from_canon(&eqs);
    if let Some(sol) = strong_component_solver(&eqs, &funcs, t)
        && !sol.is_empty()
    {
        return sol;
    }

    let mut sol: Vec<Expr> = Vec::new();
    for eqs in wcc {
        let funcs = get_funcs_from_canon(eqs);

        // Substituting solutions for the dependent
        // variables solved in previous SCC, if any solved.
        let known: PyDict<Expr, Expr> = sol.iter().map(|s| (lhs(s), rhs(s))).collect();
        let comp_eqs: Vec<Expr> = eqs.iter().map(|eq| subs_dict(eq, &known)).collect();
        match strong_component_solver(&comp_eqs, &funcs, t) {
            Some(scc_sol) => sol.extend(scc_sol),
            None => raise(
                ErrorKind::NotImplementedError,
                "The system of ODEs passed cannot be solved by dsolve_system.",
            ),
        }
    }
    sol
}

/// `_component_solver(eqs, funcs, t)`.
fn component_solver(eqs: &[Expr], funcs: &[Expr], t: &Expr) -> Vec<Expr> {
    _component_division(eqs, funcs)
        .iter()
        .flat_map(|wcc| weak_component_solver(wcc, t))
        .collect()
}

// ---------------------------------------------------------------------------
// reducing the order

/// The keyword arguments of `_second_order_to_first_order`.
struct SecondOrderOptions<'a> {
    type_: &'static str,
    a1: Option<&'a Matrix>,
    a0: Option<&'a Matrix>,
    b: Option<&'a Matrix>,
    t_: Option<&'a Expr>,
}

/// `_second_order_to_first_order(eqs, funcs, t, type=..., A1=..., A0=...,
/// b=..., t_=...)`: `(new_eqs, new_funcs)`.
fn second_order_to_first_order(
    eqs: &[Expr],
    funcs: &[Expr],
    t: &Expr,
    o: &SecondOrderOptions,
) -> (Vec<Expr>, Vec<Expr>) {
    let mut type_ = o.type_;
    let (mut a1, mut a0, mut b) = (o.a1.cloned(), o.a0.cloned(), o.b.cloned());
    if type_ == "type1" && a1.is_none()
        || type_ == "type2" && a0.is_none()
        || type_ == "auto" && (a1.is_none() || a0.is_none())
    {
        let (mats, b_) = linear_ode_to_matrix(eqs, funcs, t, 2);
        a1 = Some(mats[1].clone());
        a0 = Some(mats[2].clone());
        b = Some(b_);
        if !mats[0].is_identity() {
            value_error("The system must be in its canonical form.");
        }
    }
    let mut t = t.clone();
    if type_ == "auto" {
        // (set above, or both given)
        let (Some(m1), Some(m0)) = (&a1, &a0) else {
            unreachable!("computed above when missing")
        };
        (type_, a1, a0) = match match_second_order_type(m1, m0, &t) {
            SecondOrder::Type0 => ("type0", None, None),
            SecondOrder::Type1 { a1 } => ("type1", Some(a1), None),
            SecondOrder::Type2 { a0, .. } => ("type2", None, Some(a0)),
        };
    }
    let mut eqs = eqs.to_vec();
    let mut funcs = funcs.to_vec();
    let all_orders = |funcs: &[Expr], n: i64| -> PyDict<Expr, i64> {
        funcs.iter().map(|f| (f.clone(), n)).collect()
    };
    let mut sys_order = all_orders(&funcs, 2);
    if type_ == "type1" {
        // zeros(n) is square: it stands for a zero vector here
        let b = b.unwrap_or_else(|| Matrix::zeros(eqs.len(), eqs.len()));
        let a1 = a1.as_ref().expect("computed above when missing");
        eqs = second_order_subs_type1(a1, &b, &funcs, &t);
        sys_order = all_orders(&funcs, 1);
    }
    if type_ == "type2" {
        t = o.t_.cloned().unwrap_or_else(|| underscored(&t));
        let a0 = a0.as_ref().expect("computed above when missing");
        (eqs, funcs) = second_order_subs_type2(a0, &funcs, &t);
        sys_order = all_orders(&funcs, 2);
    }
    let none = Type2Options::default();
    higher_order_to_first_order(&eqs, &sys_order, &t, &funcs, "type0", &none)
}

/// The keyword arguments of `_higher_order_to_first_order` for `type2`.
#[derive(Default)]
struct Type2Options<'a> {
    j: Option<&'a Matrix>,
    f_t: Option<&'a Expr>,
    p: Option<&'a Matrix>,
    b: Option<&'a Matrix>,
}

/// `_higher_order_type2_to_sub_systems(J, f_t, funcs, t, max_order, b=b,
/// P=P)`.
fn higher_order_type2_to_sub_systems(
    o: &Type2Options,
    funcs: &[Expr],
    t: &Expr,
    max_order: i64,
) -> (Vec<Expr>, Vec<Expr>) {
    // Note: To add a test for this ValueError
    let (j, f_t) = match (o.j, o.f_t) {
        (Some(j), Some(f_t)) if matrix_is_constant(j, t) => (j, f_t),
        _ => value_error("Correctly input for args 'A' and 'f_t' for Linear, Higher Order, Type 2"),
    };
    let b = o.b.filter(|b| b.is_zero_matrix() != Some(true));
    if o.p.is_none() && b.is_some() {
        value_error("Provide the keyword 'P' for matrix P in A = P * J * P-1.");
    }
    let new_funcs: Vec<Expr> = funcs
        .iter()
        .map(|f| new_function(&format!("{}__0", func_name(f)), t))
        .collect();
    let x = Matrix::column(new_funcs.clone());
    let mut new_eqs = x.diff(t, max_order).sub(&j.rscale(f_t).mul(&x));
    if let (Some(b), Some(p)) = (b, o.p) {
        new_eqs = new_eqs.sub(&p.inv().mul(b));
    }
    let new_eqs = first(canonical_odes(&new_eqs.flat(), &new_funcs, t));
    (new_eqs, new_funcs)
}

/// `_get_coeffs_from_subs_expression(expr)`: `{order: coefficient}` of the
/// derivatives in a sum of `Subs`.
fn get_coeffs_from_subs_expression(expr: &Expr) -> PyDict<i64, Expr> {
    // list(....keys())[0]
    let first_order = |e: &Expr| -> i64 {
        let d = get_coeffs_from_subs_expression(e);
        *d.keys().next().expect("at least one term")
    };
    let mut coeffs = PyDict::new();
    if expr.is_cls(C::Subs) {
        let free_symbol = expr.arg(1).arg(0);
        coeffs.insert(ode_order(expr.arg(0), free_symbol), s::one());
    } else if expr.is_cls(C::Mul) {
        coeffs.insert(first_order(expr.arg(1)), expr.arg(0).clone());
    } else if expr.is_cls(C::Add) {
        for arg in expr.args() {
            if arg.is_cls(C::Mul) {
                for (o, c) in get_coeffs_from_subs_expression(arg).iter() {
                    coeffs.insert(*o, c.clone());
                }
            } else {
                coeffs.insert(first_order(arg), s::one());
            }
        }
    } else {
        raise(
            ErrorKind::AttributeError,
            "'NoneType' object has no attribute 'keys'",
        );
    }
    coeffs
}

/// `_higher_order_to_first_order(eqs, sys_order, t, funcs=funcs, type=type,
/// **kwargs)`: `(new_eqs, new_funcs)`.
fn higher_order_to_first_order(
    eqs: &[Expr],
    sys_order: &PyDict<Expr, i64>,
    t: &Expr,
    funcs: &[Expr],
    type_: &str,
    kwargs: &Type2Options,
) -> (Vec<Expr>, Vec<Expr>) {
    // Standard Cauchy Euler system
    if type_ == "type1" {
        let t_ = &underscored(t);
        let new_funcs: Vec<Expr> = funcs
            .iter()
            .map(|f| new_function(&format!("{}_", func_name(f)), t_))
            .collect();
        let max_order = max_order(sys_order, funcs);
        let mut rep: PyDict<Expr, Expr> = funcs
            .iter()
            .cloned()
            .zip(new_funcs.iter().cloned())
            .collect();
        rep.insert(t.clone(), exp(t_));

        let free_function =
            FunctionClass::Undefined(undefined_function_from_symbol(&dummy(None, &[]), &[], None));
        let free = free_function.call(vec![t_.clone()]);
        let free_log = free_function.call(vec![call(C::Log, vec![t_.clone()])]);
        for o in 1..=max_order {
            let expr = diff_n(&free_log, t_, o) * t_.powi(o);
            let coeff_dict = get_coeffs_from_subs_expression(&expr);
            let sum = (0..=o).fold(s::zero(), |sum, i| {
                let zero = s::zero();
                let c = coeff_dict.get(&i).unwrap_or(&zero);
                sum + diff_n(&free, t_, i) * c
            });
            let expr_to_subs = sum / t.powi(o);
            for (f, nf) in funcs.iter().zip(&new_funcs) {
                rep.insert(diff_n(f, t, o), expr_to_subs.subs(&free, nf));
            }
        }
        let new_eqs: Vec<Expr> = eqs.iter().map(|eq| subs_dict(eq, &rep)).collect();
        let new_sys_order = funcs
            .iter()
            .zip(&new_funcs)
            .map(|(f, nf)| (nf.clone(), order_of(sys_order, f)))
            .collect();
        let new_eqs = first(canonical_odes(&new_eqs, &new_funcs, t_));
        let none = Type2Options::default();
        return higher_order_to_first_order(
            &new_eqs,
            &new_sys_order,
            t_,
            &new_funcs,
            "type0",
            &none,
        );
    }

    // Systems of the form: X(n)(t) = f(t)*A*X + b
    // where X(n)(t) is the nth derivative of the vector of dependent variables
    // with respect to the independent variable and A is a constant matrix.
    if type_ == "type2" {
        let max_order = max_order(sys_order, funcs);
        return higher_order_type2_to_sub_systems(kwargs, funcs, t, max_order);
    }

    let mut eqs = eqs.to_vec();
    let mut new_funcs = Vec::new();
    for prev_func in funcs {
        let name = func_name(prev_func);
        let func = new_function(&format!("{name}_0"), t);
        new_funcs.push(func.clone());
        let mut rep: PyDict<Expr, Expr> = PyDict::new();
        rep.insert(prev_func.clone(), func.clone());
        let mut new_eqs = Vec::new();
        let mut prev_f = func;
        for i in 1..order_of(sys_order, prev_func) {
            let new_func = new_function(&format!("{name}_{i}"), t);
            rep.insert(diff_n(prev_func, t, i), new_func.clone());
            new_funcs.push(new_func.clone());
            // prev_f = subs_dict[prev_func.diff(t, i-1)]
            new_eqs.push(equality(&prev_f.diff(t), &new_func));
            prev_f = new_func;
        }
        eqs = eqs.iter().map(|eq| subs_dict(eq, &rep)).collect();
        eqs.extend(new_eqs);
    }
    (eqs, new_funcs)
}

// ---------------------------------------------------------------------------
// dsolve_system

/// The keyword arguments of `dsolve_system`; `Default` is SymPy's.
pub struct DsolveSystemOptions<'a> {
    pub ics: Option<&'a [(Expr, Expr)]>,
    pub doit: bool,
    pub simplify: bool,
}

impl Default for DsolveSystemOptions<'_> {
    fn default() -> Self {
        DsolveSystemOptions {
            ics: None,
            doit: false,
            simplify: true,
        }
    }
}

/// `_extract_funcs(eqs)` (`ode/ode.py`).
fn extract_funcs(eqs: &[Expr]) -> Vec<Expr> {
    let mut funcs: Vec<Expr> = Vec::new();
    for eq in eqs {
        for d in eq.preorder() {
            if !d.is_cls(C::Derivative) {
                continue;
            }
            let fs = applied_undefs(&d);
            let new = fs.iter().filter(|f| !funcs.contains(f)).count();
            if new > 1 {
                not_ported("_extract_funcs: a Derivative of several functions, in set order");
            }
            for f in fs {
                if !funcs.contains(&f) {
                    funcs.push(f);
                }
            }
        }
    }
    funcs
}

/// `list(list(eq.atoms(Derivative))[0].atoms(Symbol))[0]`: the first items
/// of two sets.
fn independent_symbol(eq: &Expr) -> Expr {
    let mut syms: Vec<Expr> = Vec::new();
    for d in derivatives(eq) {
        for s in atoms(&d, &[Pattern::Tag(Tag::Symbol)]) {
            if !syms.contains(&s) {
                syms.push(s);
            }
        }
    }
    match &syms[..] {
        [] => raise(ErrorKind::IndexError, "list index out of range"),
        [t] => t.clone(),
        _ => not_ported("dsolve_system: guessing t among several symbols, in set order"),
    }
}

/// `dsolve_system(eqs, funcs, t, ics, doit, simplify)`: a list of
/// solutions, each a list of equations.
pub fn dsolve_system(
    eqs: &[Expr],
    funcs: Option<&[Expr]>,
    t: Option<&Expr>,
    options: &DsolveSystemOptions,
) -> Vec<Vec<Expr>> {
    let eqs = preprocess_eqs(eqs);
    let funcs = match funcs {
        Some(f) => f.to_vec(),
        None => extract_funcs(&eqs),
    };
    if funcs.iter().any(|func| func.args().len() != 1) {
        value_error("dsolve_system can solve a system of ODEs with only one independent variable.");
    }
    if eqs.len() != funcs.len() {
        value_error("Number of equations and number of functions do not match");
    }
    let t = match t {
        Some(t) if !t.is_a(Tag::Symbol) => {
            value_error("The independent variable must be of type Symbol")
        }
        Some(t) => t.clone(),
        None if eqs.is_empty() => raise(ErrorKind::IndexError, "list index out of range"),
        None => independent_symbol(&eqs[0]),
    };

    let mut sols = Vec::new();
    for canon_eq in canonical_odes(&eqs, &funcs, &t) {
        let sol = try_solve(|| strong_component_solver(&canon_eq, &funcs, &t));
        sols.push(sol.unwrap_or_else(|| component_solver(&canon_eq, &funcs, &t)));
    }

    let variables = free_symbols(&eqs);
    sols.iter()
        .map(|sol| {
            let sol = select_equations(sol, &funcs, Expr::clone);
            // constant_renumber of a list: as one Tuple
            let system = rsympy_core::containers::tuple(sol);
            let mut sol = constant_renumber(&system, Some(&variables), None)
                .args()
                .to_vec();
            if let Some(ics) = options.ics.filter(|ics| !ics.is_empty()) {
                let constants = difference(free_symbols(&sol), &variables);
                let solved_constants = solve_ics(&sol, &funcs, &constants, ics);
                sol = sol
                    .iter()
                    .map(|s| subs_dict(s, &solved_constants))
                    .collect();
            }
            if options.simplify {
                let constants = difference(free_symbols(&sol), &variables);
                sol = simpsol(&sol, std::slice::from_ref(&t), &constants, options.doit);
            }
            sol
        })
        .collect()
}

// ---------------------------------------------------------------------------
// Python's names

/// The items of a list, tuple or set of SymPy objects.
fn items(o: &Obj, what: &str) -> Vec<Expr> {
    match o {
        Obj::List(l) => l.borrow().iter().map(sympify_expr).collect(),
        Obj::Tuple(t) => t.iter().map(sympify_expr).collect(),
        Obj::Set(t) => t.iter().map(sympify_expr).collect(),
        Obj::Expr(e) if e.is_cls(C::Tuple) => e.args().to_vec(),
        o => not_ported(format!("{what} with a {}", type_name(o))),
    }
}

fn list_obj(v: Vec<Expr>) -> Obj {
    Obj::list(v.into_iter().map(Obj::Expr).collect())
}

fn lists_obj(v: Vec<Vec<Expr>>) -> Obj {
    Obj::list(v.into_iter().map(list_obj).collect())
}

fn dict_obj(v: Vec<(Obj, Obj)>) -> Obj {
    Obj::Dict(Rc::new(RefCell::new(v.into())))
}

/// A dict with string keys, without those that are missing.
fn str_dict(v: Vec<(&str, Option<Obj>)>) -> Obj {
    dict_obj(
        v.into_iter()
            .filter_map(|(k, v)| Some((Obj::str(k), v?)))
            .collect(),
    )
}

fn matrix_obj(m: Option<Matrix>) -> Obj {
    m.map_or(Obj::None, Matrix::into_obj)
}

fn given(o: Option<Obj>) -> Option<Obj> {
    o.filter(|o| !matches!(o, Obj::None))
}

/// An argument that has to be a matrix.
fn matrix_arg(o: Option<Obj>, what: &str) -> Matrix {
    let o = o.expect("required");
    Matrix::from_obj(&o).unwrap_or_else(|| not_ported(format!("{what} with a {}", type_name(&o))))
}

fn optional_matrix(o: Option<Obj>, what: &str) -> Option<Matrix> {
    given(o).map(|o| matrix_arg(Some(o), what))
}

/// `_classify_linear_system`'s dict. `eqs` and `funcs` are the objects it
/// was given.
fn match_obj(m: Classified, eqs: Obj, funcs: Obj) -> Obj {
    let m = match m {
        Classified::Implicit(canon_eqs) => {
            return str_dict(vec![
                ("is_implicit", Some(Obj::Bool(true))),
                ("canon_eqs", Some(lists_obj(canon_eqs))),
            ]);
        }
        Classified::Linear(m) => *m,
    };
    let n = m.eqs.len() as i64;
    let order = m
        .order
        .iter()
        .map(|(f, n)| (Obj::Expr(f.clone()), Obj::Int((*n).into())))
        .collect();
    let yes = |b: bool| b.then_some(Obj::Bool(true));
    let mat = |m: Option<Matrix>| m.map(Matrix::into_obj);
    // `match['rhs'] = b` comes early when b is not zero; otherwise the key
    // only comes with `match.update(system_info)`, after 't_'
    let (rhs, late_rhs) = if m.is_homogeneous {
        (None, mat(m.rhs))
    } else {
        (mat(m.rhs), None)
    };
    str_dict(vec![
        ("no_of_equation", Some(Obj::Int(n.into()))),
        ("eq", Some(eqs)),
        ("func", Some(funcs)),
        ("order", Some(dict_obj(order))),
        ("is_linear", yes(true)),
        ("is_homogeneous", Some(Obj::Bool(m.is_homogeneous))),
        ("is_general", yes(true)),
        ("rhs", rhs),
        ("func_coeff", mat(m.func_coeff)),
        ("is_constant", m.is_constant.map(Obj::Bool)),
        ("type_of_equation", Some(Obj::str(m.type_of_equation))),
        ("A1", mat(m.a1)),
        ("A0", mat(m.a0)),
        ("g(t)", m.g_t.map(Obj::Expr)),
        ("tau", m.tau.map(Obj::Expr)),
        ("J", mat(m.j)),
        ("f(t)", m.f_t.map(Obj::Expr)),
        ("P", mat(m.p)),
        ("is_transformed", yes(m.is_transformed)),
        ("t_", m.t_.map(Obj::Expr)),
        ("rhs", late_rhs),
        (
            "commutative_antiderivative",
            mat(m.commutative_antiderivative),
        ),
        ("is_second_order", yes(m.is_second_order)),
        ("is_higher_order", yes(m.is_higher_order)),
    ])
}

fn info_obj(info: SystemInfo) -> Obj {
    let mut d = vec![
        ("type_of_equation", Some(Obj::str(info.type_of_equation))),
        ("antiderivative", Some(matrix_obj(info.antiderivative))),
    ];
    if let Some(m) = info.type56 {
        d.push(("func_coeff", Some(m.func_coeff.into_obj())));
        d.push(("tau", Some(Obj::Expr(m.tau))));
        d.push(("t_", Some(Obj::Expr(m.t_))));
        d.push(("rhs", Some(matrix_obj(m.rhs))));
    }
    str_dict(d)
}

/// `linodesolve` with Python's checks of its arguments' types.
fn linodesolve_route(args: &mut Args) -> Obj {
    let [a, t, b, anti, type_, doit, tau] =
        args.bind(["A", "t", "b", "B", "type", "doit", "tau"], 2);
    let matrix = |o: &Obj, msg: &str| Matrix::from_obj(o).unwrap_or_else(|| value_error(msg));
    let a = matrix(
        &a.expect("required"),
        "The coefficients of the system of ODEs should be of type Matrix",
    );
    if a.shape().0 != a.shape().1 {
        raise(
            ErrorKind::NonSquareMatrixError,
            "The coefficient matrix must be a square",
        );
    }
    let b = given(b).map(|b| {
        matrix(
            &b,
            "The non-homogeneous terms of the system of ODEs should be of type Matrix",
        )
    });
    let anti = given(anti).map(|anti| {
        matrix(
            &anti,
            "The antiderivative of coefficients of the system of ODEs should be of type Matrix",
        )
    });
    let type_ = match type_ {
        None => "auto".to_string(),
        Some(Obj::Str(t)) => t.to_string(),
        Some(_) => String::new(),
    };
    let sol = linodesolve(
        &a,
        &expr_arg(t, "linodesolve"),
        &LinodesolveOptions {
            b: b.as_ref(),
            anti: anti.as_ref(),
            type_: Some(&type_),
            doit: doit.is_some_and(|d| d.truthy()),
            tau: optional_expr(tau).as_ref(),
        },
    );
    list_obj(sol)
}

/// `dsolve_system` with Python's checks of its arguments' types.
fn dsolve_system_route(args: &mut Args) -> Obj {
    let [eqs, funcs, t, ics, doit, simplify] =
        args.bind(["eqs", "funcs", "t", "ics", "doit", "simplify"], 1);
    let eqs = eqs.expect("required");
    if let Obj::List(l) = &eqs
        && l.borrow().iter().any(|o| matches!(o, Obj::List(_)))
    {
        raise(ErrorKind::SympifyError, "a list as an equation");
    }
    let eqs = match eqs {
        Obj::Expr(e) if !e.is_cls(C::Tuple) => {
            if e.is_a(Tag::Set) || e.is_Matrix() {
                not_ported(format!("dsolve_system with a {}", e.class_name()));
            }
            value_error("List of equations should be passed. The input is not valid.")
        }
        Obj::Int(_) | Obj::Float(_) | Obj::Bool(_) | Obj::None => {
            value_error("List of equations should be passed. The input is not valid.")
        }
        o => items(&o, "dsolve_system"),
    };
    let funcs = match given(funcs) {
        None => None,
        Some(o @ Obj::List(_)) => Some(items(&o, "dsolve_system")),
        Some(_) => value_error("Input to the funcs should be a list of functions."),
    };
    let ics = given(ics).map(|o| match o {
        Obj::Dict(d) => d
            .borrow()
            .iter()
            .map(|(k, v)| (sympify_expr(k), sympify_expr(v)))
            .collect::<Vec<_>>(),
        o => not_ported(format!(
            "dsolve_system with ics that are a {}",
            type_name(&o)
        )),
    });
    let options = DsolveSystemOptions {
        ics: ics.as_deref(),
        doit: doit.is_some_and(|d| d.truthy()),
        simplify: simplify.is_none_or(|d| d.truthy()),
    };
    lists_obj(dsolve_system(
        &eqs,
        funcs.as_deref(),
        optional_expr(t).as_ref(),
        &options,
    ))
}

/// `_dict2graph`'s argument.
fn func_map_arg(o: Option<Obj>) -> FuncMap {
    match o.expect("required") {
        Obj::Dict(d) => d
            .borrow()
            .iter()
            .map(|(f, f2s)| (sympify_expr(f), items(f2s, "_dict2graph")))
            .collect(),
        o => not_ported(format!("_dict2graph with a {}", type_name(&o))),
    }
}

/// `_component_division`, only if the order of its sets does not matter.
fn component_division_route(eqs: &[Expr], funcs: &[Expr]) -> Obj {
    let (mut eqsmap, eqsorig) = eqs2dict(eqs, funcs);
    let division = divide(&eqsmap, &eqsorig);
    for f in eqsmap.keys().cloned().collect::<Vec<_>>() {
        eqsmap.get_mut(&f).expect("a key").reverse();
    }
    if divide(&eqsmap, &eqsorig) != division {
        not_ported("_component_division whose answer depends on the order of a set");
    }
    Obj::list(division.into_iter().map(lists_obj).collect())
}

/// The functions of this module, by the name after `sympy.solvers.ode.systems.`.
pub(crate) fn route(name: &str, mut args: Args) -> Result<Obj, Args> {
    let list = |o: Option<Obj>| items(&o.expect("required"), name);
    Ok(match name {
        "_get_func_order" => {
            let [eqs, funcs] = args.bind(["eqs", "funcs"], 2);
            let order = get_func_order(&list(eqs), &list(funcs));
            let int = |n: &i64| Obj::Int((*n).into());
            dict_obj(
                order
                    .iter()
                    .map(|(f, n)| (Obj::Expr(f.clone()), int(n)))
                    .collect(),
            )
        }
        "_simpsol" => {
            let [soleq] = args.bind(["soleq"], 1);
            Obj::Expr(_simpsol(&expr_arg(soleq, name)))
        }
        "_solsimp" => {
            let [e, t] = args.bind(["e", "t"], 2);
            Obj::Expr(_solsimp(&expr_arg(e, name), &expr_arg(t, name)))
        }
        "simpsol" => {
            let [sol, wrt1, wrt2, doit] = args.bind(["sol", "wrt1", "wrt2", "doit"], 3);
            let doit = doit.is_none_or(|d| d.truthy());
            list_obj(simpsol(&list(sol), &list(wrt1), &list(wrt2), doit))
        }
        "linodesolve_type" => {
            let [a, t, b] = args.bind(["A", "t", "b"], 2);
            let (a, b) = (matrix_arg(a, name), optional_matrix(b, name));
            info_obj(linodesolve_type(&a, &expr_arg(t, name), b.as_ref()))
        }
        "linear_ode_to_matrix" => {
            let [eqs, funcs, t, order] = args.bind(["eqs", "funcs", "t", "order"], 4);
            let order = match order {
                Some(Obj::Int(i)) => i.as_i64(),
                _ => None,
            };
            let Some(order) = order.filter(|o| *o >= 0) else {
                not_ported("linear_ode_to_matrix with this order")
            };
            let (mats, b) =
                linear_ode_to_matrix(&list(eqs), &list(funcs), &expr_arg(t, name), order);
            Obj::tuple(vec![
                Obj::list(mats.into_iter().map(Matrix::into_obj).collect()),
                b.into_obj(),
            ])
        }
        "matrix_exp" => {
            let [a, t] = args.bind(["A", "t"], 2);
            let shapeless = match &a {
                Some(Obj::Expr(e)) => e.is_a(Tag::Expr) && !e.is_Matrix(),
                Some(Obj::Int(_) | Obj::Float(_) | Obj::List(_)) => true,
                _ => false,
            };
            if let Some(a) = a.as_ref().filter(|_| shapeless) {
                raise(
                    ErrorKind::AttributeError,
                    format!("'{}' object has no attribute 'shape'", type_name(a)),
                );
            }
            matrix_exp(&matrix_arg(a, name), &expr_arg(t, name)).into_obj()
        }
        "matrix_exp_jordan_form" => {
            let [a, t] = args.bind(["A", "t"], 2);
            let (p, j) = matrix_exp_jordan_form(&matrix_arg(a, name), &expr_arg(t, name));
            Obj::tuple(vec![p.into_obj(), j.into_obj()])
        }
        "linodesolve" => linodesolve_route(&mut args),
        "canonical_odes" => {
            let [eqs, funcs, t] = args.bind(["eqs", "funcs", "t"], 3);
            lists_obj(canonical_odes(&list(eqs), &list(funcs), &expr_arg(t, name)))
        }
        "_is_commutative_anti_derivative" => {
            let [a, t] = args.bind(["A", "t"], 2);
            let (b, commuting) =
                _is_commutative_anti_derivative(&matrix_arg(a, name), &expr_arg(t, name));
            Obj::tuple(vec![b.into_obj(), Obj::Bool(commuting)])
        }
        "_classify_linear_system" => {
            let [eqs, funcs, t, is_canon] = args.bind(["eqs", "funcs", "t", "is_canon"], 3);
            let is_canon = is_canon.is_some_and(|c| c.truthy());
            let m = _classify_linear_system(
                &list(eqs.clone()),
                &list(funcs.clone()),
                &expr_arg(t, name),
                is_canon,
            );
            m.map_or(Obj::None, |m| {
                match_obj(m, eqs.expect("required"), funcs.expect("required"))
            })
        }
        "_eqs2dict" => {
            let [eqs, funcs] = args.bind(["eqs", "funcs"], 2);
            let (eqsmap, eqsorig) = eqs2dict(&list(eqs), &list(funcs));
            let set = |v: &Vec<Expr>| {
                rsympy_core::parsing::eval::new_set(v.iter().cloned().map(Obj::Expr).collect())
            };
            let eqsmap = eqsmap
                .iter()
                .map(|(f, f2s)| (Obj::Expr(f.clone()), set(f2s)));
            let eqsorig = eqsorig
                .iter()
                .map(|(f, eq)| (Obj::Expr(f.clone()), Obj::Expr(eq.clone())));
            Obj::tuple(vec![
                dict_obj(eqsmap.collect()),
                dict_obj(eqsorig.collect()),
            ])
        }
        "_dict2graph" => {
            let [d] = args.bind(["d"], 1);
            let d = func_map_arg(d);
            if d.iter().any(|(_, f2s)| f2s.len() > 1) {
                not_ported("_dict2graph with the items of a set in a list");
            }
            let (nodes, edges) = dict2graph(&d);
            let edges = edges
                .into_iter()
                .map(|(a, b)| Obj::tuple(vec![Obj::Expr(a), Obj::Expr(b)]))
                .collect();
            Obj::tuple(vec![list_obj(nodes), Obj::list(edges)])
        }
        "_component_division" => {
            let [eqs, funcs, _] = args.bind(["eqs", "funcs", "t"], 3);
            component_division_route(&list(eqs), &list(funcs))
        }
        "dsolve_system" => dsolve_system_route(&mut args),
        _ => return Err(args),
    })
}
