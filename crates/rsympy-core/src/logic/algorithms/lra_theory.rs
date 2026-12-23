//! `sympy.logic.algorithms.lra_theory`: a solver for systems of linear
//! inequalities over the rationals, to be asked by a SAT solver (Dutertre and
//! de Moura, "A Fast Linear-Arithmetic Solver for DPLL(T)").

use std::cmp::Ordering;
use std::collections::HashMap;

use rsympy_num::{Int, Rational};

use super::dpll2::Theory;
use crate::assumptions::cnf::EncodedCNF;
use crate::assumptions::{P, apply, arguments, function, is_applied, is_predicate};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::linear::linear_coeffs;
use crate::logic::boolalg::eq_py_bool;
use crate::numbers::s;
use crate::ops;
use crate::py::PyDict;
use crate::pyhash::{PyHash, PySet};
use crate::relational;
use crate::symbol::dummy;

/// Raises `UnhandledInput`: what the solver cannot decide.
pub(crate) fn unhandled(message: impl Into<String>) -> ! {
    raise(ErrorKind::UnhandledInput, message)
}

/// `assert condition`.
fn check(condition: bool, what: &str) {
    if !condition {
        raise(ErrorKind::AssertionError, what);
    }
}

/// `ALLOWED_PRED`.
pub(crate) fn allowed(p: Option<P>) -> bool {
    matches!(p, Some(P::Eq | P::Gt | P::Lt | P::Le | P::Ge))
}

/// A matrix, as its rows.
pub type Rows = Vec<Vec<Rational>>;

/// A rational number or `float('inf')` with a sign.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Extended {
    NegInf,
    Finite(Rational),
    Inf,
}

/// `LRARational`: a number and a multiple of an infinitesimal.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct LRARational(pub Extended, pub Rational);

impl LRARational {
    fn finite(value: Rational, delta: i64) -> LRARational {
        LRARational(Extended::Finite(value), rational(delta))
    }

    fn value(&self) -> &Rational {
        match &self.0 {
            Extended::Finite(v) => v,
            _ => unreachable!("only bounds are infinite"),
        }
    }

    /// `self + (v - w)*a`.
    fn plus(&self, v: &LRARational, w: &LRARational, a: &Rational) -> LRARational {
        LRARational(
            Extended::Finite(self.value() + &(&(v.value() - w.value()) * a)),
            &self.1 + &(&(&v.1 - &w.1) * a),
        )
    }

    fn zero() -> LRARational {
        LRARational::finite(rational(0), 0)
    }
}

fn rational(n: i64) -> Rational {
    Rational::from_int(Int::from(n))
}

/// `LRAVariable`: a variable with its bounds. Its `col_idx` is its place in
/// `all_var`.
#[derive(Clone, Debug)]
pub struct LRAVariable {
    pub var: Expr,
    pub upper: LRARational,
    pub upper_from_eq: bool,
    pub upper_from_neg: bool,
    pub lower: LRARational,
    pub lower_from_eq: bool,
    pub lower_from_neg: bool,
    pub assign: LRARational,
}

impl LRAVariable {
    pub fn new(var: Expr) -> LRAVariable {
        LRAVariable {
            var,
            upper: LRARational(Extended::Inf, rational(0)),
            upper_from_eq: false,
            upper_from_neg: false,
            lower: LRARational(Extended::NegInf, rational(0)),
            lower_from_eq: false,
            lower_from_neg: false,
            assign: LRARational::zero(),
        }
    }
}

/// `Boundary`: a bound of a variable, or the number it equals.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Boundary {
    /// The variable's column.
    pub var: usize,
    pub bound: Rational,
    /// `None` for an equality.
    pub upper: Option<bool>,
    pub equality: bool,
    pub strict: bool,
}

impl Boundary {
    pub fn new(var: usize, bound: Rational, upper: bool, equality: bool, strict: bool) -> Self {
        Boundary {
            var,
            bound,
            upper: (!equality).then_some(upper),
            equality,
            strict,
        }
    }

    fn negated(&self) -> Boundary {
        Boundary {
            upper: self.upper.map(|u| !u),
            strict: !self.strict,
            ..self.clone()
        }
    }
}

/// A variable as an item of the set `nonbasic`.
#[derive(Clone, PartialEq, Eq)]
struct Nonbasic {
    col: usize,
    hash: i64,
}

impl PyHash for Nonbasic {
    fn py_hash(&self) -> i64 {
        self.hash
    }
}

/// `LRASolver`.
pub struct LRASolver {
    run_checks: bool,
    /// The linear combinations that got a slack variable, with it.
    pub s_subs: PyDict<Expr, Expr>,
    pub enc_to_boundary: PyDict<i64, Boundary>,
    boundary_to_enc: HashMap<Boundary, i64>,
    /// One row for each slack variable; the columns are `all_var`.
    pub a: Rows,
    /// `nonslack + slack`.
    pub all_var: Vec<LRAVariable>,
    /// `len(nonslack)`.
    pub nonslack: usize,
    is_sat: bool,
    result: Option<Vec<i64>>,
}

impl LRASolver {
    pub fn new(
        a: Rows,
        all_var: Vec<LRAVariable>,
        nonslack: usize,
        enc_to_boundary: PyDict<i64, Boundary>,
        s_subs: PyDict<Expr, Expr>,
        testing_mode: bool,
    ) -> LRASolver {
        let boundary_to_enc = enc_to_boundary
            .iter()
            .map(|(enc, b)| (b.clone(), *enc))
            .collect();
        LRASolver {
            run_checks: testing_mode,
            s_subs,
            enc_to_boundary,
            boundary_to_enc,
            a,
            all_var,
            nonslack,
            is_sat: true,
            result: None,
        }
    }

    /// `LRASolver.from_encoded_cnf(encoded_cnf, testing_mode)`: the solver
    /// and a clause of one literal for each proposition that is true or false
    /// whatever its variables are.
    pub fn from_encoded_cnf(
        encoded_cnf: &EncodedCNF,
        testing_mode: bool,
    ) -> (LRASolver, Vec<Vec<i64>>) {
        let mut encoding: PyDict<i64, (Expr, Expr, bool, bool, bool)> = PyDict::new();
        let mut a = Vec::new();
        let mut basic: Vec<Expr> = Vec::new();
        let mut nonbasic: Vec<Expr> = Vec::new();
        let mut s_subs: PyDict<Expr, Expr> = PyDict::new();
        let mut conflicts = Vec::new();

        let mut items: Vec<(&Expr, i64)> =
            encoded_cnf.encoding.iter().map(|(k, v)| (k, *v)).collect();
        if testing_mode {
            // sort to reduce nondeterminism: key=lambda x: str(x)
            items.sort_by_cached_key(|(prop, enc)| format!("({prop}, {enc})"));
        }

        let empty_var = dummy(None, &[]);
        for (prop, enc) in items {
            let mut prop = prop.clone();
            if is_predicate(&prop) {
                prop = apply(&prop, vec![empty_var.clone()]);
            }
            if !is_applied(&prop) {
                if eq_py_bool(&prop, true) {
                    conflicts.push(vec![enc]);
                    continue;
                }
                if eq_py_bool(&prop, false) {
                    conflicts.push(vec![-enc]);
                    continue;
                }
                raise(
                    ErrorKind::ValueError,
                    format!("Unhandled Predicate: {prop}"),
                );
            }

            let fun = P::of(function(&prop));
            check(allowed(fun), "prop.function in ALLOWED_PRED");
            let fun = fun.expect("allowed");
            let [lhs, rhs] = arguments(&prop) else {
                raise(ErrorKind::ValueError, "a relation has two arguments");
            };
            if [lhs, rhs].iter().any(|e| e.is_cls(crate::ClassId::NaN)) {
                raise(ErrorKind::ValueError, format!("{prop} contains nan"));
            }
            if [lhs, rhs].iter().any(|e| e.is_imaginary() == Some(true)) {
                unhandled(format!("{prop} contains an imaginary component"));
            }
            if [lhs, rhs].iter().any(|e| **e == s::infinity()) {
                unhandled(format!("{prop} contains infinity"));
            }

            // simplify variable-less quantities to True / False if possible
            if lhs.free_symbols().is_empty() && rhs.free_symbols().is_empty() {
                // _eval_binrel(prop)
                let res = match fun {
                    P::Lt => ops::lt(lhs, rhs),
                    P::Gt => ops::gt(lhs, rhs),
                    P::Le => ops::le(lhs, rhs),
                    P::Ge => ops::ge(lhs, rhs),
                    _ => relational::equality(lhs, rhs),
                };
                if eq_py_bool(&res, true) {
                    conflicts.push(vec![enc]);
                } else if eq_py_bool(&res, false) {
                    conflicts.push(vec![-enc]);
                } else {
                    unhandled("None could not be simplified");
                }
                continue;
            }

            let mut expr = ops::sub(lhs, rhs);
            if matches!(fun, P::Ge | P::Gt) {
                expr = ops::neg(&expr);
            }
            // expr should be less than (or equal to) 0
            // otherwise prop is False
            let zero = s::zero();
            let bool = match fun {
                P::Le | P::Ge => ops::le(&expr, &zero),
                P::Lt | P::Gt => ops::lt(&expr, &zero),
                _ => relational::equality(&expr, &zero),
            };
            if eq_py_bool(&bool, true) {
                conflicts.push(vec![enc]);
                continue;
            } else if eq_py_bool(&bool, false) {
                conflicts.push(vec![-enc]);
                continue;
            }

            // example: (2x + 3y + 2) --> (2x + 3y), (2)
            let (vars, constant) = sep_const_terms(&expr);
            // examples: (2x) --> (x, 2); (2x + 3y) --> (2x + 3y), (1)
            let (vars, var_coeff) = sep_const_coeff(&vars);
            let constant = ops::div(&constant, &var_coeff);

            // example: (2x + 3y) --> [2x, 3y]
            let terms = if vars.is_Add() {
                vars.args().to_vec()
            } else {
                vec![vars.clone()]
            };
            for term in &terms {
                let (term, _) = sep_const_coeff(term);
                check(!term.free_symbols().is_empty(), "a constant term");
                if !nonbasic.contains(&term) {
                    nonbasic.push(term);
                }
            }

            let var = if terms.len() > 1 {
                match s_subs.get(&vars) {
                    Some(d) => d.clone(),
                    None => {
                        let d = dummy(Some(&format!("s{}", basic.len() + 1)), &[]);
                        basic.push(d.clone());
                        s_subs.insert(vars.clone(), d.clone());
                        a.push(ops::sub(&vars, &d));
                        d
                    }
                }
            } else {
                terms[0].clone()
            };
            check(var_coeff != zero, "var_coeff != 0");

            let equality = fun == P::Eq;
            let upper = !equality && {
                let positive = ops::gt(&var_coeff, &zero);
                if !crate::logic::boolalg::in_true_false(&positive) {
                    not_ported("LRASolver: a coefficient of unknown sign");
                }
                positive.truthy()
            };
            let strict = matches!(fun, P::Gt | P::Lt);
            encoding.insert(enc, (var, ops::neg(&constant), upper, equality, strict));
        }

        let nonslack = nonbasic.len();
        let all: Vec<Expr> = nonbasic.into_iter().chain(basic).collect();
        let mut seen: Vec<Expr> = Vec::new();
        for sym in all.iter().flat_map(|v| v.free_symbols()) {
            if seen.contains(&sym) {
                unhandled("Nonlinearity is not handled");
            }
            seen.push(sym);
        }

        // A, _ = linear_eq_to_matrix(A, nonbasic + basic)
        let number = |e: &Expr| match e.as_rational() {
            Some(r) => r,
            None => unhandled("Non-rational numbers are not handled"),
        };
        let coefficients: Vec<Vec<Expr>> = a
            .iter()
            .map(|eq| match linear_coeffs(eq, &all) {
                Some(mut row) => {
                    row.pop();
                    row
                }
                None => raise(ErrorKind::ValueError, "nonlinear term"),
            })
            .collect();
        let a = coefficients
            .iter()
            .map(|row| row.iter().map(number).collect())
            .collect();
        let encoding = encoding
            .into_iter()
            .map(|(enc, (var, bound, upper, equality, strict))| {
                let col = all.iter().position(|v| *v == var).expect("a variable");
                let bound = number(&bound);
                (enc, Boundary::new(col, bound, upper, equality, strict))
            })
            .collect();
        let all_var = all.into_iter().map(LRAVariable::new).collect();
        let solver = LRASolver::new(a, all_var, nonslack, encoding, s_subs, testing_mode);
        (solver, conflicts)
    }

    /// `reset_bounds()`. (`upper_from_neg` stays, as in SymPy, which resets
    /// `lower_from_neg` twice instead.)
    pub fn reset_bounds(&mut self) {
        self.result = None;
        for var in &mut self.all_var {
            var.lower = LRARational(Extended::NegInf, rational(0));
            var.lower_from_eq = false;
            var.lower_from_neg = false;
            var.upper = LRARational(Extended::Inf, rational(0));
            var.upper_from_eq = false;
            var.assign = LRARational::zero();
        }
    }

    /// `assert_lit(enc_constraint)`: the conflict clause if the literals
    /// asserted so far have no solution.
    pub fn assert_lit(&mut self, enc_constraint: i64) -> Option<Vec<i64>> {
        let boundary = self.enc_to_boundary.get(&enc_constraint.abs())?.clone();
        let negated = enc_constraint < 0;
        if boundary.equality && negated {
            // negated equality is not handled and should only appear in
            // conflict clauses
            return None;
        }
        let sym = boundary.var;
        // (for an equality: None != negated)
        let upper = boundary.upper != Some(negated);
        let delta = match boundary.strict != negated {
            true if upper => -1,
            true => 1,
            false => 0,
        };
        let c = LRARational::finite(boundary.bound, delta);

        let res = if boundary.equality {
            self.assert_lower(sym, &c, true, negated)
                .or_else(|| self.assert_upper(sym, &c, true, negated))
        } else if upper {
            self.assert_upper(sym, &c, false, negated)
        } else {
            self.assert_lower(sym, &c, false, negated)
        };
        self.is_sat = self.is_sat && sym < self.nonslack && res.is_none();
        res
    }

    /// The literal that denies this boundary.
    fn denial(&self, b: &Boundary, neg: bool) -> i64 {
        match self.boundary_to_enc.get(b) {
            Some(enc) if neg => *enc,
            Some(enc) => -enc,
            None => raise(ErrorKind::KeyError, format!("{b:?}")),
        }
    }

    /// The denial of `Boundary.from_upper(var)`.
    fn deny_upper(&self, var: usize) -> i64 {
        let v = &self.all_var[var];
        let b = Boundary::new(
            var,
            v.upper.value().clone(),
            true,
            v.upper_from_eq,
            !v.upper.1.is_zero(),
        );
        self.deny(b, v.upper_from_neg)
    }

    /// The denial of `Boundary.from_lower(var)`.
    fn deny_lower(&self, var: usize) -> i64 {
        let v = &self.all_var[var];
        let b = Boundary::new(
            var,
            v.lower.value().clone(),
            false,
            v.lower_from_eq,
            !v.lower.1.is_zero(),
        );
        self.deny(b, v.lower_from_neg)
    }

    fn deny(&self, b: Boundary, neg: bool) -> i64 {
        self.denial(&if neg { b.negated() } else { b }, neg)
    }

    fn assert_upper(
        &mut self,
        xi: usize,
        ci: &LRARational,
        from_equality: bool,
        from_neg: bool,
    ) -> Option<Vec<i64>> {
        check(self.result.is_none(), "self.result[0] != False");
        let v = &self.all_var[xi];
        if *ci >= v.upper {
            return None;
        }
        if *ci < v.lower {
            check(v.lower.1 >= rational(0), "xi.lower[1] >= 0");
            check(ci.1 <= rational(0), "ci[1] <= 0");
            let lit2 = Boundary::new(
                xi,
                ci.value().clone(),
                true,
                from_equality,
                !ci.1.is_zero(),
            );
            let conflict = vec![self.deny_lower(xi), self.deny(lit2, from_neg)];
            self.result = Some(conflict.clone());
            return Some(conflict);
        }
        let v = &mut self.all_var[xi];
        v.upper = ci.clone();
        v.upper_from_eq = from_equality;
        v.upper_from_neg = from_neg;
        if xi < self.nonslack && v.assign > *ci {
            self.update(xi, ci);
        }
        self.check_rows(&self.a);
        None
    }

    fn assert_lower(
        &mut self,
        xi: usize,
        ci: &LRARational,
        from_equality: bool,
        from_neg: bool,
    ) -> Option<Vec<i64>> {
        check(self.result.is_none(), "self.result[0] != False");
        let v = &self.all_var[xi];
        if *ci <= v.lower {
            return None;
        }
        if *ci > v.upper {
            check(v.upper.1 <= rational(0), "xi.upper[1] <= 0");
            check(ci.1 >= rational(0), "ci[1] >= 0");
            let lit2 = Boundary::new(
                xi,
                ci.value().clone(),
                false,
                from_equality,
                !ci.1.is_zero(),
            );
            let conflict = vec![self.deny_upper(xi), self.deny(lit2, from_neg)];
            self.result = Some(conflict.clone());
            return Some(conflict);
        }
        let v = &mut self.all_var[xi];
        v.lower = ci.clone();
        v.lower_from_eq = from_equality;
        v.lower_from_neg = from_neg;
        if xi < self.nonslack && v.assign < *ci {
            self.update(xi, ci);
        }
        self.check_rows(&self.a);
        None
    }

    /// In testing mode, asserts that the assignment solves `m*x = 0`.
    fn check_rows(&self, m: &Rows) {
        if !self.run_checks {
            return;
        }
        let tolerance = Rational::from_reduced(Int::from(1), Int::from(10_000_000_000i64));
        for row in m {
            let val = row
                .iter()
                .zip(&self.all_var)
                .fold(rational(0), |sum, (c, v)| &sum + &(c * v.assign.value()));
            check(val.abs() < tolerance, "M*X == 0");
        }
    }

    /// `_update(xi, v)`: gives the variable the value `v`, and the slack
    /// variables theirs.
    fn update(&mut self, xi: usize, v: &LRARational) {
        let old = self.all_var[xi].assign.clone();
        for (row, b) in self.a.iter().zip(&mut self.all_var[self.nonslack..]) {
            b.assign = b.assign.plus(v, &old, &row[xi]);
        }
        self.all_var[xi].assign = v.clone();
    }

    /// `check()`: `Ok` if the constraints have a solution, which is then
    /// `assign` of [`LRASolver::all_var`]; or else a minimal conflict clause.
    pub fn check(&mut self) -> Result<(), Vec<i64>> {
        if self.is_sat {
            return Ok(());
        }
        if let Some(conflict) = &self.result {
            return Err(conflict.clone());
        }
        let mut m = self.a.clone();
        // the row of each basic variable
        let mut basic: PyDict<usize, usize> = (0..self.a.len())
            .map(|i| (self.nonslack + i, i))
            .collect();
        let mut nonbasic: PySet<Nonbasic> = (0..self.nonslack).map(|i| self.item(i)).collect();
        loop {
            if self.run_checks {
                self.check_state(&nonbasic, &m);
            }
            let out_of_bounds = |b: &usize| {
                let v = &self.all_var[*b];
                v.assign < v.lower || v.assign > v.upper
            };
            // Bland's rule
            let Some(xi) = basic.keys().copied().filter(out_of_bounds).min() else {
                return Ok(());
            };
            let i = *basic.get(&xi).expect("a basic variable");
            for below in [true, false] {
                let v = &self.all_var[xi];
                let bound = if below { &v.lower } else { &v.upper };
                if v.assign.cmp(bound)
                    != (if below {
                        Ordering::Less
                    } else {
                        Ordering::Greater
                    })
                {
                    continue;
                }
                let bound = bound.clone();
                // Whether raising the variable brings xi towards the bound,
                // for each nonbasic variable that has an effect.
                let raise: Vec<(usize, bool)> = nonbasic
                    .iter()
                    .filter(|nb| !m[i][nb.col].is_zero())
                    .map(|nb| (nb.col, m[i][nb.col].is_negative() != below))
                    .collect();
                let cand: Vec<usize> = raise
                    .iter()
                    .filter(|(col, up)| {
                        let nb = &self.all_var[*col];
                        if *up {
                            nb.assign < nb.upper
                        } else {
                            nb.assign > nb.lower
                        }
                    })
                    .map(|(col, _)| *col)
                    .collect();
                if cand.is_empty() {
                    let up = raise.iter().filter(|(_, up)| *up);
                    let down = raise.iter().filter(|(_, up)| !*up);
                    let mut conflict: Vec<i64> = up.map(|(c, _)| self.deny_upper(*c)).collect();
                    conflict.extend(down.map(|(c, _)| self.deny_lower(*c)));
                    conflict.push(if below {
                        self.deny_lower(xi)
                    } else {
                        self.deny_upper(xi)
                    });
                    return Err(conflict);
                }
                let xj = if below {
                    // min(cand, key=str)
                    let first = cand
                        .iter()
                        .map(|c| (self.all_var[*c].var.to_string(), *c))
                        .reduce(|a, b| if b.0 < a.0 { b } else { a });
                    first.expect("not empty").1
                } else {
                    cand.into_iter().min().expect("not empty")
                };
                self.pivot_and_update(&mut m, &mut basic, &mut nonbasic, xi, xj, &bound);
            }
        }
    }

    fn item(&self, col: usize) -> Nonbasic {
        Nonbasic {
            col,
            hash: self.all_var[col].var.py_hash(),
        }
    }

    /// The assertions of `check()` in testing mode.
    fn check_state(&self, nonbasic: &PySet<Nonbasic>, m: &Rows) {
        for nb in nonbasic.iter() {
            let v = &self.all_var[nb.col];
            check(
                v.lower <= v.assign && v.assign <= v.upper,
                "nonbasic variables must always be within bounds",
            );
        }
        self.check_rows(m);
        for x in &self.all_var {
            check(x.upper.1 <= rational(0), "x.upper[1] <= 0");
            check(x.lower.1 >= rational(0), "x.lower[1] >= 0");
        }
    }

    /// `_pivot_and_update(M, basic, nonbasic, xi, xj, v)`.
    fn pivot_and_update(
        &mut self,
        m: &mut Rows,
        basic: &mut PyDict<usize, usize>,
        nonbasic: &mut PySet<Nonbasic>,
        xi: usize,
        xj: usize,
        v: &LRARational,
    ) {
        let (i, j) = (*basic.get(&xi).expect("a basic variable"), xj);
        check(!m[i][j].is_zero(), "M[i, j] != 0");
        let inverse = m[i][j].recip().expect("not zero");
        // theta = (v - xi.assign)*(1/M[i, j])
        let theta = LRARational::zero().plus(v, &self.all_var[xi].assign, &inverse);
        let zero = LRARational::zero();
        self.all_var[xi].assign = v.clone();
        let assign = &mut self.all_var[xj].assign;
        *assign = assign.plus(&theta, &zero, &rational(1));
        for (xk, k) in basic.iter() {
            if *xk != xi {
                let assign = &mut self.all_var[*xk].assign;
                *assign = assign.plus(&theta, &zero, &m[*k][j]);
            }
        }
        // pivot
        basic.insert(xj, i);
        basic.remove(&xi);
        nonbasic.add(self.item(xi));
        nonbasic.discard(&self.item(xj));
        *m = pivot(m, i, j);
    }
}

impl Theory for LRASolver {
    fn assert_lit(&mut self, lit: i64) -> bool {
        LRASolver::assert_lit(self, lit).is_some()
    }

    fn check(&mut self) -> Option<Vec<i64>> {
        LRASolver::check(self).err()
    }

    fn reset_bounds(&mut self) {
        LRASolver::reset_bounds(self);
    }
}

/// `LRASolver._pivot(M, i, j)`: solves equation `i` for variable `j` and
/// substitutes it in the others.
pub fn pivot(m: &Rows, i: usize, j: usize) -> Rows {
    let mij = &m[i][j];
    if mij.is_zero() {
        raise(
            ErrorKind::ZeroDivisionError,
            "Tried to pivot about zero-valued entry.",
        );
    }
    let pivot_row: Vec<Rational> = m[i].iter().map(|x| (-x).div(mij).expect("not zero")).collect();
    m.iter()
        .enumerate()
        .map(|(row, r)| {
            if row == i {
                return pivot_row.clone();
            }
            r.iter()
                .zip(&pivot_row)
                .map(|(x, p)| x + &(&r[j] * p))
                .collect()
        })
        .collect()
}

/// `_sep_const_coeff(expr)`: `2*x` as `(x, 2)`.
fn sep_const_coeff(expr: &Expr) -> (Expr, Expr) {
    if expr.is_Add() {
        return (expr.clone(), s::one());
    }
    let coeffs = if expr.is_Mul() {
        expr.args()
    } else {
        std::slice::from_ref(expr)
    };
    let (constant, var): (Vec<Expr>, Vec<Expr>) = coeffs
        .iter()
        .cloned()
        .partition(|c| c.free_symbols().is_empty());
    (crate::mul::mul(var), crate::mul::mul(constant))
}

/// `_sep_const_terms(expr)`: `2*x + 3*y + 2` as `(2*x + 3*y, 2)`.
fn sep_const_terms(expr: &Expr) -> (Expr, Expr) {
    let terms = if expr.is_Add() {
        expr.args()
    } else {
        std::slice::from_ref(expr)
    };
    let (constant, var): (Vec<Expr>, Vec<Expr>) = terms
        .iter()
        .cloned()
        .partition(|t| t.free_symbols().is_empty());
    let sum = |v: Vec<Expr>| v.iter().fold(s::zero(), |a, b| ops::add(&a, b));
    (sum(var), sum(constant))
}
