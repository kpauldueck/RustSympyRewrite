//! `sympy.logic.algorithms.lra_theory`: linear real arithmetic for the
//! SAT solver ([`super::dpll2`]), a dual simplex over rational numbers.

use std::collections::HashMap;

use rsympy_num::Rational;

use crate::add::add;
use crate::assumptions::cnf::EncodedCnf;
use crate::assumptions::{apply, arguments, function, is_applied};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::mul::mul;
use crate::numbers::s;
use crate::ops;
use crate::relational as rel;

/// `raise UnhandledInput(message)`.
pub fn unhandled(message: impl Into<String>) -> ! {
    raise(ErrorKind::UnhandledInput, message)
}

/// The predicates the solver takes.
pub const ALLOWED_PRED: [C; 5] = [
    C::EqualityPredicate,
    C::StrictGreaterThanPredicate,
    C::StrictLessThanPredicate,
    C::LessThanPredicate,
    C::GreaterThanPredicate,
];

/// A bound: a rational number or an infinity.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Ext {
    NegInf,
    Fin(Rational),
    PosInf,
}

/// `LRARational(rational, delta)`.
type Pair = (Rational, Rational);
type Bound = (Ext, i32);

fn cmp(a: &Pair, b: &Bound) -> std::cmp::Ordering {
    Ext::Fin(a.0.clone())
        .cmp(&b.0)
        .then_with(|| a.1.cmp(&Rational::from(i64::from(b.1))))
}

fn sub(a: &Pair, b: &Pair) -> Pair {
    (&a.0 - &b.0, &a.1 - &b.1)
}

fn plus(a: &Pair, b: &Pair) -> Pair {
    (&a.0 + &b.0, &a.1 + &b.1)
}

fn times(a: &Pair, k: &Rational) -> Pair {
    (&a.0 * k, &a.1 * k)
}

fn finite(b: &Bound) -> Pair {
    match &b.0 {
        Ext::Fin(r) => (r.clone(), Rational::from(i64::from(b.1))),
        _ => unreachable!("an infinite bound is never violated"),
    }
}

/// `Boundary(var, const, upper, equality, strict)`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct Boundary {
    var: usize,
    bound: Rational,
    upper: Option<bool>,
    equality: bool,
    strict: bool,
}

impl Boundary {
    fn new(var: usize, bound: Rational, upper: bool, equality: bool, strict: bool) -> Boundary {
        Boundary {
            var,
            bound,
            upper: (!equality).then_some(upper),
            equality,
            strict,
        }
    }

    fn negated(&self) -> Boundary {
        Boundary::new(
            self.var,
            self.bound.clone(),
            !self.upper.unwrap_or(false),
            self.equality,
            !self.strict,
        )
    }
}

/// `LRAVariable`; its place in the list is its column.
#[derive(Clone, Debug)]
struct Variable {
    upper: Bound,
    upper_from_eq: bool,
    upper_from_neg: bool,
    lower: Bound,
    lower_from_eq: bool,
    lower_from_neg: bool,
    assign: Pair,
}

impl Variable {
    fn new() -> Variable {
        Variable {
            upper: (Ext::PosInf, 0),
            upper_from_eq: false,
            upper_from_neg: false,
            lower: (Ext::NegInf, 0),
            lower_from_eq: false,
            lower_from_neg: false,
            assign: (Rational::from(0), Rational::from(0)),
        }
    }
}

/// `LRASolver`.
pub struct LraSolver {
    /// The rows of the tableau, one for each slack variable.
    a: Vec<Vec<Rational>>,
    /// The nonslack variables, then the slack variables.
    vars: Vec<Variable>,
    nonslack: usize,
    enc_to_boundary: HashMap<i32, Boundary>,
    boundary_to_enc: HashMap<Boundary, i32>,
    /// `str` of the variables, which picks a pivot.
    names: Vec<String>,
    is_sat: bool,
    result: Option<Vec<i32>>,
}

/// `_sep_const_coeff(expr)`: the part with symbols and the constant factor.
pub fn sep_const_coeff(e: &Expr) -> (Expr, Expr) {
    if e.is_Add() {
        return (e.clone(), s::one());
    }
    let coeffs = if e.is_Mul() {
        e.args().to_vec()
    } else {
        vec![e.clone()]
    };
    let (konst, var): (Vec<Expr>, Vec<Expr>) = coeffs
        .into_iter()
        .partition(|c| c.free_symbols().is_empty());
    (mul(var), mul(konst))
}

/// `_list_terms(expr)`.
fn list_terms(e: &Expr) -> Vec<Expr> {
    if e.is_Add() {
        e.args().to_vec()
    } else {
        vec![e.clone()]
    }
}

/// `_sep_const_terms(expr)`.
pub fn sep_const_terms(e: &Expr) -> (Expr, Expr) {
    let (konst, var): (Vec<Expr>, Vec<Expr>) = list_terms(e)
        .into_iter()
        .partition(|t| t.free_symbols().is_empty());
    let sum = |v: Vec<Expr>| v.iter().fold(s::zero(), |a, b| ops::add(&a, b));
    (sum(var), sum(konst))
}

/// What a proposition without unknowns evaluates to.
fn known(e: &Expr) -> Option<bool> {
    match e.cls() {
        C::BooleanTrue => Some(true),
        C::BooleanFalse => Some(false),
        _ => None,
    }
}

/// `linear_eq_to_matrix([expr], symbols)` of a sum: its coefficients.
fn row(expr: &Expr, symbols: &[Expr]) -> Vec<Expr> {
    /// `_lin_eq2dict(a, symset)`, the dictionary.
    fn terms(a: &Expr, symbols: &[Expr]) -> Vec<(usize, Expr)> {
        if let Some(i) = symbols.iter().position(|x| x == a) {
            return vec![(i, s::one())];
        }
        if a.is_Add() {
            let mut out: Vec<(usize, Vec<Expr>)> = Vec::new();
            for (i, c) in a.args().iter().flat_map(|ai| terms(ai, symbols)) {
                match out.iter_mut().find(|(j, _)| *j == i) {
                    Some((_, v)) => v.push(c),
                    None => out.push((i, vec![c])),
                }
            }
            return out.into_iter().map(|(i, v)| (i, add(v))).collect();
        }
        if a.is_Mul() {
            let mut found: Option<Vec<(usize, Expr)>> = None;
            let mut coeff = Vec::new();
            for ai in a.args() {
                let t = terms(ai, symbols);
                if t.is_empty() {
                    coeff.push(ai.clone());
                } else if found.replace(t).is_some() {
                    raise(ErrorKind::ValueError, format!("nonlinear cross-term: {a}"));
                }
            }
            let coeff = mul(coeff);
            return found
                .unwrap_or_default()
                .into_iter()
                .map(|(i, c)| (i, ops::mul(&coeff, &c)))
                .collect();
        }
        if crate::basic::has_xfree(a, symbols) {
            raise(ErrorKind::ValueError, format!("nonlinear term: {a}"));
        }
        Vec::new()
    }
    let mut out = vec![s::zero(); symbols.len()];
    for (i, c) in terms(expr, symbols) {
        out[i] = c;
    }
    out
}

/// The number of a proposition, its variable (an index in `basic` if the
/// second item is set, else in `nonbasic`), constant, upper, and strict.
type Encoded = (i32, (usize, bool), Expr, Option<Expr>, bool);

/// The `Boundary` that a proposition is.
pub struct Encoding {
    pub enc: i32,
    /// The index of its variable, nonbasic ones first.
    pub var: usize,
    pub bound: Expr,
    /// Unset for an equality.
    pub upper: Option<Expr>,
    pub strict: bool,
}

/// What `LRASolver.from_encoded_cnf` gives the solver.
pub struct Tableau {
    pub nonbasic: Vec<Expr>,
    pub basic: Vec<Expr>,
    /// `s_subs`: each sum and which of `basic` stands for it.
    pub s_subs: Vec<(Expr, usize)>,
    pub rows: Vec<Vec<Expr>>,
    pub encoding: Vec<Encoding>,
    /// The clauses that say which propositions are constant.
    pub conflicts: Vec<Vec<i32>>,
}

impl Tableau {
    /// Reads the propositions; `testing` takes them in the order of their
    /// text.
    pub fn new(cnf: &EncodedCnf, testing: bool) -> Tableau {
        let mut props: Vec<&Expr> = cnf.symbols.iter().collect();
        if testing {
            props.sort_by_cached_key(|p| format!("({p}, {})", cnf.encoding[*p]));
        }
        let mut encoding: Vec<Encoded> = Vec::new();
        let mut a: Vec<Expr> = Vec::new();
        let mut basic: Vec<Expr> = Vec::new();
        let mut s_subs: Vec<(Expr, usize)> = Vec::new();
        let mut nonbasic: Vec<Expr> = Vec::new();
        let mut index: HashMap<Expr, usize> = HashMap::new();
        let empty_var = crate::symbol::dummy(None, &[]);
        let mut conflicts: Vec<Vec<i32>> = Vec::new();
        for prop in props {
            let enc = cnf.encoding[prop];
            let mut conflict = |b: bool| conflicts.push(vec![if b { enc } else { -enc }]);
            let mut prop = prop.clone();
            if prop.is_a(Tag::Predicate) {
                prop = apply(&prop, vec![empty_var.clone()]);
            }
            if !is_applied(&prop) {
                match known(&prop) {
                    Some(b) => conflict(b),
                    None => raise(
                        ErrorKind::ValueError,
                        format!("Unhandled Predicate: {prop}"),
                    ),
                }
                continue;
            }
            let p = function(&prop).cls();
            if !ALLOWED_PRED.contains(&p) {
                raise(ErrorKind::AssertionError, "");
            }
            let [lhs, rhs] = [&arguments(&prop)[0], &arguments(&prop)[1]];
            if lhs.is_cls(C::NaN) || rhs.is_cls(C::NaN) {
                raise(ErrorKind::ValueError, format!("{prop} contains nan"));
            }
            if lhs.is_imaginary() == Some(true) || rhs.is_imaginary() == Some(true) {
                unhandled(format!("{prop} contains an imaginary component"));
            }
            if lhs.is_cls(C::Infinity) || rhs.is_cls(C::Infinity) {
                unhandled(format!("{prop} contains infinity"));
            }
            // _eval_binrel(prop)
            if lhs.free_symbols().is_empty() && rhs.free_symbols().is_empty() {
                let res = match p {
                    C::StrictLessThanPredicate => rel::lt(lhs, rhs),
                    C::StrictGreaterThanPredicate => rel::gt(lhs, rhs),
                    C::LessThanPredicate => rel::le(lhs, rhs),
                    C::GreaterThanPredicate => rel::ge(lhs, rhs),
                    _ => rel::equality(lhs, rhs),
                };
                match known(&res) {
                    Some(b) => conflict(b),
                    None => unhandled("None could not be simplified"),
                }
                continue;
            }
            let mut expr = ops::sub(lhs, rhs);
            if matches!(p, C::GreaterThanPredicate | C::StrictGreaterThanPredicate) {
                expr = ops::neg(&expr);
            }
            let holds = match p {
                C::LessThanPredicate | C::GreaterThanPredicate => rel::le(&expr, &s::zero()),
                C::EqualityPredicate => rel::equality(&expr, &s::zero()),
                _ => rel::lt(&expr, &s::zero()),
            };
            if let Some(b) = known(&holds) {
                conflict(b);
                continue;
            }
            // coeff_1*x_1 + ... + coeff_n*x_n + const
            let (vars, konst) = sep_const_terms(&expr);
            let (vars, var_coeff) = sep_const_coeff(&vars);
            let konst = ops::div(&konst, &var_coeff);
            let terms = list_terms(&vars);
            for term in &terms {
                let (term, _) = sep_const_coeff(term);
                if term.free_symbols().is_empty() {
                    raise(ErrorKind::AssertionError, "");
                }
                index.entry(term.clone()).or_insert_with(|| {
                    nonbasic.push(term);
                    nonbasic.len() - 1
                });
            }
            let var = if terms.len() > 1 {
                let known = s_subs.iter().find(|(e, _)| *e == vars).map(|(_, i)| *i);
                let i = known.unwrap_or_else(|| {
                    let d = crate::symbol::dummy(Some(&format!("s{}", basic.len() + 1)), &[]);
                    a.push(ops::sub(&vars, &d));
                    basic.push(d);
                    s_subs.push((vars.clone(), basic.len() - 1));
                    basic.len() - 1
                });
                (i, true)
            } else {
                match index.get(&terms[0]) {
                    Some(i) => (*i, false),
                    None => raise(ErrorKind::KeyError, terms[0].to_string()),
                }
            };
            if var_coeff.is_cls(C::Zero) {
                raise(ErrorKind::AssertionError, "");
            }
            let equality = p == C::EqualityPredicate;
            let upper = (!equality).then(|| rel::gt(&var_coeff, &s::zero()));
            let strict = matches!(
                p,
                C::StrictGreaterThanPredicate | C::StrictLessThanPredicate
            );
            encoding.push((enc, var, ops::neg(&konst), upper, strict));
        }
        let mut all: Vec<Expr> = nonbasic.clone();
        all.extend(basic.iter().cloned());
        let fs: Vec<Vec<Expr>> = all.iter().map(Expr::free_symbols).collect();
        let count: usize = fs.iter().map(Vec::len).sum();
        let distinct: std::collections::HashSet<&Expr> = fs.iter().flatten().collect();
        if distinct.len() < count {
            unhandled("Nonlinearity is not handled");
        }
        let rows = a.iter().map(|e| row(e, &all)).collect();
        let encoding = (encoding.into_iter())
            .map(|(enc, (i, is_basic), bound, upper, strict)| Encoding {
                enc,
                var: if is_basic { nonbasic.len() + i } else { i },
                bound,
                upper,
                strict,
            })
            .collect();
        Tableau {
            nonbasic,
            basic,
            s_subs,
            rows,
            encoding,
            conflicts,
        }
    }
}

impl LraSolver {
    /// `LRASolver.from_encoded_cnf(encoded_cnf)`: the solver, and the
    /// clauses that say which propositions are constant.
    pub fn from_encoded_cnf(cnf: &EncodedCnf) -> (LraSolver, Vec<Vec<i32>>) {
        let t = Tableau::new(cnf, false);
        let number = |e: &Expr| {
            e.as_rational()
                .unwrap_or_else(|| unhandled("Non-rational numbers are not handled"))
        };
        let a: Vec<Vec<Rational>> = (t.rows.iter())
            .map(|r| r.iter().map(number).collect())
            .collect();
        let mut enc_to_boundary = HashMap::new();
        let mut boundary_to_enc = HashMap::new();
        for e in t.encoding {
            let bound = number(&e.bound);
            let equality = e.upper.is_none();
            let upper = e.upper.is_some_and(|u| {
                known(&u).unwrap_or_else(|| not_ported("LRASolver: a symbolic coefficient"))
            });
            let b = Boundary::new(e.var, bound, upper, equality, e.strict);
            enc_to_boundary.insert(e.enc, b.clone());
            boundary_to_enc.insert(b, e.enc);
        }
        let all: Vec<&Expr> = t.nonbasic.iter().chain(&t.basic).collect();
        let solver = LraSolver {
            a,
            vars: vec![Variable::new(); all.len()],
            nonslack: t.nonbasic.len(),
            enc_to_boundary,
            boundary_to_enc,
            names: all.iter().map(|v| v.to_string()).collect(),
            is_sat: true,
            result: None,
        };
        (solver, t.conflicts)
    }

    /// `self.reset_bounds()`.
    pub fn reset_bounds(&mut self) {
        self.result = None;
        for v in &mut self.vars {
            // (SymPy resets lower_from_neg twice and upper_from_neg never)
            *v = Variable {
                upper_from_neg: v.upper_from_neg,
                ..Variable::new()
            };
        }
    }

    /// `self.assert_lit(enc_constraint)`: the conflict it leads to.
    pub fn assert_lit(&mut self, enc: i32) -> Option<Vec<i32>> {
        let b = self.enc_to_boundary.get(&enc.abs())?.clone();
        let negated = enc < 0;
        if b.equality && negated {
            return None; // negated equality is not handled and should only appear in conflict clauses
        }
        let upper = b.upper != Some(negated);
        let delta = if b.strict == negated {
            0
        } else if upper {
            -1
        } else {
            1
        };
        let c = (b.bound.clone(), delta);
        let res = if b.equality {
            self.assert_bound(b.var, &c, false, true, negated)
                .or_else(|| self.assert_bound(b.var, &c, true, true, negated))
        } else {
            self.assert_bound(b.var, &c, upper, false, negated)
        };
        self.is_sat = self.is_sat && b.var < self.nonslack && res.is_none();
        res
    }

    fn encoded(&self, b: &Boundary) -> i32 {
        match self.boundary_to_enc.get(b) {
            Some(e) => *e,
            None => raise(ErrorKind::KeyError, "Boundary"),
        }
    }

    /// `Boundary.from_upper(var)` or `Boundary.from_lower(var)`, as the
    /// literal that contradicts it.
    fn against(&self, var: usize, upper: bool) -> i32 {
        let v = &self.vars[var];
        let (bound, from_eq, from_neg) = if upper {
            (&v.upper, v.upper_from_eq, v.upper_from_neg)
        } else {
            (&v.lower, v.lower_from_eq, v.lower_from_neg)
        };
        let Ext::Fin(r) = &bound.0 else {
            raise(ErrorKind::KeyError, "Boundary")
        };
        let b = Boundary::new(var, r.clone(), upper, from_eq, bound.1 != 0);
        if from_neg {
            self.encoded(&b.negated())
        } else {
            -self.encoded(&b)
        }
    }

    /// `self._assert_upper(xi, ci, ...)` or `self._assert_lower`.
    fn assert_bound(
        &mut self,
        xi: usize,
        ci: &(Rational, i32),
        upper: bool,
        from_equality: bool,
        from_neg: bool,
    ) -> Option<Vec<i32>> {
        if self.result.is_some() {
            raise(ErrorKind::AssertionError, "");
        }
        let c: Bound = (Ext::Fin(ci.0.clone()), ci.1);
        let v = &self.vars[xi];
        let (weaker, clash) = if upper {
            (c >= v.upper, c < v.lower)
        } else {
            (c <= v.lower, c > v.upper)
        };
        if weaker {
            return None;
        }
        if clash {
            let lit1 = self.against(xi, !upper);
            let b = Boundary::new(xi, ci.0.clone(), upper, from_equality, ci.1 != 0);
            let lit2 = if from_neg {
                self.encoded(&b.negated())
            } else {
                -self.encoded(&b)
            };
            self.result = Some(vec![lit1, lit2]);
            return self.result.clone();
        }
        let v = &mut self.vars[xi];
        let moves = if upper {
            v.upper = c.clone();
            v.upper_from_eq = from_equality;
            v.upper_from_neg = from_neg;
            cmp(&v.assign, &c).is_gt()
        } else {
            v.lower = c.clone();
            v.lower_from_eq = from_equality;
            v.lower_from_neg = from_neg;
            cmp(&v.assign, &c).is_lt()
        };
        if xi < self.nonslack && moves {
            self.update(xi, finite(&c));
        }
        None
    }

    /// `self._update(xi, v)`.
    fn update(&mut self, xi: usize, v: Pair) {
        let d = sub(&v, &self.vars[xi].assign);
        for (j, row) in self.a.iter().enumerate() {
            let b = &mut self.vars[self.nonslack + j];
            b.assign = plus(&b.assign, &times(&d, &row[xi]));
        }
        self.vars[xi].assign = v;
    }

    /// `self.check()`: `Err` with the conflict when the bounds can't all
    /// hold.
    pub fn check(&mut self) -> Result<(), Vec<i32>> {
        if self.is_sat {
            return Ok(());
        }
        if let Some(r) = &self.result {
            return Err(r.clone());
        }
        let mut m = self.a.clone();
        let n = self.nonslack;
        // the row of each basic variable
        let mut basic: HashMap<usize, usize> = (0..m.len()).map(|i| (n + i, i)).collect();
        let mut nonbasic: Vec<usize> = (0..n).collect();
        let zero = Rational::from(0);
        loop {
            let violated =
                |v: &Variable| cmp(&v.assign, &v.lower).is_lt() || cmp(&v.assign, &v.upper).is_gt();
            let Some(xi) = basic
                .keys()
                .copied()
                .filter(|b| violated(&self.vars[*b]))
                .min()
            else {
                return Ok(());
            };
            let i = basic[&xi];
            for below in [true, false] {
                let x = &self.vars[xi];
                let bound = if below { &x.lower } else { &x.upper };
                let order = cmp(&x.assign, bound);
                if !(if below { order.is_lt() } else { order.is_gt() }) {
                    continue;
                }
                // the variables that can move xi towards its bound
                let up = |nb: &usize| {
                    if below {
                        m[i][*nb] > zero
                    } else {
                        m[i][*nb] < zero
                    }
                };
                let down = |nb: &usize| m[i][*nb] != zero && !up(nb);
                let cand: Vec<usize> = nonbasic
                    .iter()
                    .copied()
                    .filter(|nb| {
                        let v = &self.vars[*nb];
                        up(nb) && cmp(&v.assign, &v.upper).is_lt()
                            || down(nb) && cmp(&v.assign, &v.lower).is_gt()
                    })
                    .collect();
                if cand.is_empty() {
                    let mut conflict: Vec<i32> = Vec::new();
                    conflict.extend(
                        nonbasic
                            .iter()
                            .filter(|nb| up(nb))
                            .map(|nb| self.against(*nb, true)),
                    );
                    conflict.extend(
                        nonbasic
                            .iter()
                            .filter(|nb| down(nb))
                            .map(|nb| self.against(*nb, false)),
                    );
                    conflict.push(self.against(xi, !below));
                    return Err(conflict);
                }
                let xj = if below {
                    // min(cand, key=str)
                    *cand
                        .iter()
                        .min_by_key(|v| &self.names[**v])
                        .expect("a candidate")
                } else {
                    *cand.iter().min().expect("a candidate")
                };
                let v = finite(bound);
                m = self.pivot_and_update(m, &mut basic, &mut nonbasic, xi, xj, v);
                break;
            }
        }
    }

    /// `self._pivot_and_update(M, basic, nonbasic, xi, xj, v)`.
    fn pivot_and_update(
        &mut self,
        m: Vec<Vec<Rational>>,
        basic: &mut HashMap<usize, usize>,
        nonbasic: &mut Vec<usize>,
        xi: usize,
        xj: usize,
        v: Pair,
    ) -> Vec<Vec<Rational>> {
        let i = basic[&xi];
        let inverse = m[i][xj].recip().expect("a nonzero entry");
        let theta = times(&sub(&v, &self.vars[xi].assign), &inverse);
        self.vars[xi].assign = v;
        self.vars[xj].assign = plus(&self.vars[xj].assign, &theta);
        for (xk, k) in basic.iter() {
            if *xk != xi {
                let a = plus(&self.vars[*xk].assign, &times(&theta, &m[*k][xj]));
                self.vars[*xk].assign = a;
            }
        }
        // pivot
        basic.remove(&xi);
        basic.insert(xj, i);
        nonbasic.push(xi);
        nonbasic.retain(|x| *x != xj);
        pivot(&m, i, xj)
    }
}

/// `LRASolver._pivot(M, i, j)`.
pub fn pivot(m: &[Vec<Rational>], i: usize, j: usize) -> Vec<Vec<Rational>> {
    let Ok(inverse) = m[i][j].recip() else {
        raise(
            ErrorKind::ZeroDivisionError,
            "Tried to pivot about zero-valued entry.",
        )
    };
    let mut a = m.to_vec();
    let row: Vec<Rational> = m[i].iter().map(|x| -(x * &inverse)).collect();
    for (r, line) in a.iter_mut().enumerate() {
        if r != i {
            let k = line[j].clone();
            for (x, y) in line.iter_mut().zip(&row) {
                *x = &*x + &(&k * y);
            }
        }
    }
    a[i] = row;
    a
}
