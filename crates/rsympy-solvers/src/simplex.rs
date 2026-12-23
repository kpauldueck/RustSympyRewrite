//! `sympy.solvers.simplex`: linear programming by the two-phase simplex
//! method. The matrices are the small tables of [`crate::table`].

use std::cell::RefCell;
use std::rc::Rc;

use rsympy_core::basic::{Pattern, has};
use rsympy_core::compare::ordered;
use rsympy_core::error::{ErrorKind, not_ported, raise};
use rsympy_core::expr::Expr;
use rsympy_core::exprtools::factor_terms;
use rsympy_core::functions::sign;
use rsympy_core::linear::linear_coeffs;
use rsympy_core::logic::boolalg::eq_py_bool;
use rsympy_core::numbers::py_eq;
use rsympy_core::parsing::Obj;
use rsympy_core::parsing::dispatch::iterate;
use rsympy_core::parsing::eval::{Args, py_eq as obj_eq, sympify_expr, type_error, type_name};
use rsympy_core::py::PyDict;
use rsympy_core::relational::{equality, greater_than, gts, less_than, lhs, lts, raw_rel, rhs};
use rsympy_core::symbol::{dummy, symbol};
use rsympy_core::{ClassId as C, ops, s, sets};

use crate::table::Matrix;

/// A value of an optimum: the Python int 0 that `_simplex` puts in for a
/// variable outside the basis, or an expression.
#[derive(Clone, Debug)]
pub enum Value {
    Zero,
    Expr(Expr),
}

impl Value {
    pub fn to_expr(&self) -> Expr {
        match self {
            Value::Zero => s::zero(),
            Value::Expr(e) => e.clone(),
        }
    }

    fn to_obj(&self) -> Obj {
        match self {
            Value::Zero => Obj::Int(0.into()),
            Value::Expr(e) => Obj::Expr(e.clone()),
        }
    }
}

/// `min` or `max`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MinMax {
    Min,
    Max,
}

fn is_zero(e: &Expr) -> bool {
    py_eq(e, &s::zero())
}

/// `bool(e < 0)`
fn negative(e: &Expr) -> bool {
    ops::lt(e, &s::zero()).truthy()
}

/// `bool(e > 0)`
fn positive(e: &Expr) -> bool {
    ops::gt(e, &s::zero()).truthy()
}

/// `bool(e >= 0)`
fn nonnegative(e: &Expr) -> bool {
    ops::ge(e, &s::zero()).truthy()
}

fn infeasible(msg: &str) -> ! {
    raise(ErrorKind::InfeasibleLPError, msg)
}

/// `_pivot(M, i, j)`
pub(crate) fn pivot(m: &Matrix, i: usize, j: usize) -> Matrix {
    let mi = m.slice(i..i + 1, 0..m.cols);
    let mj = m.slice(0..m.rows, j..j + 1);
    let mij = m.get(i, j);
    if is_zero(mij) {
        raise(
            ErrorKind::ZeroDivisionError,
            "Tried to pivot about zero-valued entry.",
        );
    }
    let mut a = m.sub(&mj.mul(&mi.div(mij)));
    let row = mi.div(mij);
    for k in 0..m.cols {
        a.set(i, k, row.get(0, k).clone());
    }
    let col = mj.neg().div(mij);
    for k in 0..m.rows {
        a.set(k, j, col.get(k, 0).clone());
    }
    a.set(i, j, ops::div(&s::one(), mij));
    a
}

/// A variable: `(False, j)` for `x_j`, `(True, i)` for `y_i`.
type Var = (bool, usize);

/// `_choose_pivot_row(A, B, candidate_rows, pivot_col, Y)`
fn choose_pivot_row(
    a: &Matrix,
    b: &Matrix,
    candidate_rows: &[usize],
    pivot_col: usize,
    y: &[Var],
) -> usize {
    // Choose row with smallest ratio
    // If there are ties, pick using Bland's rule
    let key = |i: usize| (ops::div(&b.flat()[i], a.get(i, pivot_col)), y[i]);
    let mut rows = candidate_rows.iter().copied();
    let mut best = rows.next().expect("candidate rows");
    let mut best_key = key(best);
    for i in rows {
        let k = key(i);
        let less = if py_eq(&k.0, &best_key.0) {
            k.1 < best_key.1
        } else {
            ops::lt(&k.0, &best_key.0).truthy()
        };
        if less {
            (best, best_key) = (i, k);
        }
    }
    best
}

/// `_simplex(A, B, C, D, dual)`: the optimum, and the points of the primal
/// and of the dual.
pub(crate) fn simplex(
    a: &Matrix,
    b: &Matrix,
    c: &Matrix,
    d: Option<&Matrix>,
    dual: bool,
) -> (Expr, Vec<Value>, Vec<Value>) {
    let zero = Matrix::column(vec![s::zero()]);
    let d = d.filter(|d| d.truthy()).unwrap_or(&zero);
    if dual {
        let (o, d, p) = simplex(&a.T().neg(), &c.T(), &b.T(), Some(&d.neg()), false);
        return (ops::neg(&o), d, p);
    }

    let mut m = if a.truthy() && b.truthy() {
        Matrix::blocks(&[&[a, b], &[c, d]])
    } else {
        if a.truthy() || b.truthy() {
            raise(ErrorKind::ValueError, "must give A and B");
        }
        // no constraints given
        Matrix::blocks(&[&[c, d]])
    };
    let n = m.cols - 1;
    let m_ = m.rows - 1;

    if !m.flat().iter().all(|i| i.is_Float() || i.is_Rational()) {
        // with literal Float and Rational we are guaranteed the
        // ability of determining whether an expression is 0 or not
        raise(
            ErrorKind::TypeError,
            "Only rationals and floats are allowed.",
        );
    }

    // x variables have priority over y variables during Bland's rule
    // since False < True
    let mut x: Vec<Var> = (0..n).map(|j| (false, j)).collect();
    let mut y: Vec<Var> = (0..m_).map(|i| (true, i)).collect();

    // Phase 1: find a feasible solution or determine none exist

    // keep track of last pivot row and column
    let mut last: Option<(usize, usize)> = None;

    loop {
        let b = m.slice(0..m_, n..n + 1);
        let a = m.slice(0..m_, 0..n);
        // Find k: first row with a negative rightmost entry
        // (`all(B[i] >= 0)`, else the first `B[k] < 0`; these are numbers)
        if b.flat().iter().all(nonnegative) {
            // We have found a feasible solution
            break;
        }
        let k = b
            .flat()
            .iter()
            .position(negative)
            .unwrap_or_else(|| not_ported("_simplex: an entry neither >= 0 nor < 0"));

        // Choose pivot column, c
        let piv_cols = (0..a.cols).filter(|j| negative(a.get(k, *j)));
        // Bland's rule
        let Some((_, c)) = piv_cols.map(|i| (x[i], i)).min() else {
            infeasible("The constraint set is empty!");
        };

        // Choose pivot row, r
        let mut piv_rows: Vec<usize> = (0..a.rows)
            .filter(|i| positive(a.get(*i, c)) && positive(&b.flat()[*i]))
            .collect();
        piv_rows.push(k);
        let r = choose_pivot_row(&a, &b, &piv_rows, c, &y);

        // check for oscillation: the output is checked before exit
        if last == Some((r, c)) {
            break;
        }
        last = Some((r, c));

        m = pivot(&m, r, c);
        std::mem::swap(&mut x[c], &mut y[r]);
    }

    // Phase 2: from a feasible solution, pivot to optimal
    loop {
        let b = m.slice(0..m_, n..n + 1);
        let a = m.slice(0..m_, 0..n);
        let c_ = m.slice(m_..m_ + 1, 0..n);

        // Choose a pivot column, c (Bland's rule)
        let piv_cols = (0..n).filter(|j| negative(&c_.flat()[*j]));
        let Some((_, c)) = piv_cols.map(|i| (x[i], i)).min() else {
            break;
        };

        // Choose a pivot row, r
        let piv_rows: Vec<usize> = (0..m_).filter(|i| positive(a.get(*i, c))).collect();
        if piv_rows.is_empty() {
            raise(
                ErrorKind::UnboundedLPError,
                "Objective function can assume arbitrarily large values!",
            );
        }
        let r = choose_pivot_row(&a, &b, &piv_rows, c, &y);

        m = pivot(&m, r, c);
        std::mem::swap(&mut x[c], &mut y[r]);
    }

    // (each variable is in X or in Y, so every entry gets its value)
    let mut argmax = vec![Value::Zero; n];
    let mut argmin_dual = vec![Value::Zero; m_];
    for (i, &(v, k)) in x.iter().enumerate() {
        if v {
            argmin_dual[k] = Value::Expr(m.get(m_, i).clone());
        }
    }
    for (i, &(v, k)) in y.iter().enumerate() {
        if !v {
            argmax[k] = Value::Expr(m.get(i, n).clone());
        }
    }

    let valid = |i: &Value| match i {
        Value::Zero => true,
        Value::Expr(e) => nonnegative(e),
    };
    if last.is_some() && !argmax.iter().chain(&argmin_dual).all(valid) {
        infeasible(
            "Oscillating system led to invalid solution. If you believe there was a valid \
             solution, please report this as a bug.",
        );
    }
    (ops::neg(m.get(m_, n)), argmax, argmin_dual)
}

// routines that use _simplex or support those that do

/// `_abcd(M)`: the parts of `M`.
pub(crate) fn abcd(m: &Matrix) -> [Matrix; 4] {
    // (`M[:-1, ...]` of an empty M is empty, `M[:-1, -1]` an IndexError)
    if m.rows == 0 || m.cols == 0 {
        raise(ErrorKind::IndexError, "Index out of range: a[-1]");
    }
    let (r, c) = (m.rows - 1, m.cols - 1);
    [
        m.slice(0..r, 0..c),
        m.slice(0..r, c..c + 1),
        m.slice(r..r + 1, 0..c),
        m.slice(r..r + 1, c..c + 1),
    ]
}

/// A function and its constraints. An inequality that is false for sure is
/// the one constraint `S.false` (in SymPy the bool `False`).
pub type Task = (Option<Expr>, Vec<Expr>);

/// `_primal_dual(M, factor)`
pub(crate) fn primal_dual(m: &Matrix, factor: bool) -> (Task, Task) {
    if !m.truthy() {
        return ((None, vec![]), (None, vec![]));
    }
    let [a, b, c, d] = abcd(m);
    let d = d.get(0, 0).clone();
    let numbered =
        |p: &str, n: usize| Matrix::column((1..=n).map(|i| symbol(&format!("{p}{i}"))).collect());
    let x = numbered("x", m.cols - 1);
    let y_t = numbered("y", m.rows - 1).T();

    let ineq = |l: &Matrix, r: &Matrix, op: fn(&Expr, &Expr) -> Expr| {
        let mut rv = Vec::new();
        for (i, j) in l.flat().iter().zip(r.flat()) {
            let mut r = op(i, j);
            if eq_py_bool(&r, true) {
                continue;
            } else if eq_py_bool(&r, false) {
                return vec![s::false_()];
            }
            if factor {
                let f = factor_terms(&r, false, false, false, true);
                let (fl, fr) = (lhs(&f), rhs(&f));
                if fl.is_Mul() && is_zero(&ops::rem(&fr, fl.arg(0))) {
                    if fl.args().len() != 2 {
                        raise(ErrorKind::AssertionError, fl.to_string());
                    }
                    let k = fl.arg(0);
                    r = r.func(vec![
                        ops::mul(&sign(k), fl.arg(1)),
                        ops::floordiv(&fr, &ops::abs(k)),
                    ]);
                }
            }
            rv.push(r);
        }
        rv
    };
    let eq = |x: &Matrix| match x.flat().first() {
        Some(x) => ops::sub(x, &d),
        None => ops::neg(&d),
    };
    let f_primal = eq(&c.mul(&x));
    let f_dual = eq(&y_t.mul(&b));
    (
        (Some(f_primal), ineq(&a.mul(&x), &b, greater_than)),
        (Some(f_dual), ineq(&y_t.mul(&a), &c, less_than)),
    )
}

/// What `_rel_as_nonpos` returns.
pub enum NonPos {
    /// `None`: there is no solution.
    None,
    /// `False`: a constraint without symbols that is not 0.
    False,
    /// The nonpositive expressions, the changes of variables, and the
    /// auxiliary variables.
    Some(Vec<Expr>, PyDict<Expr, Expr>, Vec<Expr>),
}

/// `_rel_as_nonpos(constr, syms)`.
///
/// SymPy numbers the auxiliary variables while it goes through the *set*
/// `syms`, so in Python their names depend on the hash seed, and so may the
/// point (never the optimum) that is found among several optimal ones. Here
/// the symbols go in the order of `ordered(syms)`.
pub fn rel_as_nonpos(constr: &[Expr], syms: &[Expr]) -> NonPos {
    let mut r: PyDict<Expr, Expr> = PyDict::new(); // replacements to handle change of variables
    let mut np = Vec::new(); // nonpositive expressions
    let mut aux = Vec::new(); // auxilliary symbols added
    let mut count = 0;
    let mut ui = || {
        count += 1;
        dummy(Some(&format!("z{count}")), &[])
    };
    let mut univariate: PyDict<Expr, Expr> = PyDict::new(); // {x: interval}
    let mut unbound = Vec::new(); // symbols designated as unbound

    // separate out univariates
    for i in constr {
        if eq_py_bool(i, true) {
            continue; // ignore
        }
        if eq_py_bool(i, false) {
            return NonPos::None; // no solution
        }
        if has(
            i,
            &[
                Pattern::Expr(s::infinity()),
                Pattern::Expr(s::negative_infinity()),
            ],
        ) {
            raise(ErrorKind::ValueError, "only finite bounds are permitted");
        }
        if !(i.is_cls(C::LessThan) || i.is_cls(C::GreaterThan)) {
            raise(
                ErrorKind::TypeError,
                format!(
                    "only equalities like Eq(x, y) or non-strict inequalities like x >= y \
                     are allowed in lp, not {i}"
                ),
            );
        }
        let i = ops::sub(&lts(i), &gts(i));
        let mut freei = i.free_symbols();
        if freei.iter().any(|f| !syms.contains(f)) {
            raise(ErrorKind::ValueError, "unexpected symbol(s) in constraint");
        }
        if freei.len() > 1 {
            np.push(i);
        } else if let Some(x) = freei.pop() {
            let ivl = sets::as_set::as_set(&raw_rel(C::LessThan, &i, &s::zero()));
            let ivl = match univariate.get(&x) {
                None => ivl,
                Some(old) => sets::intersection(vec![old.clone(), ivl]),
            };
            univariate.insert(x, ivl);
        } else if i.truthy() {
            return NonPos::False;
        }
    }

    // introduce auxilliary variables as needed for univariate
    // inequalities
    for x in ordered(syms.to_vec()) {
        let Some(i) = univariate.get(&x) else {
            unbound.push(x);
            continue;
        };
        if !i.truthy() {
            return NonPos::None; // no solution possible
        }
        let (a, b) = (sets::inf(i), sets::sup(i));
        if a.is_infinite() == Some(true) {
            let u = ui();
            r.insert(x, ops::sub(&b, &u));
            aux.push(u);
        } else if b.is_infinite() == Some(true) {
            if a.truthy() {
                let u = ui();
                r.insert(x, ops::add(&a, &u));
                aux.push(u);
            }
            // else: standard nonnegative relationship
        } else {
            let u = ui();
            aux.push(u.clone());
            // shift so u = x - a => x = u + a
            r.insert(x, ops::add(&u, &a));
            // add constraint for u <= b - a
            // since when u = b-a then x = u + a = b - a + a = b:
            // the upper limit for x
            np.push(ops::sub(&u, &ops::sub(&b, &a)));
        }
    }

    // make change of variables for unbound variables
    for x in unbound {
        let u = ui();
        r.insert(x.clone(), ops::sub(&u, &x)); // reusing x
        aux.push(u);
    }

    NonPos::Some(np, r, aux)
}

/// `linear_eq_to_matrix(equations, symbols)` for lists of expressions, the
/// only way it is called here.
fn linear_eq_to_matrix(equations: &[Expr], symbols: &[Expr]) -> (Matrix, Matrix) {
    let rows: Vec<Vec<Expr>> = equations
        .iter()
        .map(|e| {
            linear_coeffs(e, symbols)
                .unwrap_or_else(|| raise(ErrorKind::NonlinearError, format!("nonlinear term: {e}")))
        })
        .collect();
    let m = symbols.len();
    (
        Matrix::from_fn(rows.len(), m, |i, j| rows[i][j].clone()),
        Matrix::from_fn(rows.len(), 1, |i, _| ops::neg(&rows[i][m])),
    )
}

/// What `_lp_matrices` returns.
struct LpMatrices {
    a: Matrix,
    b: Matrix,
    c: Matrix,
    d: Matrix,
    r: PyDict<Expr, Expr>,
    xx: Vec<Expr>,
    aux: Vec<Expr>,
}

/// `_lp_matrices(objective, constraints)`
fn lp_matrices(objective: &Expr, constraints: &[Expr]) -> LpMatrices {
    let mut np = constraints.to_vec();
    let mut syms: Vec<Expr> = Vec::new();
    for i in std::iter::once(objective).chain(&np) {
        for f in i.free_symbols() {
            if !syms.contains(&f) {
                syms.push(f);
            }
        }
    }

    // change Eq(x, y) to x - y <= 0 and y - x <= 0
    let zero = s::zero();
    for i in 0..np.len() {
        if np[i].is_cls(C::Equality) {
            np[i] = ops::le(&ops::sub(&lhs(&np[i]), &rhs(&np[i])), &zero);
            if !np[i].is_Relational() {
                raise(
                    ErrorKind::AttributeError,
                    format!("'{}' object has no attribute 'lhs'", np[i].class_name()),
                );
            }
            np.push(ops::le(&ops::neg(&lhs(&np[i])), &zero));
        }
    }

    // convert constraints to nonpositive expressions
    let (np, r, aux) = match rel_as_nonpos(&np, &syms) {
        NonPos::None => infeasible("Inconsistent/False constraint"),
        NonPos::False => type_error("cannot unpack non-iterable bool object"),
        NonPos::Some(np, r, aux) => (np, r, aux),
    };

    // do change of variables
    let f = objective.xreplace(&r);
    let np: Vec<Expr> = np.iter().map(|i| i.xreplace(&r)).collect();

    // convert to matrices
    let mut xx = ordered(syms);
    xx.extend(aux.iter().cloned());
    let (a, b) = linear_eq_to_matrix(&np, &xx);
    let (c, d) = linear_eq_to_matrix(std::slice::from_ref(&f), &xx);
    LpMatrices {
        a,
        b,
        c,
        d,
        r,
        xx,
        aux,
    }
}

/// `_lp(min_max, f, constr)`: the optimum, and the value of each symbol.
pub fn lp(min_max: MinMax, f: &Expr, constr: &[Expr]) -> (Expr, PyDict<Expr, Value>) {
    solve_lp(min_max, lp_matrices(f, constr))
}

fn solve_lp(min_max: MinMax, l: LpMatrices) -> (Expr, PyDict<Expr, Value>) {
    let (o, p) = match min_max {
        MinMax::Max => {
            // _simplex minimizes for Ax <= B so we
            // have to change the sign of the function
            // and negate the optimal value returned
            let (o, p, _) = simplex(&l.a, &l.b, &l.c.neg(), Some(&l.d.neg()), false);
            (ops::neg(&o), p)
        }
        MinMax::Min => {
            let (o, p, _) = simplex(&l.a, &l.b, &l.c, Some(&l.d), false);
            (o, p)
        }
    };

    // restore original variables and remove aux from p
    let mut p: PyDict<Expr, Value> = l.xx.into_iter().zip(p).collect();
    if !l.r.is_empty() {
        // p has original symbols and auxilliary symbols
        // if r has x: x - z1 use values from p to update
        let values: PyDict<Expr, Expr> = p.iter().map(|(k, v)| (k.clone(), v.to_expr())).collect();
        let r: Vec<(Expr, Value)> =
            l.r.iter()
                .map(|(k, v)| {
                    let new = match p.get(v) {
                        Some(v) => v.clone(),
                        None => Value::Expr(v.xreplace(&values)),
                    };
                    (k.clone(), new)
                })
                .collect();
        // then use the actual value of x (= x - z1) in p
        for (k, v) in r {
            p.insert(k, v);
        }
        // don't show aux
        p = ordered(p.keys().cloned().collect())
            .into_iter()
            .filter(|k| !l.aux.contains(k))
            .map(|k| {
                let v = p.get(&k).expect("a key of the dict").clone();
                (k, v)
            })
            .collect();
    }

    // not returning dual since there may be extra constraints
    // when a variable has finite bounds
    (o, p)
}

/// `lpmin(f, constr)`
pub fn lpmin(f: &Expr, constr: &[Expr]) -> (Expr, PyDict<Expr, Value>) {
    lp(MinMax::Min, f, constr)
}

/// `lpmax(f, constr)`
pub fn lpmax(f: &Expr, constr: &[Expr]) -> (Expr, PyDict<Expr, Value>) {
    lp(MinMax::Max, f, constr)
}

/// The bounds `(lo, hi)` of a variable.
type Bound = (Option<Expr>, Option<Expr>);

/// `_handle_bounds(bounds)`
fn handle_bounds(bounds: &[Bound]) -> (Matrix, Matrix) {
    // introduce auxiliary variables as needed for univariate
    // inequalities
    let make_list = |length: usize, pairs: &[(isize, i64)]| {
        let mut li = vec![s::zero(); length];
        for &(idx, val) in pairs {
            let idx = if idx < 0 {
                length - idx.unsigned_abs()
            } else {
                idx as usize
            };
            li[idx] = Expr::integer(val);
        }
        li
    };

    let mut unbound = Vec::new();
    let mut row: Vec<Vec<Expr>> = Vec::new();
    let mut row2: Vec<Vec<Expr>> = Vec::new();
    let mut b_len = bounds.len();
    for (x, bound) in bounds.iter().enumerate() {
        let x = x as isize;
        match bound {
            (None, None) => unbound.push(x),
            (None, Some(b)) => {
                // r[x] = b - u
                b_len += 1;
                row.push(make_list(b_len, &[(x, 1), (-1, 1)]));
                row.push(make_list(b_len, &[(x, -1), (-1, -1)]));
                row2.extend([vec![b.clone()], vec![ops::neg(b)]]);
            }
            (Some(a), None) => {
                if a.truthy() {
                    // r[x] = a + u
                    b_len += 1;
                    row.push(make_list(b_len, &[(x, 1), (-1, -1)]));
                    row.push(make_list(b_len, &[(x, -1), (-1, 1)]));
                    row2.extend([vec![a.clone()], vec![ops::neg(a)]]);
                }
                // else: standard nonnegative relationship
            }
            (Some(a), Some(b)) => {
                // r[x] = u + a
                b_len += 1;
                row.push(make_list(b_len, &[(x, 1), (-1, -1)]));
                row.push(make_list(b_len, &[(x, -1), (-1, 1)]));
                // u <= b - a
                row.push(make_list(b_len, &[(-1, 1)]));
                row2.extend([vec![a.clone()], vec![ops::neg(a)], vec![ops::sub(b, a)]]);
            }
        }
    }

    // make change of variables for unbound variables
    for x in unbound {
        // r[x] = u - v
        b_len += 2;
        row.push(make_list(b_len, &[(x, 1), (-1, 1), (-2, -1)]));
        row.push(make_list(b_len, &[(x, -1), (-1, -1), (-2, 1)]));
        row2.extend([vec![s::zero()], vec![s::zero()]]);
    }

    for r in &mut row {
        r.resize(b_len, s::zero());
    }
    (Matrix::from_rows(row), Matrix::from_rows(row2))
}

/// The matrices of `linprog` and `show_linprog`: C, A, b.
fn objective_and_inequalities(
    c: &Obj,
    a: Option<&Obj>,
    b: Option<&Obj>,
) -> (Matrix, Matrix, Matrix) {
    // the objective
    let mut c = Matrix::from_obj(c);
    if c.rows != 1 && c.cols == 1 {
        c = c.T();
    }
    if c.rows != 1 {
        raise(ErrorKind::ValueError, "C must be a single row.");
    }

    // the inequalities
    let (a, b) = match a.filter(|a| a.truthy()) {
        None => {
            if b.is_some_and(Obj::truthy) {
                raise(ErrorKind::ValueError, "A and b must both be given");
            }
            // the governing equations will be simple constraints
            // on variables
            (Matrix::zeros(0, c.cols), Matrix::zeros(c.cols, 1))
        }
        Some(a) => {
            let b = b.unwrap_or(&Obj::None);
            (Matrix::from_obj(a), Matrix::from_obj(b))
        }
    };

    if a.cols != c.cols {
        raise(
            ErrorKind::ValueError,
            "number of columns in A and C must match",
        );
    }
    (c, a, b)
}

/// `A_eq, b_eq = [Matrix(i) for i in (A_eq, b_eq)]`, when they are given.
fn equalities(a_eq: Option<&Obj>, b_eq: Option<&Obj>) -> Option<(Matrix, Matrix)> {
    match a_eq {
        None => {
            if b_eq.is_some() {
                raise(ErrorKind::ValueError, "A_eq and b_eq must both be given");
            }
            None
        }
        Some(a) => {
            let b = b_eq.unwrap_or(&Obj::None);
            Some((Matrix::from_obj(a), Matrix::from_obj(b)))
        }
    }
}

/// `(lo, hi)` of a Python tuple of two, `type(i) is tuple and len(i) == 2`.
fn bound(o: &Obj) -> Option<Bound> {
    let one = |o: &Obj| match o {
        Obj::None => None,
        o => Some(sympify_expr(o)),
    };
    match o {
        Obj::Tuple(t) if t.len() == 2 => Some((one(&t[0]), one(&t[1]))),
        _ => None,
    }
}

/// The interpretation of `bounds` for `cols` variables; None when they are
/// the default.
fn interpret_bounds(bounds: Option<&Obj>, cols: usize) -> Option<Vec<Bound>> {
    let bounds = bounds?;
    // bounds == {} or bounds == (0, None)
    match bounds {
        Obj::Dict(d) if d.borrow().is_empty() => return None,
        Obj::Tuple(t)
            if t.len() == 2
                && matches!(t[1], Obj::None)
                && !matches!(t[0], Obj::None)
                && obj_eq(&t[0], &Obj::Int(0.into())) =>
        {
            return None;
        }
        _ => {}
    }
    // the bounds are interpreted
    if let Some(b) = bound(bounds) {
        return Some(vec![b; cols]);
    }
    let unexpected = || -> ! {
        match bounds {
            // "%s" % bounds
            Obj::Tuple(t) if t.len() != 1 => {
                type_error("not all arguments converted during string formatting")
            }
            _ => raise(
                ErrorKind::ValueError,
                format!("unexpected bounds {bounds:?}"),
            ),
        }
    };
    let items = match bounds {
        Obj::Dict(d) => {
            // sparse bounds
            if d.borrow().len() == cols && d.borrow().iter().all(|(k, _)| bound(k).is_some()) {
                // the keys taken for the bounds
                return Some(
                    d.borrow()
                        .iter()
                        .map(|(k, _)| bound(k).expect("a pair"))
                        .collect(),
                );
            }
            if !d.borrow().iter().all(|(_, v)| bound(v).is_some()) {
                unexpected();
            }
            let mut out = vec![(Some(s::zero()), None); cols];
            // (`popitem` empties the caller's dict, as SymPy does)
            while let Some((i, j)) = { d.borrow_mut().pop() } {
                let Some(i) = rsympy_core::parsing::eval::index(&i) else {
                    type_error("list indices must be integers or slices")
                };
                let i = i.as_i64().unwrap_or(i64::MAX);
                let i = if i < 0 { i + cols as i64 } else { i };
                match usize::try_from(i).ok().and_then(|i| out.get_mut(i)) {
                    Some(slot) => *slot = bound(&j).expect("a pair"),
                    None => raise(ErrorKind::IndexError, "list assignment index out of range"),
                }
            }
            return Some(out);
        }
        Obj::List(l) => l.borrow().clone(),
        Obj::Tuple(t) => t.to_vec(),
        Obj::Int(_) | Obj::Float(_) | Obj::Bool(_) => type_error("object has no len()"),
        o => not_ported(format!("bounds in a {}", type_name(o))),
    };
    let pairs: Vec<Option<Bound>> = items.iter().map(bound).collect();
    if items.len() == cols && pairs.iter().all(Option::is_some) {
        return Some(pairs.into_iter().flatten().collect()); // individual bounds
    }
    unexpected()
}

/// `linprog(c, A, b, A_eq, b_eq, bounds)`, with the arguments as Python
/// gives them: matrices as lists, `bounds` as a tuple, a list or a dict.
pub fn linprog(
    c: &Obj,
    a: Option<&Obj>,
    b: Option<&Obj>,
    a_eq: Option<&Obj>,
    b_eq: Option<&Obj>,
    bounds: Option<&Obj>,
) -> (Expr, Vec<Value>) {
    let (mut c, mut a, mut b) = objective_and_inequalities(c, a, b);

    // the equalities
    if let Some((a_eq, b_eq)) = equalities(a_eq, b_eq) {
        // if x == y then x <= y and x >= y (-x <= -y)
        a = a.col_join(&a_eq);
        a = a.col_join(&a_eq.neg());
        b = b.col_join(&b_eq);
        b = b.col_join(&b_eq.neg());
    }

    // set so -aux will give all cols below
    let mut aux = -(a.cols as isize);
    if let Some(bounds) = interpret_bounds(bounds, a.cols) {
        let (a_, b_) = handle_bounds(&bounds);
        aux = a_.cols as isize - a.cols as isize;
        let zeros = |rows: usize| match usize::try_from(aux) {
            Ok(aux) => Matrix::zeros(rows, aux),
            Err(_) => raise(
                ErrorKind::ValueError,
                "Cannot create a matrix. Both dimensions must be positive",
            ),
        };
        if a.truthy() {
            a = Matrix::blocks(&[&[&a, &zeros(a.rows)], &[&a_]]);
            b = b.col_join(&b_);
        } else {
            a = a_;
            b = b_;
        }
        c = c.row_join(&zeros(1));
    }

    let (o, mut p, _) = simplex(&a, &b, &c, None, false);
    // p[:-aux]: don't include aux values
    let keep = if aux > 0 {
        p.len().saturating_sub(aux.unsigned_abs())
    } else {
        aux.unsigned_abs()
    };
    p.truncate(keep);
    (o, p)
}

/// `show_linprog(c, A, b, A_eq, b_eq, bounds)`: the function and the
/// constraints that `linprog` solves.
pub fn show_linprog(
    c: &Obj,
    a: Option<&Obj>,
    b: Option<&Obj>,
    a_eq: Option<&Obj>,
    b_eq: Option<&Obj>,
    bounds: Option<&Obj>,
) -> (Expr, Vec<Expr>) {
    let (c, a, b) = objective_and_inequalities(c, a, b);
    let eqs = equalities(a_eq, b_eq);
    let interpreted = interpret_bounds(bounds, a.cols);

    let x = Matrix::column((1..=a.cols).map(|i| symbol(&format!("x{i}"))).collect());
    let f = c.mul(&x).get(0, 0).clone();
    let mut constr: Vec<Expr> = a
        .mul(&x)
        .flat()
        .iter()
        .zip(b.flat())
        .map(|(i, j)| ops::le(i, j))
        .collect();
    let Some((a_eq, b_eq)) = eqs else {
        // None*x
        raise(ErrorKind::SympifyError, "SympifyError: None")
    };
    constr.extend(
        a_eq.mul(&x)
            .flat()
            .iter()
            .zip(b_eq.flat())
            .map(|(i, j)| equality(i, j)),
    );
    let bounds = match (interpreted, bounds) {
        (Some(b), _) => b,
        // enumerate({})
        (None, Some(Obj::Dict(_))) => vec![],
        // enumerate(None), or `lo, hi = 0`
        (None, _) => type_error("cannot unpack non-iterable int object"),
    };
    for (i, (lo, hi)) in bounds.iter().enumerate() {
        if let Some(lo) = lo {
            constr.push(ops::ge(&x.flat()[i], lo));
        }
        if let Some(hi) = hi {
            constr.push(ops::le(&x.flat()[i], hi));
        }
    }
    (f, constr)
}

// ---------------------------------------------------------------------------

/// `str(min_max).lower()`, and which of the two it names.
fn min_max(o: &Obj) -> Option<MinMax> {
    let how = match o {
        Obj::Str(t) => t.to_lowercase(),
        Obj::Entry(e) => e.target.rsplit('.').next().unwrap_or("").to_lowercase(),
        Obj::Expr(e) => e.to_string().to_lowercase(),
        o => not_ported(format!("_lp with a {}", type_name(o))),
    };
    if how.contains("max") {
        Some(MinMax::Max)
    } else if how.contains("min") {
        Some(MinMax::Min)
    } else {
        None
    }
}

fn optimum((o, p): (Expr, PyDict<Expr, Value>)) -> Obj {
    let p = p.iter().map(|(k, v)| (Obj::Expr(k.clone()), v.to_obj()));
    Obj::tuple(vec![
        Obj::Expr(o),
        Obj::Dict(Rc::new(RefCell::new(p.collect()))),
    ])
}

fn values(v: &[Value]) -> Obj {
    Obj::list(v.iter().map(Value::to_obj).collect())
}

fn exprs(v: Vec<Expr>) -> Obj {
    Obj::list(v.into_iter().map(Obj::Expr).collect())
}

fn constraints(o: &Obj) -> Vec<Expr> {
    iterate(o).iter().map(sympify_expr).collect()
}

fn given(o: &Option<Obj>) -> Option<&Obj> {
    o.as_ref().filter(|o| !matches!(o, Obj::None))
}

/// `Matrix` and lists of them, as Python objects: not until `Matrix` is.
fn matrix_obj(_: &Matrix) -> Obj {
    not_ported("a Matrix as a Python object")
}

/// `_m(a, b, c, d)`
pub(crate) fn m_(a: &Obj, b: &Obj, c: &Obj, d: Option<&Obj>) -> Matrix {
    let [a, b, c] = [a, b, c].map(Matrix::from_obj);
    let d = d
        .filter(|d| d.truthy())
        .map_or_else(|| Matrix::column(vec![s::zero()]), Matrix::from_obj);
    Matrix::blocks(&[&[&a, &b], &[&c, &d]])
}

/// The functions of this module, by the name after `sympy.solvers.simplex.`.
pub(crate) fn route(name: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match name {
        "_pivot" => {
            let [m, i, j] = args.bind(["M", "i", "j"], 3).map(|o| o.expect("required"));
            let ij = [i, j].map(|i| rsympy_core::parsing::eval::index(&i));
            let m = Matrix::from_obj(&m);
            match ij.map(|i| i.and_then(|i| i.as_i64()).map(usize::try_from)) {
                [Some(Ok(i)), Some(Ok(j))] if i < m.rows && j < m.cols => {
                    matrix_obj(&pivot(&m, i, j))
                }
                _ => not_ported("_pivot at this index"),
            }
        }
        "_simplex" => {
            let [a, b, c, d, dual] = args.bind(["A", "B", "C", "D", "dual"], 3);
            let [a, b, c] = [a, b, c].map(|o| Matrix::from_obj(&o.expect("required")));
            let d = given(&d).filter(|d| d.truthy()).map(Matrix::from_obj);
            let (o, x, y) = simplex(&a, &b, &c, d.as_ref(), dual.is_some_and(|d| d.truthy()));
            Obj::tuple(vec![Obj::Expr(o), values(&x), values(&y)])
        }
        "_abcd" => {
            let [m, list] = args.bind(["M", "list"], 1);
            let m = match m.expect("required") {
                Obj::List(_) | Obj::Tuple(_) => {
                    type_error("list indices must be integers or slices, not tuple")
                }
                m => Matrix::from_obj(&m),
            };
            let parts = abcd(&m);
            if !list.is_some_and(|l| l.truthy()) {
                return Ok(Obj::tuple(parts.iter().map(matrix_obj).collect()));
            }
            let aslist = |i: &Matrix| {
                let l = i.tolist();
                match l.first() {
                    None => raise(ErrorKind::IndexError, "list index out of range"),
                    Some(r) if r.len() == 1 => {
                        exprs(l.into_iter().map(|r| r[0].clone()).collect()) // col vector
                    }
                    _ => Obj::list(l.into_iter().map(exprs).collect()),
                }
            };
            Obj::tuple(parts.iter().map(aslist).collect())
        }
        "_m" => {
            let [a, b, c, d] = args.bind(["a", "b", "c", "d"], 3);
            let [a, b, c] = [a, b, c].map(|o| o.expect("required"));
            matrix_obj(&m_(&a, &b, &c, given(&d)))
        }
        "_primal_dual" => {
            let [m, factor] = args.bind(["M", "factor"], 1);
            let m = match m.expect("required") {
                m if !m.truthy() => Matrix::zeros(0, 0),
                m @ (Obj::List(_) | Obj::Tuple(_)) => match &iterate(&m)[..] {
                    [a, b, c] => m_(a, b, c, None),
                    [a, b, c, d] => m_(a, b, c, Some(d)),
                    _ => raise(ErrorKind::ValueError, "expecting Matrix or 3 or 4 lists"),
                },
                m => Matrix::from_obj(&m),
            };
            let (p, d) = primal_dual(&m, factor.is_none_or(|f| f.truthy()));
            let task = |(f, c): Task| {
                let one = |e: Expr| {
                    if e == s::false_() {
                        Obj::Bool(false)
                    } else {
                        Obj::Expr(e)
                    }
                };
                Obj::tuple(vec![
                    f.map_or(Obj::None, Obj::Expr),
                    Obj::list(c.into_iter().map(one).collect()),
                ])
            };
            Obj::tuple(vec![task(p), task(d)])
        }
        "_rel_as_nonpos" => {
            let [constr, syms] = args
                .bind(["constr", "syms"], 2)
                .map(|o| constraints(&o.expect("required")));
            match rel_as_nonpos(&constr, &syms) {
                NonPos::None => Obj::None,
                NonPos::False => Obj::Bool(false),
                NonPos::Some(np, r, aux) => {
                    let r = r
                        .iter()
                        .map(|(k, v)| (Obj::Expr(k.clone()), Obj::Expr(v.clone())))
                        .collect();
                    Obj::tuple(vec![
                        exprs(np),
                        Obj::Dict(Rc::new(RefCell::new(r))),
                        exprs(aux),
                    ])
                }
            }
        }
        "_lp" => {
            let [how, f, constr] = args
                .bind(["min_max", "f", "constr"], 3)
                .map(|o| o.expect("required"));
            let l = lp_matrices(&sympify_expr(&f), &constraints(&constr));
            match min_max(&how) {
                Some(how) => optimum(solve_lp(how, l)),
                None => raise(ErrorKind::ValueError, "expecting min or max"),
            }
        }
        "lpmin" | "lpmax" => {
            let [f, constr] = args.bind(["f", "constr"], 2).map(|o| o.expect("required"));
            let how = if name == "lpmin" {
                MinMax::Min
            } else {
                MinMax::Max
            };
            optimum(lp(how, &sympify_expr(&f), &constraints(&constr)))
        }
        "linprog" | "show_linprog" => {
            let [c, a, b, a_eq, b_eq, bounds] =
                args.bind(["c", "A", "b", "A_eq", "b_eq", "bounds"], 1);
            let c = c.expect("required");
            let [a, b, a_eq, b_eq, bounds] = [&a, &b, &a_eq, &b_eq, &bounds].map(given);
            if name == "linprog" {
                let (o, p) = linprog(&c, a, b, a_eq, b_eq, bounds);
                Obj::tuple(vec![Obj::Expr(o), values(&p)])
            } else {
                let (f, c) = show_linprog(&c, a, b, a_eq, b_eq, bounds);
                Obj::tuple(vec![Obj::Expr(f), exprs(c)])
            }
        }
        _ => return Err(args),
    })
}
