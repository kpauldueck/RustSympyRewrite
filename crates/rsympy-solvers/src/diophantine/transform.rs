//! Changes of variables of quadratic forms, and the ternary forms.

use std::rc::Rc;

use rsympy_core::add;
use rsympy_core::basic::Pattern;
use rsympy_core::error::{ErrorKind, raise};
use rsympy_core::expr::Expr;
use rsympy_core::numbers::s;
use rsympy_core::ops;
use rsympy_core::parsing::Obj;
use rsympy_core::parsing::ext::DefaultDict;
use rsympy_core::simplify;

use super::equation::{Equation, Kind, classify, classify_known};
use super::pell::{integer_symbol, rational_pq, remove_gcd, three};
use super::solution_set::SolutionSet;
use super::value::{V, tuple, type_error};
use super::{mexpand, subs_zip};
use crate::need_dioph as need;

/// A small matrix of numbers.
#[derive(Clone, Debug)]
pub struct Mat {
    pub rows: usize,
    pub cols: usize,
    pub entries: Vec<Expr>,
}

impl Mat {
    fn new(rows: usize, cols: usize, entries: Vec<Expr>) -> Mat {
        Mat {
            rows,
            cols,
            entries,
        }
    }

    fn of(rows: usize, cols: usize, entries: &[V]) -> Mat {
        Mat::new(rows, cols, entries.iter().map(V::s).collect())
    }

    fn at(&self, i: usize, j: usize) -> &Expr {
        &self.entries[i * self.cols + j]
    }

    /// `self*other`
    fn mul(&self, other: &Mat) -> Mat {
        let mut entries = vec![];
        for i in 0..self.rows {
            for j in 0..other.cols {
                let terms = (0..self.cols).map(|k| ops::mul(self.at(i, k), other.at(k, j)));
                entries.push(add::add(terms.collect()));
            }
        }
        Mat::new(self.rows, other.cols, entries)
    }

    /// `self + other`
    fn add(&self, other: &Mat) -> Mat {
        let pairs = self.entries.iter().zip(&other.entries);
        let entries = pairs.map(|(a, b)| ops::add(a, b)).collect();
        Mat::new(self.rows, self.cols, entries)
    }

    /// The entries of `self*Matrix(v) + plus`
    pub fn apply(&self, v: &[Expr], plus: &Mat) -> Vec<Expr> {
        self.mul(&Mat::new(v.len(), 1, v.to_vec()))
            .add(plus)
            .entries
    }

    /// `T.row_swap(i, j)` and `T.col_swap(i, j)`
    fn swapped(mut self, i: usize, j: usize) -> Mat {
        for k in 0..self.cols {
            self.entries.swap(i * self.cols + k, j * self.cols + k);
        }
        for k in 0..self.rows {
            self.entries.swap(k * self.cols + i, k * self.cols + j);
        }
        self
    }

    /// The `Matrix` object.
    pub fn obj(&self) -> Obj {
        need::matrix(self.rows, self.cols, &self.entries)
    }
}

fn dict(items: Vec<(V, V)>) -> DefaultDict {
    let items = items.into_iter().map(|(k, v)| (Obj::Expr(k.s()), v.0));
    DefaultDict::new(items.collect())
}

fn get(coeff: &DefaultDict, key: &V) -> V {
    V(coeff.get(&key.0))
}

fn one() -> V {
    s::one().into()
}

/// `S(x)/y`
fn over(x: &V, y: &V) -> V {
    &V::from(x.s()) / y
}

/// `sum(i*coeff[i] for i in coeff)`
fn equation_of(coeff: &DefaultDict) -> Expr {
    let c = coeff.0.borrow();
    let terms = c.iter().map(|(k, v)| (V(k.clone()) * V(v.clone())).s());
    add::add(terms.collect())
}

/// `transformation_to_DN(eq)`
#[allow(non_snake_case)]
pub fn transformation_to_DN_of(eq: &Expr) -> Option<(Mat, Mat)> {
    let c = classify(eq);
    (c.kind == Kind::BinaryQuadratic).then(|| transformation_to_DN(&c.vars(), &c.coeff))
}

/// `_transformation_to_DN(var, coeff)`
#[allow(non_snake_case)]
pub fn transformation_to_DN(var: &[V], coeff: &DefaultDict) -> (Mat, Mat) {
    let (x, y) = (&var[0], &var[1]);
    let raw = [
        get(coeff, &x.pow(2)),
        get(coeff, &(x * y)),
        get(coeff, &y.pow(2)),
        get(coeff, x),
        get(coeff, y),
        get(coeff, &one()),
    ];
    let ints: Vec<V> = remove_gcd(&raw).iter().map(|i| i.as_int().into()).collect();
    let [a, b, c, d, e, f] = &ints[..] else {
        unreachable!("six coefficients")
    };
    let (X, Y) = (&integer_symbol("X"), &integer_symbol("Y"));
    let new = |xx: V, yy: V, x: V, y: V, one_: V| {
        let coeff = dict(vec![
            (X.pow(2), xx),
            (X * Y, 0.into()),
            (Y.pow(2), yy),
            (X.clone(), x),
            (Y.clone(), y),
            (one(), one_),
        ]);
        transformation_to_DN(&[X.clone(), Y.clone()], &coeff)
    };
    let (zero, unit) = (V::from(0), V::from(1));

    if b.truthy() {
        let (B, C) = rational_pq(&(2 * a), b);
        let (A, T) = rational_pq(a, &B.pow(2));
        // eq_1 = A*B*X**2 + B*(c*T - A*C**2)*Y**2 + d*T*X
        //        + (B*e*T - d*T*C)*Y + f*T*B
        let (A_0, B_0) = new(
            &A * &B,
            &B * (c * &T - &A * C.pow(2)),
            d * &T,
            &B * e * &T - d * &T * &C,
            f * &T * &B,
        );
        let m = Mat::of(2, 2, &[over(&unit, &B), over(&-&C, &B), zero, unit]);
        return (m.mul(&A_0), m.mul(&B_0));
    }
    if d.truthy() {
        let (B, C) = rational_pq(&(2 * a), d);
        let (A, T) = rational_pq(a, &B.pow(2));
        // eq_2 = A*X**2 + c*T*Y**2 + e*T*Y + f*T - A*C**2
        let (A_0, B_0) = new(A.clone(), c * &T, 0.into(), e * &T, f * &T - &A * C.pow(2));
        let m = Mat::of(2, 2, &[over(&unit, &B), zero.clone(), zero.clone(), unit]);
        let shift = Mat::of(2, 1, &[over(&-&C, &B), zero]);
        return (m.mul(&A_0), m.mul(&B_0).add(&shift));
    }
    if e.truthy() {
        let (B, C) = rational_pq(&(2 * c), e);
        let (A, T) = rational_pq(c, &B.pow(2));
        // eq_3 = a*T*X**2 + A*Y**2 + f*T - A*C**2
        let (A_0, B_0) = new(
            a * &T,
            A.clone(),
            0.into(),
            0.into(),
            f * &T - &A * C.pow(2),
        );
        let m = Mat::of(
            2,
            2,
            &[unit.clone(), zero.clone(), zero.clone(), over(&unit, &B)],
        );
        let shift = Mat::of(2, 1, &[zero, over(&-&C, &B)]);
        return (m.mul(&A_0), m.mul(&B_0).add(&shift));
    }
    let m = Mat::of(2, 2, &[over(&unit, a), zero.clone(), zero.clone(), unit]);
    (m, Mat::of(2, 1, &[zero.clone(), zero]))
}

/// `find_DN(eq)`
#[allow(non_snake_case)]
pub fn find_DN_of(eq: &Expr) -> Option<(V, V)> {
    let c = classify(eq);
    (c.kind == Kind::BinaryQuadratic).then(|| find_DN(&c.vars(), &c.coeff))
}

/// `_find_DN(var, coeff)`
#[allow(non_snake_case)]
pub fn find_DN(var: &[V], coeff: &DefaultDict) -> (V, V) {
    let (x, y) = (&var[0], &var[1]);
    let (X, Y) = (&integer_symbol("X"), &integer_symbol("Y"));
    let (A, B) = transformation_to_DN(var, coeff);
    let uv: Vec<V> = A
        .apply(&[X.s(), Y.s()], &B)
        .into_iter()
        .map(V::from)
        .collect();
    let eq = x.pow(2) * get(coeff, &x.pow(2))
        + x * y * get(coeff, &(x * y))
        + y.pow(2) * get(coeff, &y.pow(2))
        + x * get(coeff, x)
        + y * get(coeff, y)
        + get(coeff, &one());
    let simplified = mexpand(&subs_zip(&eq.s(), var, &uv).into());
    let coeff = simplified.s().as_coefficients_dict(&[]);
    let get = |k: V| {
        let k = k.s();
        let found = coeff.iter().find(|(c, _)| **c == k);
        found.map_or(V::from(0), |(_, v)| V::from(v))
    };
    let xx = get(X.pow(2));
    (&-get(Y.pow(2)) / &xx, &-get(one()) / &xx)
}

/// `check_param(x, y, a, params)`: if there is a number modulo `a` such
/// that `x` and `y` are both integers, a parametric representation of `x`
/// and `y`. `params` may be None.
pub fn check_param(x: &V, y: &V, a: &V, params: &Obj) -> Option<Rc<SolutionSet>> {
    let unsolved = || {
        let symbols = Obj::list(vec![x.0.clone(), y.0.clone()]);
        Some(Rc::new(SolutionSet::new(&symbols, params)))
    };
    let (ex, ey) = (x.s(), y.s());
    if [&ex, &ey].iter().any(|v| v.is_number() && !v.is_Integer()) {
        return unsolved();
    }
    let (m, n) = (integer_symbol("m"), integer_symbol("n"));
    let (c, _) = (&m * x + &n * y).s().as_content_primitive(false, true);
    if (a % V::from(c.q())).truthy() {
        return unsolved();
    }
    // clear_coefficients(mx + b, R)[1] -> (R - b)/m
    let eq = ops::sub(
        &simplify::clear_coefficients(&ex, &m.s()).1,
        &simplify::clear_coefficients(&ey, &n.s()).1,
    );
    let (_, eq) = eq.as_content_primitive(false, true);
    let params = (!matches!(params, Obj::None)).then(|| params.clone());
    // _diop_solve(eq, params)
    Some(classify_known(&eq)?.fresh().solve(params, None))
}

/// The coefficients of `4*A` times the form after `x --> X - (B*y +
/// C*z)/(2*A)`, which removes `x*y` and `x*z`.
#[allow(non_snake_case)]
pub(super) fn without_x_terms(coeff: &DefaultDict, x: &V, y: &V, z: &V) -> DefaultDict {
    let c = |k: V| get(coeff, &k);
    let (A, B, C) = (&c(x.pow(2)), &c(x * y), &c(x * z));
    let (D, E, F) = (c(y.pow(2)), c(y * z), c(z.pow(2)));
    dict(vec![
        (x.pow(2), 4 * A.pow(2)),
        (y.pow(2), 4 * A * D - B.pow(2)),
        (z.pow(2), 4 * A * F - C.pow(2)),
        (y * z, 4 * A * E - 2 * B * C),
        (x * y, 0.into()),
        (x * z, 0.into()),
    ])
}

/// `list(sol)[0]`, or three None.
fn first_or_none(sol: &SolutionSet) -> [V; 3] {
    match sol.first() {
        Some(v) => three(v).into(),
        None => [V::NONE, V::NONE, V::NONE],
    }
}

fn is_ternary(kind: Kind) -> bool {
    matches!(
        kind,
        Kind::HomogeneousTernaryQuadratic | Kind::HomogeneousTernaryQuadraticNormal
    )
}

/// `diop_ternary_quadratic(eq, parameterize)`, a tuple.
pub fn diop_ternary_quadratic(eq: &Expr, parameterize: bool) -> Obj {
    let c = classify(eq);
    if !is_ternary(c.kind) {
        return Obj::None;
    }
    let sol = first_or_none(&diop_ternary(&c.vars(), &c.coeff));
    if parameterize {
        return tuple(&parametrize(&sol, &c.vars(), &c.coeff));
    }
    tuple(&sol)
}

/// `_diop_ternary_quadratic(_var, coeff)`
pub fn diop_ternary(var: &[V], coeff: &DefaultDict) -> Rc<SolutionSet> {
    let eq = equation_of(coeff);
    for kind in [
        Kind::HomogeneousTernaryQuadratic,
        Kind::HomogeneousTernaryQuadraticNormal,
    ] {
        if Equation::new(kind, &eq, None).matches() {
            return solve_as(kind, &eq, var);
        }
    }
    type_error("object of type 'NoneType' has no len()")
}

fn solve_as(kind: Kind, eq: &Expr, var: &[V]) -> Rc<SolutionSet> {
    let var = Obj::list(var.iter().map(|v| v.0.clone()).collect());
    Equation::new(kind, eq, Some(var)).solve(None, None)
}

/// `transformation_to_normal(eq)`
pub fn transformation_to_normal_of(eq: &Expr) -> Option<Mat> {
    let c = classify(eq);
    is_ternary(c.kind).then(|| transformation_to_normal(&c.vars(), &c.coeff))
}

/// `_transformation_to_normal(var, coeff)`
#[allow(non_snake_case)]
pub fn transformation_to_normal(var: &[V], coeff: &DefaultDict) -> Mat {
    let (x, y, z) = (&var[0], &var[1], &var[2]);
    let sq = |i: &V| get(coeff, &i.pow(2));
    let c = |i: &V, j: &V| get(coeff, &(i * j));
    let int = |v: &[i64]| Mat::of(3, 3, &v.iter().map(|i| V::from(*i)).collect::<Vec<_>>());
    // the matrix with two variables interchanged
    let swap = |i: usize, j: usize| {
        let mut var = var.to_vec();
        var.swap(i, j);
        transformation_to_normal(&var, coeff).swapped(i, j)
    };
    if !var.iter().any(|i| sq(i).truthy()) {
        // https://math.stackexchange.com/questions/448051/transform-quadratic-ternary-form-to-normal-form/448065#448065
        let (mut a, mut b, c) = (c(x, y), c(y, z), c(x, z));
        let swap = !a.truthy();
        if swap {
            // b can't be 0 or else there aren't 3 vars
            std::mem::swap(&mut a, &mut b);
        }
        let mut T = int(&[1, 1, 0, 1, -1, 0, 0, 0, 1]);
        T.entries[2] = (&-b / &a).s();
        T.entries[5] = (&-c / &a).s();
        return if swap { T.swapped(0, 1) } else { T };
    }
    if sq(x).equals(0) {
        // If the coefficient of x is zero change the variables
        return if sq(y).equals(0) {
            swap(0, 2)
        } else {
            swap(0, 1)
        };
    }
    // Apply the transformation x --> X - (B*Y + C*Z)/(2*A)
    if !c(x, y).equals(0) || !c(x, z).equals(0) {
        let (A, B, C) = (sq(x), c(x, y), c(x, z));
        let T_0 = transformation_to_normal(var, &without_x_terms(coeff, x, y, z));
        let mut m = int(&[1, 0, 0, 0, 1, 0, 0, 0, 1]);
        m.entries[1] = over(&-B, &(2 * &A)).s();
        m.entries[2] = over(&-C, &(2 * &A)).s();
        return m.mul(&T_0);
    }
    if !c(y, z).equals(0) {
        if !sq(y).equals(0) {
            // A*x**2 + D*y**2 + E*y*z + F*z**2 = 0, F may be zero
            return swap(0, 1);
        }
        if sq(z).equals(0) {
            // Equations of the form A*x**2 + E*yz = 0.
            // Apply transformation y -> Y + Z ans z -> Y - Z
            return int(&[1, 0, 0, 0, 1, 1, 0, 1, -1]);
        }
        // Ax**2 + E*y*z + F*z**2  = 0
        return swap(0, 2);
    }
    int(&[1, 0, 0, 0, 1, 0, 0, 0, 1])
}

/// `parametrize_ternary_quadratic(eq)`, a tuple.
pub fn parametrize_ternary_quadratic(eq: &Expr) -> Obj {
    let c = classify(eq);
    if !is_ternary(c.kind) {
        return Obj::None;
    }
    let Some(sol) = diop_ternary(&c.vars(), &c.coeff).first() else {
        raise(ErrorKind::IndexError, "list index out of range")
    };
    tuple(&parametrize(&three(sol).into(), &c.vars(), &c.coeff))
}

/// `_parametrize_ternary_quadratic(solution, _var, coeff)`
#[allow(non_snake_case)]
pub fn parametrize(solution: &[V; 3], var: &[V], coeff: &DefaultDict) -> [V; 3] {
    // called for a*x**2 + b*y**2 + c*z**2 + d*x*y + e*y*z + f*x*z = 0
    if coeff.0.borrow().iter().any(|(k, _)| V(k.clone()).equals(1)) {
        raise(ErrorKind::AssertionError, "");
    }
    let [x_0, y_0, z_0] = solution;
    if x_0.is_none() || solution.iter().filter(|v| v.equals(0)).count() >= 2 {
        // if there are 2 zeros the equation reduces to k*X**2 == 0 where
        // X is x, y, or z so X must be zero, too. So there is only the
        // trivial solution.
        return [V::NONE, V::NONE, V::NONE];
    }
    if x_0.equals(0) {
        let mut v = var.to_vec();
        v.swap(0, 1);
        let swapped = [y_0.clone(), x_0.clone(), z_0.clone()];
        let [y_p, x_p, z_p] = parametrize(&swapped, &v, coeff);
        return [x_p, y_p, z_p];
    }
    let sym = integer_symbol;
    let (r, p, q) = (&sym("r"), &sym("p"), &sym("q"));
    let eq = equation_of(coeff);
    let new = [r * x_0, r * y_0 + p, r * z_0 + q];
    let eq_1 = mexpand(&subs_zip(&eq, var, &new).into()).s();
    let (A, B) = eq_1.as_independent(&[Pattern::Expr(r.s())], Some(true));
    let (A, B) = (&V::from(A), &V::from(B));
    let x = A * x_0;
    let y = A * y_0 - mexpand(&((B / r) * p));
    let z = A * z_0 - mexpand(&((B / r) * q));
    three(remove_gcd(&[x, y, z])).into()
}

/// `diop_ternary_quadratic_normal(eq, parameterize)`, a tuple.
pub fn diop_ternary_quadratic_normal(eq: &Expr, parameterize: bool) -> Obj {
    let c = classify(eq);
    if c.kind != Kind::HomogeneousTernaryQuadraticNormal {
        return Obj::None;
    }
    let sol = first_or_none(&diop_ternary_normal(&c.vars(), &c.coeff));
    if parameterize {
        return tuple(&parametrize(&sol, &c.vars(), &c.coeff));
    }
    tuple(&sol)
}

/// `_diop_ternary_quadratic_normal(var, coeff)`
pub fn diop_ternary_normal(var: &[V], coeff: &DefaultDict) -> Rc<SolutionSet> {
    let kind = Kind::HomogeneousTernaryQuadraticNormal;
    solve_as(kind, &equation_of(coeff), var)
}
