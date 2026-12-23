//! The functions of `sympy.diffgeom.diffgeom` on two-forms and integral
//! curves. A `Matrix` or an array of the result is its entries here.

use super::coords::{Rows, base_scalars, base_vectors, point, sys_dim};
use super::fields::{
    contravariant_order, covariant_order, find_coords, is_vector_field, simplify,
};
use crate::add::add;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::factorials::factorial;
use crate::functions::{Hints, call_undefined, undefined_function};
use crate::numbers::s;
use crate::ops;
use crate::rcall::rcall;

fn value_error(m: &str) -> ! {
    raise(ErrorKind::ValueError, m)
}

/// `array[indices]` of an `ImmutableDenseNDimArray`.
pub(crate) fn array_item(_array: &Expr, _indices: &[&Expr]) -> Expr {
    not_ported("sympy.tensor.array.dense_ndim_array.ImmutableDenseNDimArray")
}

/// `e(v)` for each of `vectors`, `e` a field to be derived.
fn derivatives(e: &Expr, vectors: &[Expr]) -> Vec<Expr> {
    vectors
        .iter()
        .map(|v| rcall(v, &[Some(e.clone())]))
        .collect()
}

/// `twoform_to_matrix(expr)`.
pub fn twoform_to_matrix(e: &Expr) -> Rows {
    if covariant_order(e, false) != 2 || contravariant_order(e, false) != 0 {
        value_error("The input expression is not a two-form.");
    }
    let coord_sys = find_coords(e);
    let [sys] = coord_sys.as_slice() else {
        value_error(
            "The input expression concerns more than one coordinate systems, hence there is no unambiguous way to choose a coordinate system for the matrix.",
        )
    };
    let vectors = base_vectors(sys);
    let e = e.expand(true, &Hints::default());
    vectors
        .iter()
        .map(|v2| {
            vectors
                .iter()
                .map(|v1| rcall(&e, &[Some(v1.clone()), Some(v2.clone())]))
                .collect()
        })
        .collect()
}

/// `matrix.is_symmetric()`.
fn is_symmetric(m: &Rows) -> bool {
    let mut unknown = false;
    for (i, row) in m.iter().enumerate() {
        for (j, x) in row.iter().enumerate() {
            match simplify(&ops::sub(x, &m[j][i])).is_zero() {
                Some(true) => {}
                Some(false) => return false,
                None => unknown = true,
            }
        }
    }
    !unknown
}

/// A 3-dimensional array, as nested lists.
pub type Array3 = Vec<Vec<Vec<Expr>>>;
/// A 4-dimensional array, as nested lists.
pub type Array4 = Vec<Array3>;

fn array3(n: usize, f: impl Fn(usize, usize, usize) -> Expr) -> Array3 {
    (0..n)
        .map(|i| {
            (0..n)
                .map(|j| (0..n).map(|k| f(i, j, k)).collect())
                .collect()
        })
        .collect()
}

/// `metric_to_Christoffel_1st(expr)`.
pub fn metric_to_christoffel_1st(e: &Expr) -> Array3 {
    let matrix = twoform_to_matrix(e);
    if !is_symmetric(&matrix) {
        value_error("The two-form representing the metric is not symmetric.");
    }
    let sys = &find_coords(e)[0];
    let vectors = base_vectors(sys);
    // deriv[i][j][k]: d_k of matrix[i, j]
    let deriv: Array3 = matrix
        .iter()
        .map(|r| r.iter().map(|x| derivatives(x, &vectors)).collect())
        .collect();
    let two = Expr::integer(2);
    array3(sys_dim(sys), |i, j, k| {
        let sum = ops::add(&deriv[i][j][k], &deriv[i][k][j]);
        ops::div(&ops::sub(&sum, &deriv[j][k][i]), &two)
    })
}

/// `matrix.inv()`.
fn inverse(_m: &Rows) -> Rows {
    not_ported("sympy.matrices.inverse._inv")
}

/// `metric_to_Christoffel_2nd(expr)`.
pub fn metric_to_christoffel_2nd(e: &Expr) -> Array3 {
    use super::coords::{subs_rows, symbols};
    let ch_1st = metric_to_christoffel_1st(e);
    let sys = &find_coords(e)[0];
    // XXX workaround, inverting a matrix does not work if it contains non
    // symbols
    let matrix = twoform_to_matrix(e);
    let mut s_fields: Vec<Expr> = Vec::new();
    for x in matrix.iter().flatten() {
        for f in super::fields::atoms(x, &[crate::generated::ClassId::BaseScalarField]) {
            if !s_fields.contains(&f) {
                s_fields.push(f);
            }
        }
    }
    let dums = symbols(sys);
    let there: Vec<_> = s_fields.iter().cloned().zip(dums.iter().cloned()).collect();
    let back: Vec<_> = dums.into_iter().zip(s_fields).collect();
    let matrix = subs_rows(&inverse(&subs_rows(&matrix, &there)), &back);
    // XXX end of workaround
    let n = sys_dim(sys);
    array3(n, |i, j, k| {
        add((0..n)
            .map(|l| ops::mul(&matrix[i][l], &ch_1st[l][j][k]))
            .collect())
    })
}

/// `metric_to_Riemann_components(expr)`.
pub fn metric_to_riemann_components(e: &Expr) -> Array4 {
    let ch = metric_to_christoffel_2nd(e);
    let sys = &find_coords(e)[0];
    let vectors = base_vectors(sys);
    let n = sys_dim(sys);
    // deriv[rho][sig][mu][nu]: d_nu of ch[rho, sig, mu]
    let deriv: Array4 = ch
        .iter()
        .map(|a| {
            a.iter()
                .map(|r| r.iter().map(|x| derivatives(x, &vectors)).collect())
                .collect()
        })
        .collect();
    (0..n)
        .map(|rho| {
            array3(n, |sig, mu, nu| {
                let a = ops::sub(&deriv[rho][sig][nu][mu], &deriv[rho][sig][mu][nu]);
                let b = add((0..n)
                    .map(|l| {
                        ops::sub(
                            &ops::mul(&ch[rho][l][mu], &ch[l][sig][nu]),
                            &ops::mul(&ch[rho][l][nu], &ch[l][sig][mu]),
                        )
                    })
                    .collect());
                ops::add(&a, &b)
            })
        })
        .collect()
}

/// `metric_to_Ricci_components(expr)`.
pub fn metric_to_ricci_components(e: &Expr) -> Rows {
    let riemann = metric_to_riemann_components(e);
    let n = riemann.len();
    (0..n)
        .map(|i| {
            (0..n)
                .map(|j| add((0..n).map(|k| riemann[k][i][k][j].clone()).collect()))
                .collect()
        })
        .collect()
}

/// `reduce(lambda s, v: v.rcall(s), [vector_field, ]*i, scalar_field)`.
fn iter_vfield(vector_field: &Expr, scalar_field: &Expr, i: usize) -> Expr {
    (0..i).fold(scalar_field.clone(), |s, _| {
        rcall(vector_field, &[Some(s)])
    })
}

/// `intcurve_series(vector_field, param, start_point, n, coord_sys)`: for
/// each coordinate, its `n` Taylor terms.
pub fn taylor_terms(
    vector_field: &Expr,
    param: &Expr,
    start_point: &Expr,
    n: usize,
    coord_sys: Option<&Expr>,
) -> Rows {
    if !is_vector_field(vector_field) {
        value_error("The supplied field was not a vector field.");
    }
    let sys = coord_sys.unwrap_or_else(|| start_point.arg(0));
    let at = [Some(start_point.clone())];
    base_scalars(sys)
        .iter()
        .map(|f| {
            (0..n)
                .map(|i| {
                    let value = rcall(&iter_vfield(vector_field, f, i), &at);
                    let i = Expr::integer(i as i64);
                    ops::div(&ops::mul(&ops::pow(param, &i), &value), &factorial(&i))
                })
                .collect()
        })
        .collect()
}

/// `intcurve_diffequ(vector_field, param, start_point, coord_sys)`: the
/// equations and the initial conditions.
pub fn intcurve_diffequ(
    vector_field: &Expr,
    param: &Expr,
    start_point: &Expr,
    coord_sys: Option<&Expr>,
) -> (Vec<Expr>, Vec<Expr>) {
    if !is_vector_field(vector_field) {
        value_error("The supplied field was not a vector field.");
    }
    let sys = coord_sys.unwrap_or_else(|| start_point.arg(0));
    let gammas: Vec<Expr> = (0..sys_dim(start_point.arg(0)))
        .map(|i| {
            call_undefined(
                &undefined_function(&format!("f_{i}"), &[]),
                vec![param.clone()],
            )
        })
        .collect();
    let arbitrary = [Some(point(sys, &gammas))];
    let start = [Some(start_point.clone())];
    let functions = base_scalars(sys);
    let equations = functions
        .iter()
        .map(|cf| {
            let v = rcall(&rcall(vector_field, &[Some(cf.clone())]), &arbitrary);
            simplify(&ops::sub(&rcall(cf, &arbitrary).diff(param), &v))
        })
        .collect();
    let init_cond = functions
        .iter()
        .map(|cf| {
            let at_zero = rcall(cf, &arbitrary).subs(param, &s::zero());
            simplify(&ops::sub(&at_zero, &rcall(cf, &start)))
        })
        .collect();
    (equations, init_cond)
}
