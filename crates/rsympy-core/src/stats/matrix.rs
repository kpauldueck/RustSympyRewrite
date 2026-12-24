//! `sympy.stats.matrix_distributions`: random matrices given by a density.
//! The ensembles of `random_matrix_models` are in [`super::ensembles`].

use super::ensembles;
use super::mx;
use super::rv::{self, Answer, DistributionOps, DomainOps, Kwargs, PSpaceOps, param, value_check};
use crate::basic::{Pattern, atoms};
use crate::construct::raw;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::ops;
use crate::parsing::eval::sympify_expr;
use crate::parsing::pyobj::Obj;

use super::stochastic::int;

/// The probability spaces of this module.
pub(crate) struct PSpaces;

/// `MatrixPSpace` and `RandomMatrixPSpace`.
impl PSpaceOps for PSpaces {
    fn domain(&self, ps: &Expr) -> Expr {
        if ps.is_cls(C::MatrixPSpace) {
            return raw(
                C::MatrixDomain,
                vec![ps.arg(0).clone(), distribution_set(ps.arg(1))],
            );
        }
        ps.arg(0).clone()
    }
    fn symbols(&self, ps: &Expr) -> Expr {
        if ps.is_cls(C::MatrixPSpace) {
            return crate::sets::finite_set(vec![ps.arg(0).clone()]);
        }
        raise(ErrorKind::AttributeError, "no attribute 'symbols'")
    }
    fn values(&self, ps: &Expr) -> Vec<Expr> {
        if !ps.is_cls(C::MatrixPSpace) {
            raise(ErrorKind::AttributeError, "no attribute 'symbols'");
        }
        vec![self.value(ps)]
    }
    fn value(&self, ps: &Expr) -> Expr {
        if !ps.is_cls(C::MatrixPSpace) {
            raise(ErrorKind::AttributeError, "no attribute 'value'");
        }
        random_matrix_symbol(ps.arg(0), ps.arg(2), ps.arg(3), ps)
    }
    fn distribution(&self, ps: &Expr) -> Option<Expr> {
        ps.is_cls(C::MatrixPSpace).then(|| ps.arg(1).clone())
    }
    fn compute_density(&self, ps: &Expr, expr: &Expr, _kwargs: &Kwargs) -> Answer {
        let rms = atoms(expr, &[Pattern::Class(C::RandomMatrixSymbol)]);
        let matrix = ps.is_cls(C::MatrixPSpace);
        let most = if matrix { 1 } else { 2 };
        if rms.len() > most || !expr.is_cls(C::RandomMatrixSymbol) {
            raise(
                ErrorKind::NotImplementedError,
                "Currently, no algorithm has been implemented to handle general expressions \
                 containing multiple matrix distributions.",
            );
        }
        Answer::Expr(if matrix {
            pdf(ps.arg(1), expr)
        } else {
            ensembles::density(&model(ps), expr)
        })
    }
}

/// The domains of this module.
pub(crate) struct Domains;
impl DomainOps for Domains {}

/// The distributions of this module.
pub(crate) struct Distributions;

/// `MatrixDistribution` and `RandomMatrixEnsembleModel` subclasses.
impl DistributionOps for Distributions {
    fn set(&self, d: &Expr) -> Expr {
        distribution_set(d)
    }
    fn pdf(&self, d: &Expr, args: &[Expr]) -> Expr {
        match args {
            [x] => pdf(d, x),
            _ => raise(ErrorKind::TypeError, "pdf() takes one argument"),
        }
    }
    fn call(&self, d: &Expr, args: &[Expr]) -> Expr {
        match args {
            [x] if d.is_a(Tag::RandomMatrixEnsembleModel) => ensembles::density(d, x),
            _ => self.pdf(d, args),
        }
    }
    fn check(&self, d: &Expr) {
        check(d);
    }
}

/// `RandomMatrixPSpace.model`.
pub(crate) fn model(ps: &Expr) -> Expr {
    match ps.args().get(1) {
        Some(m) => m.clone(),
        None => not_ported("a RandomMatrixPSpace without a model"),
    }
}

/// `RandomMatrixSymbol(symbol, n, m, pspace)`.
pub(crate) fn random_matrix_symbol(sym: &Expr, n: &Expr, m: &Expr, ps: &Expr) -> Expr {
    raw(
        C::RandomMatrixSymbol,
        vec![sym.clone(), n.clone(), m.clone(), ps.clone()],
    )
}

/// An argument that may be a list of rows, sympified.
pub(crate) fn matrix_parameter(o: &Obj) -> Expr {
    match o {
        Obj::List(_) => mx::from_list(o),
        o => mx::immutable(o).unwrap_or_else(|| sympify_expr(o)),
    }
}

/// `cls(*args)` for a `MatrixDistribution` class.
pub(crate) fn new_distribution(cls: C, args: &[Obj]) -> Expr {
    raw(cls, args.iter().map(matrix_parameter).collect())
}

/// `MatrixPSpace(sym, distribution, dim_n, dim_m)`.
pub(crate) fn matrix_pspace(sym: &Expr, dist: &Expr, n: &Expr, m: &Expr) -> Expr {
    if !(n.is_integer() == Some(true) && m.is_integer() == Some(true)) {
        raise(ErrorKind::ValueError, "Dimensions should be integers");
    }
    raw(
        C::MatrixPSpace,
        vec![sym.clone(), dist.clone(), n.clone(), m.clone()],
    )
}

/// `rv(symbol, cls, args)`.
pub(crate) fn matrix_rv(cls: C, sym: &Expr, args: &[Obj]) -> Expr {
    let dist = new_distribution(cls, args);
    check(&dist);
    let (n, m) = mx::shape(shape_matrix(&dist));
    rv::value(&matrix_pspace(sym, &dist, &n, &m))
}

/// The matrix whose shape is `dist.dimension`.
fn shape_matrix(d: &Expr) -> &Expr {
    match d.cls() {
        C::MatrixGammaDistribution => d.arg(2),
        C::MatrixNormalDistribution => d.arg(0),
        _ => d.arg(1),
    }
}

/// Whether `dist.dimension` is the shape of an explicit matrix.
pub(crate) fn is_dimension_explicit(d: &Expr) -> bool {
    mx::is_explicit(shape_matrix(d))
}

/// `dist.dimension`.
pub(crate) fn dimension(d: &Expr) -> (Expr, Expr) {
    mx::shape(shape_matrix(d))
}

/// `dist.set`.
pub(crate) fn distribution_set(d: &Expr) -> Expr {
    let (n, m) = dimension(d);
    if matches!(d.cls(), C::MatrixGammaDistribution | C::WishartDistribution) {
        return mx::matrix_set(&n, &n);
    }
    mx::matrix_set(&n, &m)
}

/// `m.is_square`.
fn is_square(m: &Expr) -> Option<bool> {
    let (rows, cols) = mx::shape(m);
    if rows == cols {
        return Some(true);
    }
    if mx::is_explicit(m) {
        return Some(false);
    }
    // MatrixExpr.is_square: is_eq(rows, cols), or None for symbolic ones
    if rows.is_Integer() && cols.is_Integer() {
        return Some(false);
    }
    not_ported("is_square of a matrix of symbolic shape")
}

fn check_scale(m: &Expr, definite: impl Fn(Option<bool>) -> Option<bool>) {
    if !mx::is_matrix_symbol(m) {
        value_check(
            &[definite(mx::is_positive_definite(m))],
            "The shape matrix must be positive definite.",
        );
    }
}

/// `dist.check(*args)`.
pub(crate) fn check(d: &Expr) {
    let same = |v: Option<bool>| v;
    // `v != False`
    let not_false = |v: Option<bool>| Some(v != Some(false));
    let size = |m: &Expr, n: &Expr| {
        value_check(
            &[Some(mx::shape(m).0 == *n)],
            "A scale matrix is of the wrong shape",
        );
    };
    match d.cls() {
        C::MatrixGammaDistribution => {
            check_scale(d.arg(2), same);
            value_check(&[is_square(d.arg(2))], "Should be square matrix");
            value_check(
                &[d.arg(0).is_positive()],
                "Shape parameter should be positive.",
            );
            value_check(
                &[d.arg(1).is_positive()],
                "Scale parameter should be positive.",
            );
        }
        C::WishartDistribution => {
            check_scale(d.arg(1), same);
            value_check(&[is_square(d.arg(1))], "Should be square matrix");
            value_check(
                &[d.arg(0).is_positive()],
                "Shape parameter should be positive.",
            );
        }
        C::MatrixNormalDistribution => {
            check_scale(d.arg(1), same);
            check_scale(d.arg(2), same);
            value_check(&[is_square(d.arg(1))], "Scale matrix 1 should be square");
            value_check(&[is_square(d.arg(2))], "Scale matrix 2 should be square");
            let (n, p) = dimension(d);
            size(d.arg(1), &n);
            size(d.arg(2), &p);
        }
        C::MatrixStudentTDistribution => {
            check_scale(d.arg(2), not_false);
            check_scale(d.arg(3), not_false);
            value_check(
                &[not_false(is_square(d.arg(2)))],
                "Scale matrix 1 should be square",
            );
            value_check(
                &[not_false(is_square(d.arg(3)))],
                "Scale matrix 2 should be square",
            );
            let (n, p) = dimension(d);
            size(d.arg(2), &p);
            size(d.arg(3), &n);
            value_check(
                &[not_false(d.arg(0).is_positive())],
                "Degrees of freedom must be positive",
            );
        }
        _ => {}
    }
}

/// `dist.pdf(x)`.
pub(crate) fn pdf(d: &Expr, x: &Expr) -> Expr {
    if !(mx::is_explicit(x) || mx::is_matrix_symbol(x)) {
        raise(
            ErrorKind::ValueError,
            "should be an isinstance of Matrix or MatrixSymbol",
        );
    }
    let half = |e: &Expr| ops::div(e, &int(2));
    let det = mx::determinant_node;
    let p_of = |name: &str| param(d, name);
    match d.cls() {
        C::MatrixGammaDistribution | C::WishartDistribution => {
            let sigma = p_of("scale_matrix");
            let p = mx::shape(&sigma).0;
            // -Inverse(scale_matrix)*x / beta (2 for Wishart)
            let y = mx::mul(&mx::neg(&mx::inverse_node(&sigma)), x);
            if d.is_cls(C::MatrixGammaDistribution) {
                let (alpha, beta) = (p_of("alpha"), p_of("beta"));
                let y = mx::div(&y, &beta);
                let den = ops::mul(
                    &ops::pow(&beta, &ops::mul(&p, &alpha)),
                    &mx::multigamma(&alpha, &p),
                );
                let term1 = ops::div(&mx::exp(&mx::trace_node(&y)), &den);
                let term2 = ops::pow(&det(&sigma), &ops::neg(&alpha));
                let power = ops::sub(&alpha, &half(&ops::add(&p, &int(1))));
                let term3 = ops::pow(&det(x), &power);
                return ops::mul(&ops::mul(&term1, &term2), &term3);
            }
            let n = p_of("n");
            let y = mx::div(&y, &int(2));
            let den = ops::mul(
                &ops::pow(&int(2), &half(&ops::mul(&p, &n))),
                &mx::multigamma(&half(&n), &p),
            );
            let term1 = ops::div(&mx::exp(&mx::trace_node(&y)), &den);
            let term2 = ops::pow(&det(&sigma), &half(&ops::neg(&n)));
            let power = half(&ops::sub(&ops::sub(&n, &p), &int(1)));
            let term3 = ops::pow(&det(x), &power);
            ops::mul(&ops::mul(&term1, &term2), &term3)
        }
        C::MatrixNormalDistribution => {
            let (m, u, v) = (d.arg(0), d.arg(1), d.arg(2));
            let (n, p) = mx::shape(m);
            let x_m = mx::sub(x, m);
            // Inverse(V)*Transpose(x - M)*Inverse(U)*(x - M)
            let t = mx::mul(&mx::inverse_node(v), &mx::transpose_node(&x_m));
            let t = mx::mul(&mx::mul(&t, &mx::inverse_node(u)), &x_m);
            let num = mx::exp(&half(&ops::neg(&mx::trace_node(&t))));
            let two_pi = ops::mul(&int(2), &s::pi());
            let den = ops::mul(
                &ops::pow(&two_pi, &half(&ops::mul(&n, &p))),
                &ops::pow(&det(u), &half(&p)),
            );
            let den = ops::mul(&den, &ops::pow(&det(v), &half(&n)));
            ops::div(&num, &den)
        }
        C::MatrixStudentTDistribution => {
            let (nu, m, omega, sigma) = (d.arg(0), d.arg(1), d.arg(2), d.arg(3));
            let (n, p) = mx::shape(m);
            let (Some(rows), true) = (n.as_int(), p.is_Integer()) else {
                not_ported("a matrix T distribution of symbolic shape")
            };
            let explicit = mx::is_explicit(m);
            // -n/2 of Python's ints is a float
            let halved = |a: &Expr| {
                if explicit { python_half(a) } else { half(a) }
            };
            let sum = ops::sub(&ops::add(&ops::add(nu, &n), &p), &int(1));
            let num = ops::mul(
                &mx::multigamma(&half(&sum), &p),
                &ops::pow(&det(omega), &halved(&ops::neg(&n))),
            );
            let num = ops::mul(&num, &ops::pow(&det(sigma), &halved(&ops::neg(&p))));
            let nu_p = ops::sub(&ops::add(nu, &p), &int(1));
            let den = ops::mul(
                &ops::pow(&s::pi(), &halved(&ops::mul(&n, &p))),
                &mx::multigamma(&half(&nu_p), &p),
            );
            let k = ops::div(&num, &den);
            let x_m = mx::sub(x, m);
            let t = mx::mul(&mx::inverse_node(sigma), &x_m);
            let t = mx::mul(&t, &mx::inverse_node(omega));
            let t = mx::mul(&t, &mx::transpose_node(&x_m));
            let rows = rows.as_i64().and_then(|i| usize::try_from(i).ok());
            let eye = mx::eye(rows.unwrap_or_else(|| not_ported("a matrix of that size")));
            let base = det(&mx::add(&eye, &t));
            // -(nu + n + p - 1)/2
            ops::mul(&k, &ops::pow(&base, &half(&ops::neg(&sum))))
        }
        _ => not_ported(format!("{}.pdf", d.class_name())),
    }
}

/// `a/2` for a Python int: a float.
fn python_half(a: &Expr) -> Expr {
    let i = a.as_int().and_then(rsympy_num::Int::to_f64);
    crate::numbers::float_from_f64(i.expect("a size") / 2.0)
}

/// `cls(*args)` for the classes of this module and of
/// `random_matrix_models`.
pub(crate) fn new(cls: C, args: &[Expr]) -> Option<Expr> {
    Some(match (cls, args) {
        (C::MatrixPSpace, [sym, dist, n, m]) => {
            matrix_pspace(&rv::symbol_converter(sym), dist, n, m)
        }
        (C::RandomMatrixPSpace, [sym]) => ensembles::pspace(&rv::symbol_converter(sym), None),
        (C::RandomMatrixPSpace, [sym, model]) => {
            ensembles::pspace(&rv::symbol_converter(sym), Some(model))
        }
        (C::RandomMatrixSymbol, [sym, n, m]) => {
            random_matrix_symbol(&rv::symbol_converter(sym), n, m, &rv::empty_pspace())
        }
        (C::RandomMatrixSymbol, [sym, n, m, ps]) => {
            random_matrix_symbol(&rv::symbol_converter(sym), n, m, ps)
        }
        _ => {
            let e = raw(cls, vec![]);
            match args {
                [sym, dim] if e.is_a(Tag::RandomMatrixEnsembleModel) => {
                    ensembles::model(cls, &rv::symbol_converter(sym), dim)
                }
                _ if e.is_a(Tag::MatrixDistribution) => raw(cls, args.to_vec()),
                _ => return None,
            }
        }
    })
}

/// `e.shape` of the matrix classes of `sympy.stats`; `None` for others.
pub(crate) fn shape(e: &Expr) -> Option<(Expr, Expr)> {
    Some(match e.cls() {
        C::RandomMatrixSymbol => (e.arg(1).clone(), e.arg(2).clone()),
        C::ExpectationMatrix | C::VarianceMatrix | C::CrossCovarianceMatrix => {
            super::symbolic_multivariate::shape(e)
        }
        _ => return None,
    })
}
