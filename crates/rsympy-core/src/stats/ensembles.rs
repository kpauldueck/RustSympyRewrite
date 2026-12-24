//! `sympy.stats.random_matrix` and `random_matrix_models`: the Gaussian and
//! circular ensembles.

use super::matrix::random_matrix_symbol;
use super::mx;
use super::rv;
use super::stochastic::{f1, indexed, int};
use crate::concrete::{Limit, integral, product, sum};
use crate::construct::raw;
use crate::containers::tuple;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::functions::{Hints, exp, lambda};
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::parsing::eval::type_error;
use crate::symbol::{dummy, symbol};

fn doit(e: &Expr) -> Expr {
    e.doit(&Hints::default())
}

fn half(e: &Expr) -> Expr {
    ops::div(e, &int(2))
}

fn gamma(e: &Expr) -> Expr {
    f1(C::Gamma, e)
}

fn limits(i: &Expr, a: Expr, b: &Expr) -> [Limit; 1] {
    [Limit::Seq(vec![Some(i.clone()), Some(a), Some(b.clone())])]
}

/// `cls(sym, dim)` for a model.
pub(crate) fn model(cls: C, sym: &Expr, dim: &Expr) -> Expr {
    if dim.is_integer() == Some(false) {
        raise(
            ErrorKind::ValueError,
            "Dimension of the random matrices must be integers",
        );
    }
    raw(cls, vec![sym.clone(), dim.clone()])
}

/// `RandomMatrixPSpace(sym, model=model)`.
pub(crate) fn pspace(sym: &Expr, model: Option<&Expr>) -> Expr {
    let mut args = vec![sym.clone()];
    args.extend(model.cloned());
    raw(C::RandomMatrixPSpace, args)
}

/// `GaussianUnitaryEnsemble(sym, dim)` and the like, by the class of their
/// model.
pub(crate) fn ensemble(cls: C, sym: &Expr, dim: &Expr) -> Expr {
    let model = model(cls, sym, dim);
    random_matrix_symbol(sym, dim, dim, &pspace(sym, Some(&model)))
}

fn is_circular(m: &Expr) -> bool {
    matches!(
        m.cls(),
        C::CircularEnsembleModel
            | C::CircularUnitaryEnsembleModel
            | C::CircularOrthogonalEnsembleModel
            | C::CircularSymplecticEnsembleModel
    )
}

/// `model.normalization_constant`.
pub(crate) fn normalization_constant(m: &Expr) -> Expr {
    let n = m.arg(1);
    let over = |scale: &Expr| {
        let h = mx::matrix_symbol("_H", n, n);
        let tr = mx::trace_node(&mx::pow(&h, &int(2)));
        integral(&exp(&ops::mul(scale, &tr)), &[])
    };
    match m.cls() {
        C::GaussianUnitaryEnsembleModel => ops::mul(
            &ops::pow(&int(2), &half(n)),
            &ops::pow(&s::pi(), &half(&ops::pow(n, &int(2)))),
        ),
        C::GaussianOrthogonalEnsembleModel => over(&ops::div(&ops::neg(n), &int(4))),
        C::GaussianSymplecticEnsembleModel => over(&ops::neg(n)),
        _ => raise(
            ErrorKind::AttributeError,
            "no attribute 'normalization_constant'",
        ),
    }
}

/// `model.density(expr)`.
pub(crate) fn density(m: &Expr, expr: &Expr) -> Expr {
    if is_circular(m) {
        raise(
            ErrorKind::NotImplementedError,
            "Support for Haar measure hasn't been implemented yet",
        );
    }
    let n = m.arg(1);
    let scale = match m.cls() {
        C::GaussianUnitaryEnsembleModel => half(&ops::neg(n)),
        C::GaussianOrthogonalEnsembleModel => ops::div(&ops::neg(n), &int(4)),
        C::GaussianSymplecticEnsembleModel => ops::neg(n),
        _ => return rv::density_node(expr, None),
    };
    let z = normalization_constant(m);
    let h = random_matrix_symbol(&symbol("H"), n, n, &pspace(&symbol("P"), Some(m)));
    let tr = mx::trace_node(&mx::pow(&h, &int(2)));
    let body = ops::div(&exp(&ops::mul(&scale, &tr)), &z);
    lambda::call(&lambda::lambda(&h, &body), std::slice::from_ref(expr))
}

/// `tuple(ArrayComprehension(base[i], (i, 1, n)).doit())`.
fn eigenvalues(base: &Expr, n: &Expr) -> Expr {
    let Some(n) = n.as_int().and_then(rsympy_num::Int::as_i64) else {
        type_error("'ArrayComprehension' object is not iterable")
    };
    if n < 1 {
        not_ported("an ensemble of matrices without rows");
    }
    tuple((1..=n).map(|i| indexed(base, &int(i))).collect())
}

fn index_dummy(name: &str, positive: bool) -> Expr {
    let facts = [(Fact::Integer, true), (Fact::Positive, true)];
    dummy(Some(name), &facts[..if positive { 2 } else { 1 }])
}

/// `self._compute_normalization_constant(beta, n)`.
fn gaussian_constant(beta: &Expr, n: &Expr) -> Expr {
    let j = index_dummy("j", true);
    let prod_term = ops::div(
        &gamma(&ops::add(&int(1), &half(&ops::mul(beta, &j)))),
        &gamma(&ops::add(&s::one(), &half(beta))),
    );
    let term1 = doit(&product(&prod_term, &limits(&j, s::one(), n)));
    let bn = ops::mul(beta, n);
    // (2/(beta*n))**(beta*n*(n - 1)/4 + n/2)
    let power = ops::div(&ops::mul(&bn, &ops::sub(n, &int(1))), &int(4));
    let term2 = ops::pow(&ops::div(&int(2), &bn), &ops::add(&power, &half(n)));
    let term3 = ops::pow(&ops::mul(&int(2), &s::pi()), &half(n));
    ops::mul(&ops::mul(&term1, &term2), &term3)
}

/// `GaussianEnsembleModel._compute_joint_eigen_distribution(beta)`.
fn gaussian_joint(m: &Expr, beta: &Expr) -> Expr {
    let n = m.arg(1);
    let z = gaussian_constant(beta, n);
    let l = raw(C::IndexedBase, vec![symbol("l")]);
    let i = index_dummy("i", true);
    let j = index_dummy("j", true);
    let k = index_dummy("k", true);
    let at = |i: &Expr| indexed(&l, i);
    let squares = doit(&sum(&ops::pow(&at(&k), &int(2)), &limits(&k, s::one(), n)));
    let term1 = exp(&ops::mul(&half(&ops::neg(n)), &squares));
    let diff = f1(C::Abs, &ops::sub(&at(&j), &at(&i)));
    let inner = product(
        &ops::pow(&diff, beta),
        &limits(&j, ops::add(&i, &int(1)), n),
    );
    let inner = doit(&lambda::call(
        &lambda::lambda(&i, &inner),
        std::slice::from_ref(&i),
    ));
    let end = ops::sub(n, &int(1));
    let term2 = doit(&product(&inner, &limits(&i, s::one(), &end)));
    let syms = eigenvalues(&l, n);
    lambda::lambda(&syms, &ops::div(&ops::mul(&term1, &term2), &z))
}

/// `CircularEnsembleModel._compute_joint_eigen_distribution(beta)`.
fn circular_joint(m: &Expr, beta: &Expr) -> Expr {
    let n = m.arg(1);
    let two_pi = ops::mul(&int(2), &s::pi());
    let one_plus = |e: &Expr| gamma(&ops::add(e, &int(1)));
    let z = ops::mul(
        &ops::pow(&two_pi, n),
        &ops::div(
            &one_plus(&half(&ops::mul(beta, n))),
            &ops::pow(&one_plus(&half(beta)), n),
        ),
    );
    let t = raw(C::IndexedBase, vec![symbol("t")]);
    index_dummy("i", false);
    let j = index_dummy("j", false);
    let k = index_dummy("k", false);
    let syms = eigenvalues(&t, n);
    let phase = |i: &Expr| exp(&ops::mul(&s::imaginary_unit(), &indexed(&t, i)));
    let diff = f1(C::Abs, &ops::sub(&phase(&k), &phase(&j)));
    let inner = doit(&product(
        &ops::pow(&diff, beta),
        &limits(&j, ops::add(&k, &int(1)), n),
    ));
    let end = ops::sub(n, &int(1));
    let f = doit(&product(&inner, &limits(&k, s::one(), &end)));
    lambda::lambda(&syms, &ops::div(&f, &z))
}

/// `mat.pspace.model`, of a RandomMatrixSymbol.
fn model_of(mat: &Expr) -> Expr {
    if !rv::is_random_symbol(mat) {
        raise(ErrorKind::AttributeError, "no attribute 'pspace'");
    }
    let ps = rv::pspace_of(mat);
    if !ps.is_cls(C::RandomMatrixPSpace) {
        raise(ErrorKind::AttributeError, "no attribute 'model'");
    }
    super::matrix::model(ps)
}

/// `joint_eigen_distribution(mat)`.
pub(crate) fn joint_eigen_distribution(mat: &Expr) -> Expr {
    if !mat.is_cls(C::RandomMatrixSymbol) {
        raise(ErrorKind::ValueError, "is not of type, RandomMatrixSymbol.");
    }
    model_joint_eigen(&model_of(mat))
}

/// `model.joint_eigen_distribution()`.
pub(crate) fn model_joint_eigen(m: &Expr) -> Expr {
    match m.cls() {
        C::GaussianUnitaryEnsembleModel => gaussian_joint(m, &int(2)),
        C::GaussianOrthogonalEnsembleModel => gaussian_joint(m, &int(1)),
        C::GaussianSymplecticEnsembleModel => gaussian_joint(m, &int(4)),
        C::CircularUnitaryEnsembleModel => circular_joint(m, &int(2)),
        C::CircularOrthogonalEnsembleModel => circular_joint(m, &int(1)),
        C::CircularSymplecticEnsembleModel => circular_joint(m, &int(4)),
        _ => raise(
            ErrorKind::AttributeError,
            "no attribute 'joint_eigen_distribution'",
        ),
    }
}

/// `level_spacing_distribution(mat)`.
pub(crate) fn level_spacing_distribution(mat: &Expr) -> Expr {
    model_level_spacing(&model_of(mat))
}

/// `model.level_spacing_distribution()`.
pub(crate) fn model_level_spacing(model: &Expr) -> Expr {
    let pi = s::pi();
    let x = dummy(Some("s"), &[]);
    let square = ops::pow(&x, &int(2));
    // scale * s**power * exp(rate*s**2)
    let body = |scale: Expr, power: i64, rate: Expr| {
        let e = ops::mul(&scale, &if power == 1 { x.clone() } else { x.powi(power) });
        ops::mul(&e, &exp(&ops::mul(&rate, &square)))
    };
    let f = match model.cls() {
        C::GaussianUnitaryEnsembleModel => {
            body(ops::div(&int(32), &pi.powi(2)), 2, ops::div(&int(-4), &pi))
        }
        C::GaussianOrthogonalEnsembleModel => body(half(&pi), 1, ops::div(&ops::neg(&pi), &int(4))),
        C::GaussianSymplecticEnsembleModel => body(
            ops::div(&int(2).powi(18), &ops::mul(&int(3).powi(6), &pi.powi(3))),
            4,
            ops::div(&int(-64), &ops::mul(&int(9), &pi)),
        ),
        _ => raise(
            ErrorKind::AttributeError,
            "no attribute 'level_spacing_distribution'",
        ),
    };
    lambda::lambda(&x, &f)
}

/// `JointEigenDistribution(mat)`.
pub(crate) fn joint_eigen_of_matrix(mat: &Expr) -> Expr {
    let eigenvals = mx::eigenvals(mat);
    if !eigenvals.iter().all(rv::is_random) {
        raise(
            ErrorKind::ValueError,
            "Eigen values do not have any random expression, joint distribution cannot be \
             generated.",
        );
    }
    super::joint::joint_distribution(C::JointDistributionHandmade, eigenvals)
}
