//! What the single-variable distributions of `crv_types` and `drv_types`
//! share: a table from each class to its formulas.

use std::collections::HashMap;
use std::sync::LazyLock;

use super::value::V;
use super::{crv_types, drv_types};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;

/// A subclass of `SingleContinuousDistribution` or
/// `SingleDiscreteDistribution`. `d` is the instance.
pub(crate) trait SingleDistribution: Sync {
    /// `cls._argnames`.
    fn argnames(&self) -> &'static [&'static str];

    /// `d.set`.
    fn set(&self, d: &Expr) -> V;

    /// `cls.check(*args)`: raises `ValueError` for parameters that are
    /// known to be wrong.
    fn check(&self, _args: &[V]) {}

    /// `d.pdf(x)`.
    fn pdf(&self, d: &Expr, x: &V) -> V;

    /// `d._cdf(x)`.
    fn closed_cdf(&self, _d: &Expr, _x: &V) -> Option<V> {
        None
    }

    /// `d._characteristic_function(t)`.
    fn closed_characteristic_function(&self, _d: &Expr, _t: &V) -> Option<V> {
        None
    }

    /// `d._moment_generating_function(t)`.
    fn closed_moment_generating_function(&self, _d: &Expr, _t: &V) -> Option<V> {
        None
    }

    /// `d._quantile(p)`.
    fn closed_quantile(&self, _d: &Expr, _p: &V) -> Option<V> {
        None
    }

    /// `d.expectation(expr, var, evaluate)` of a class that overrides it;
    /// `None` for the answer of its base class.
    fn expectation(&self, _d: &Expr, _expr: &Expr, _var: &Expr, _evaluate: bool) -> Option<V> {
        None
    }
}

/// `args[:N]`, the attributes that `_argnames` names.
fn first<const N: usize, T>(args: &[T]) -> &[T; N] {
    args.first_chunk().unwrap_or_else(|| {
        // NamedArgsMixin.__getattr__: self.args[i]
        raise(ErrorKind::IndexError, "tuple index out of range")
    })
}

/// The parameters of `d`.
pub(crate) fn args<const N: usize>(d: &Expr) -> [V; N] {
    first::<N, _>(d.args()).each_ref().map(V::from)
}

/// The arguments of `cls.check(*args)`.
pub(crate) fn parameters<const N: usize>(args: &[V]) -> &[V; N] {
    <&[V; N]>::try_from(args).unwrap_or_else(|_| {
        raise(
            ErrorKind::TypeError,
            "check() takes another number of arguments",
        )
    })
}

static HEADS: LazyLock<HashMap<usize, &'static dyn SingleDistribution>> = LazyLock::new(|| {
    crv_types::HEADS
        .iter()
        .chain(drv_types::HEADS)
        .map(|(c, h)| (*c as usize, *h))
        .collect()
});

/// The formulas of a class, if it is such a distribution.
pub(crate) fn head(cls: C) -> Option<&'static dyn SingleDistribution> {
    HEADS.get(&(cls as usize)).copied()
}

/// The formulas of `d`'s class.
pub(crate) fn head_of(d: &Expr) -> &'static dyn SingleDistribution {
    head(d.cls()).unwrap_or_else(|| not_ported(format!("{} as a distribution", d.class_name())))
}

/// `cls(*args)` after `cls.check(*args)`, for sympified arguments.
pub(crate) fn checked(cls: C, args: Vec<Expr>) -> Expr {
    let dist = crate::construct::raw(cls, args);
    let args: Vec<V> = dist.args().iter().map(V::from).collect();
    head_of(&dist).check(&args);
    dist
}
