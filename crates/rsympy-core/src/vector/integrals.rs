//! `sympy.vector.integrals`.

use crate::compare::{SortKey, default_sort_key, key_lt};
use crate::construct::raw;
use crate::containers::tuple;
use crate::derivative::diff;
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::ops;
use crate::py::PyDict;

use super::coordsys::{self, base_scalars, base_vectors};
use super::express::coord_systems;
use super::functions::simplify;
use super::vector::{self, zero as vector_zero};
use super::{deps, parametricregion};

type Limits = PyDict<Expr, (Expr, Expr)>;

/// `(parameter, lower, upper)` for `integrate`: a KeyError without limits.
fn limit(limits: &Limits, parameter: &Expr) -> Expr {
    let Some((lower, upper)) = limits.get(parameter) else {
        raise(ErrorKind::KeyError, format!("{parameter}"));
    };
    tuple(vec![parameter.clone(), lower.clone(), upper.clone()])
}

/// `ParametricIntegral(field, parametricregion)`.
pub fn parametric_integral(field: &Expr, region: &Expr) -> Expr {
    let coord_set = coord_systems(field);
    let coord_sys = match coord_set.as_slice() {
        [] => coordsys::named("C"),
        [sys] => sys.clone(),
        _ => raise(ErrorKind::ValueError, ""),
    };
    let dimensions = parametricregion::dimensions(region);
    if dimensions == 0 {
        return s::zero();
    }
    let base_vectors = base_vectors(&coord_sys);
    let base_scalars = base_scalars(&coord_sys);
    let definition = parametricregion::definition(region).args();
    let limits = parametricregion::limits(region);
    let parameters = parametricregion::parameters(region);

    let mut parametricfield = field.clone();
    if definition.len() > 3 {
        raise(ErrorKind::IndexError, "tuple index out of range");
    }
    let mut r = vector_zero();
    for (v, d) in base_vectors.iter().zip(definition) {
        r = ops::add(&r, &ops::mul(v, d));
    }
    if !coord_set.is_empty() {
        for (x, d) in base_scalars.iter().zip(definition) {
            parametricfield = parametricfield.subs(x, d);
        }
    }

    let d = |x: &Expr| diff(&r, std::slice::from_ref(x));
    let result = match dimensions {
        1 => {
            let parameter = &parameters[0];
            let r_diff = d(parameter);
            let limit = limit(&limits, parameter);
            let integrand = if parametricfield.is_a(Tag::Vector) {
                vector::dot(&r_diff, &parametricfield)
            } else {
                ops::mul(&vector::magnitude(&r_diff), &parametricfield)
            };
            deps::integrate(&simplify(&integrand), &[limit])
        }
        2 => {
            let order = bounds_case(&parameters, &limits);
            let [u, v] = order.as_slice() else {
                raise(ErrorKind::ValueError, "not two values to unpack");
            };
            let normal_vector = simplify(&vector::cross(&d(u), &d(v)));
            let integrand = if parametricfield.is_a(Tag::Vector) {
                vector::dot(&parametricfield, &normal_vector)
            } else {
                ops::mul(&parametricfield, &vector::magnitude(&normal_vector))
            };
            let integrand = simplify(&integrand);
            deps::integrate(&integrand, &[limit(&limits, u), limit(&limits, v)])
        }
        _ => {
            let variables = bounds_case(&parameters, &limits);
            let coeff = deps::jacobian_det(definition, &variables);
            let integrand = simplify(&ops::mul(&parametricfield, &coeff));
            let l: Vec<Expr> = variables.iter().map(|v| limit(&limits, v)).collect();
            deps::integrate(&integrand, &l)
        }
    };
    if result.is_cls(C::Integral) {
        raw(C::ParametricIntegral, vec![field.clone(), region.clone()])
    } else {
        result
    }
}

/// `ParametricIntegral._bounds_case(parameters, limits)`.
pub fn bounds_case(parameters: &[Expr], limits: &Limits) -> Vec<Expr> {
    let v: Vec<Expr> = limits.iter().map(|(k, _)| k.clone()).collect();
    let mut e = vec![];
    for (i, (p, (lower, upper))) in limits.iter().enumerate() {
        let atoms = [lower, upper].map(|b| b.atoms_where(Expr::is_Atom));
        for (j, q) in v.iter().enumerate() {
            if p != q && atoms.iter().any(|a| a.contains(q)) {
                e.push((i, j));
            }
        }
    }
    if e.is_empty() {
        parameters.to_vec()
    } else {
        topological_sort(&v, e)
    }
}

/// `topological_sort((V, E), key=default_sort_key)`.
fn topological_sort(v: &[Expr], e: Vec<(usize, usize)>) -> Vec<Expr> {
    let keys: Vec<SortKey> = v.iter().map(|x| default_sort_key(x, None)).collect();
    let rank = |i: usize| keys.iter().filter(|k| key_lt(k, &keys[i])).count();
    crate::derivative::topological_sort(v.len(), e, &rank)
        .into_iter()
        .map(|i| v[i].clone())
        .collect()
}

/// `vector_integrate(field, *region)`.
pub fn vector_integrate(field: &Expr, region: &[Expr]) -> Expr {
    if let [region] = region {
        if region.is_cls(C::ParametricRegion) {
            return parametric_integral(field, region);
        }
        if region.is_cls(C::ImplicitRegion) {
            let region = parametricregion::parametric_region_list(region, None).swap_remove(0);
            return vector_integrate(field, &[region]);
        }
        if region.is_instance("sympy.geometry.entity.GeometryEntity") {
            return parametricregion::parametric_region_list(region, None)
                .into_iter()
                .map(|reg| vector_integrate(field, &[reg]))
                .fold(s::zero(), |a, b| ops::add(&a, &b));
        }
    }
    deps::integrate(field, region)
}
