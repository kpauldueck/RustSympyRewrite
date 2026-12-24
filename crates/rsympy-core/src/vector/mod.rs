//! `sympy.vector`: vectors, dyadics and scalar fields in 3-D coordinate
//! systems.
//!
//! | module | SymPy source |
//! |---|---|
//! | [`basisdependent`] | `basisdependent.py`: sums, multiples, zeros, operators |
//! | [`vector`] | `vector.py`: `Vector`, `BaseVector`, `Cross`, `Dot`, `cross`, `dot` |
//! | [`dyadic`] | `dyadic.py` |
//! | [`scalar`] | `scalar.py`: `BaseScalar` |
//! | [`coordsys`] | `coordsysrect.py`: `CoordSys3D` |
//! | [`orienters`] | `orienters.py` |
//! | [`point`] | `point.py` (`Point`, here `C::VectorPoint`) |
//! | [`del`] | `deloperator.py` |
//! | [`express`] | of `functions.py` what the others call: `express`, `matrix_to_vector`, `_path`; and `operators._get_coord_systems` |
//! | [`functions`] | the rest of `functions.py` |
//! | [`operators`] | `operators.py`: `gradient`, `divergence`, `curl` and their unevaluated classes |
//! | [`parametricregion`], [`implicitregion`] | the regions |
//! | [`integrals`] | `integrals.py` |
//! | [`deps`] | what other packages do not have yet |
//! | [`matrix`] | `ImmutableDenseMatrix` as an expression |
//!
//! Every object is an [`Expr`]. The Python attributes that are no args are
//! computed from the args when asked for (`_sys`, `_origin`,
//! `_parent_rotation_matrix`, ...), or are `Data::Attrs`: the names of a
//! coordinate system, how a base vector prints, and the `_measure_number`
//! and `_components` that a constructor found, which may be written
//! differently from what the args multiply to (`2*(x + y)`).

pub mod basisdependent;
pub mod coordsys;
pub mod del;
pub mod deps;
pub mod dyadic;
pub mod express;
pub mod functions;
pub mod implicitregion;
pub mod integrals;
pub mod matrix;
pub mod operators;
pub mod orienters;
pub mod parametricregion;
pub mod point;
pub(crate) mod pretty;
pub(crate) mod printing;
pub(crate) mod routes;
pub(crate) mod routes_core;
mod routes_fields;
pub mod scalar;
pub(crate) use matrix as tmp_matrix;
#[allow(clippy::module_inception)]
pub mod vector;

pub(crate) use basisdependent::binary;
pub(crate) use printing::{latex, sympyrepr, sympystr};

use crate::error::{ErrorKind, raise};
use crate::expr::{AttrValue, Expr};
use crate::generated::ClassId as C;

/// Whether [`raw_with_attrs`] and [`rebuild`] are for this class.
pub(crate) fn owns(cls: C) -> bool {
    matches!(
        cls,
        C::BaseVector
            | C::VectorAdd
            | C::VectorMul
            | C::VectorZero
            | C::Cross
            | C::Dot
            | C::BaseDyadic
            | C::DyadicAdd
            | C::DyadicMul
            | C::DyadicZero
            | C::BaseScalar
            | C::CoordSys3D
            | C::VectorPoint
            | C::AxisOrienter
            | C::BodyOrienter
            | C::SpaceOrienter
            | C::QuaternionOrienter
            | C::Del
            | C::ParametricRegion
            | C::ImplicitRegion
            | C::ParametricIntegral
            | C::Gradient
            | C::Divergence
            | C::Curl
            | C::Laplacian
    )
}

/// Whether `type(e)(*e.args)` is `e`, attributes included. (A `Lambda` in a
/// coordinate system gets new Dummies, and `2*x*(y + z)` is a measure number
/// that multiplying its factors one by one does not give.)
pub(crate) fn given_by_args(e: &Expr) -> bool {
    use basisdependent as bd;
    let plain = || raw(e.cls(), e.args().to_vec());
    match e.cls() {
        C::CoordSys3D => !matches!(e.arg(1).cls(), C::Lambda | C::IdentityFunction),
        C::VectorMul | C::DyadicMul => bd::measure_number(e) == bd::measure_number(&plain()),
        // (two dicts are equal in any order)
        C::VectorAdd | C::DyadicAdd => {
            let (own, plain) = (bd::components(e), bd::components(&plain()));
            own.iter().count() == plain.iter().count()
                && own.iter().all(|(k, v)| plain.get(k) == Some(v))
        }
        _ => true,
    }
}

/// A node of a class of this package with these args, as `cls(*args)` makes
/// it when the args are already its own.
pub(crate) fn raw(cls: C, args: Vec<Expr>) -> Expr {
    raw_with_attrs(cls, args, vec![])
}

/// [`raw`] with the attributes a recording gives.
pub(crate) fn raw_with_attrs(
    cls: C,
    args: Vec<Expr>,
    attrs: Vec<(&'static str, AttrValue)>,
) -> Expr {
    match cls {
        C::BaseVector => basisdependent::node(cls, args, attrs, None),
        C::VectorAdd | C::VectorMul | C::DyadicAdd | C::DyadicMul => {
            let c = args.iter().all(|a| a.is_commutative() == Some(true));
            basisdependent::node(cls, args, attrs, Some(Some(c)))
        }
        C::BaseScalar | C::CoordSys3D => Expr::make_with_attrs(cls, args, attrs),
        _ => Expr::make(cls, crate::expr::Data::None, args),
    }
}

/// `e.func(*args)`.
pub(crate) fn rebuild(e: &Expr, args: Vec<Expr>) -> Expr {
    use basisdependent::Family;
    let count = || -> ! {
        raise(
            ErrorKind::TypeError,
            format!(
                "{}.__new__() takes another number of arguments",
                e.class_name()
            ),
        )
    };
    match (e.cls(), args.as_slice()) {
        (C::VectorAdd, _) => basisdependent::add(Family::Vector, args),
        (C::DyadicAdd, _) => basisdependent::add(Family::Dyadic, args),
        (C::VectorMul, _) => basisdependent::mul(Family::Vector, args),
        (C::DyadicMul, _) => basisdependent::mul(Family::Dyadic, args),
        (C::VectorZero | C::DyadicZero | C::Del, []) => e.clone(),
        // A rebuilt one has no name of its own but equals the original, which
        // SymPy's cache nearly always gives back instead.
        (C::BaseVector | C::BaseScalar, args) if args == e.args() => e.clone(),
        (C::BaseVector, [i, s]) => vector::base_vector(i, s, None, None),
        (C::BaseScalar, [i, s]) => scalar::base_scalar(i, s, None, None),
        (C::BaseDyadic, [a, b]) => dyadic::base_dyadic(a, b),
        (C::Cross, [a, b]) => vector::cross_node(a, b),
        (C::Dot, [a, b]) => vector::dot_node(a, b),
        (C::VectorPoint, [name, position]) => point::new(&point::name_of(name), position, None),
        (C::VectorPoint, [name, position, parent]) => {
            point::new(&point::name_of(name), position, Some(parent))
        }
        (C::VectorPoint, [name]) => point::new(&point::name_of(name), &vector::zero(), None),
        (C::CoordSys3D, [name, rest @ ..]) if rest.len() <= 2 => {
            coordsys::new(&coordsys::Options {
                transformation: rest.first(),
                parent: rest.get(1),
                ..coordsys::Options::named(&point::name_of(name))
            })
        }
        (C::AxisOrienter, [angle, axis]) => orienters::axis(angle, axis),
        (C::BodyOrienter | C::SpaceOrienter, [a, b, c, order]) => {
            orienters::three_angle(e.cls(), [a, b, c], &point::name_of(order))
        }
        (C::QuaternionOrienter, [a, b, c, d]) => orienters::quaternion([a, b, c, d]),
        (C::ParametricRegion, [definition, bounds @ ..]) => {
            parametricregion::new(definition, bounds)
        }
        (C::ImplicitRegion, [variables, equation]) => implicitregion::new(variables, equation),
        (C::ParametricIntegral, [field, region]) => integrals::parametric_integral(field, region),
        (C::Gradient | C::Divergence | C::Curl | C::Laplacian, [x]) => operators::new(e.cls(), x),
        _ => count(),
    }
}
