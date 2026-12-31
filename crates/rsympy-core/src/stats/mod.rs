//! `sympy.stats`.
//!
//! [`rv`] holds the base classes and the generic operators; everything a
//! probability space, a domain or a distribution does by overriding a method
//! goes through the traits [`rv::PSpaceOps`], [`rv::DomainOps`] and
//! [`rv::DistributionOps`], which the modules below implement for their
//! classes. The names, methods and attributes the evaluator sees are in
//! `routes.rs` (what is common) and `routes_<module>.rs`.

pub(crate) mod compound;
pub(crate) mod crv;
pub(crate) mod crv_types;
pub(crate) mod deps;
pub(crate) mod distribution;
pub(crate) mod drv;
pub(crate) mod drv_types;
pub(crate) mod ensembles;
pub(crate) mod error_prop;
pub(crate) mod frv;
pub(crate) mod frv_types;
pub(crate) mod joint;
pub(crate) mod joint_types;
pub(crate) mod matrix;
pub(crate) mod mx;
pub(crate) mod routes;
pub(crate) mod routes_compound;
pub(crate) mod routes_crv;
pub(crate) mod routes_drv;
pub(crate) mod routes_frv;
pub(crate) mod routes_joint;
pub(crate) mod routes_matrix;
pub(crate) mod routes_stochastic;
pub(crate) mod routes_symbolic;
pub(crate) mod rv;
pub(crate) mod rv_interface;
pub(crate) mod stochastic;
pub(crate) mod symbolic_multivariate;
pub(crate) mod symbolic_probability;
pub(crate) mod value;
