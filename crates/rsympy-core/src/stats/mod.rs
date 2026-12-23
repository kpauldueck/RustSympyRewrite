//! `sympy.stats`.

pub(crate) mod crv_types;
pub(crate) mod deps;
pub(crate) mod distribution;
pub(crate) mod drv_types;
pub(crate) mod routes;
pub(crate) mod value;
pub(crate) mod rv {
    use super::value::V;
    pub(crate) fn cdf_of_new(_c: crate::generated::ClassId, _a: Vec<V>, _x: V) -> V {
        todo!()
    }
}
