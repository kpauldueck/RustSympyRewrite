//! `sympy.polys`, the part that works with expressions: the domains of
//! coefficients ([`constructor`], [`domains`]), the options, [`Poly`] and
//! the functions of `polytools`. The algorithms are in the crate
//! `rsympy-poly`.

pub mod agca;
pub mod algebraicnumber;
pub mod constructor;
pub mod dispersion;
pub mod distributedmodules;
pub mod dmf;
pub mod dmp;
pub mod domains;
pub mod galoisgroups;
mod generated_resolvents;
pub mod groebner;
pub mod linear;
pub mod matrices;
pub mod numberfields;
pub mod old_rings;
pub mod options;
pub mod partfrac;
pub mod poly;
pub mod polyfuncs;
pub mod polyroots;
pub mod polytools;
pub mod polyutils;
pub mod puiseux;
pub mod quintic;
pub(crate) mod ratfunc;
pub mod rationaltools;
pub mod ring_series;
pub mod rootoftools;
pub mod roots;
pub mod solvers;
pub mod specialpolys;
pub mod subresultants_qq_zz;
pub(crate) mod zero_test;

pub use dmp::DMP;
pub use poly::{Poly, PolyOr};

/// `sympy.polys.polyconfig.setup(key, value)`, the value as text; `false`
/// for a key that is not here. `ctx::reset` goes back to the defaults.
pub fn configure(key: &str, value: &str) -> bool {
    let mut known = true;
    rsympy_poly::config::setup(|c| match key {
        "GROEBNER" => c.groebner = value.into(),
        "GF_FACTOR_METHOD" => c.gf_factor_method = value.into(),
        "GF_IRRED_METHOD" => c.gf_irred_method = value.into(),
        "USE_CYCLOTOMIC_FACTOR" => c.use_cyclotomic_factor = value == "true",
        "USE_HEU_GCD" => c.use_heu_gcd = value == "true",
        "USE_COLLINS_RESULTANT" => c.use_collins_resultant = value == "true",
        "USE_SIMPLIFY_GCD" => c.use_simplify_gcd = value == "true",
        "USE_IRREDUCIBLE_IN_FACTOR" => c.use_irreducible_in_factor = value == "true",
        "EEZ_RESTART_IF_NEEDED" => c.eez_restart_if_needed = value == "true",
        "EEZ_NUMBER_OF_CONFIGS" | "EEZ_NUMBER_OF_TRIES" | "EEZ_MODULUS_STEP" => {
            match (key, value.parse::<u32>()) {
                ("EEZ_NUMBER_OF_CONFIGS", Ok(n)) => c.eez_number_of_configs = n as usize,
                ("EEZ_NUMBER_OF_TRIES", Ok(n)) => c.eez_number_of_tries = n as usize,
                (_, Ok(n)) => c.eez_modulus_step = i64::from(n),
                (_, Err(_)) => known = false,
            }
        }
        _ => known = false,
    });
    known
}
