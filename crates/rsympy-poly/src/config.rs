//! `sympy.polys.polyconfig`: settings of the algorithms, per thread.

use std::cell::RefCell;

/// `_current_config`.
#[derive(Clone, Debug)]
pub struct Config {
    pub use_collins_resultant: bool,
    pub use_simplify_gcd: bool,
    pub use_heu_gcd: bool,
    pub use_irreducible_in_factor: bool,
    pub use_cyclotomic_factor: bool,
    pub eez_restart_if_needed: bool,
    pub eez_number_of_configs: usize,
    pub eez_number_of_tries: usize,
    pub eez_modulus_step: i64,
    pub gf_irred_method: String,
    pub gf_factor_method: String,
    pub groebner: String,
}

impl Default for Config {
    fn default() -> Config {
        Config {
            use_collins_resultant: false,
            use_simplify_gcd: true,
            use_heu_gcd: true,
            use_irreducible_in_factor: false,
            use_cyclotomic_factor: true,
            eez_restart_if_needed: true,
            eez_number_of_configs: 3,
            eez_number_of_tries: 5,
            eez_modulus_step: 2,
            gf_irred_method: "rabin".into(),
            gf_factor_method: "zassenhaus".into(),
            groebner: "buchberger".into(),
        }
    }
}

thread_local! {
    static CONFIG: RefCell<Config> = RefCell::new(Config::default());
}

/// `query(key)`: `query(|c| c.use_heu_gcd)`.
pub fn query<T>(f: impl FnOnce(&Config) -> T) -> T {
    CONFIG.with(|c| f(&c.borrow()))
}

/// `setup(key, value)`.
pub fn setup(f: impl FnOnce(&mut Config)) {
    CONFIG.with(|c| f(&mut c.borrow_mut()));
}
