//! The functions whose last argument is a complex number: the nearest double
//! of both parts of what mpmath gives, as in [`super::exact`].

use rsympy_mpf::ctx;
use rsympy_mpf::pynum::{N, to_f64};
use rsympy_mpf::special::call;
use rsympy_mpf::{GammaType, ROUND_FAST, from_float, mpc_gamma, mpc_loggamma, mpc_psi0};
use rsympy_numpy::cmath::C;

use super::NAN;
use super::exact::PRECISION;

/// `scipy.special.name(*reals, z)`; `None` for a function that knows only
/// real numbers.
pub fn complex(name: &str, reals: &[f64], z: C) -> Option<Vec<C>> {
    if let Some(w) = gamma_kind(name, z) {
        return Some(vec![w]);
    }
    let one = match name {
        "erf" => "erf",
        "erfc" => "erfc",
        "expi" => "ei",
        "exp1" => "e1",
        "jv" | "jn" => "besselj",
        "yv" => "bessely",
        "iv" => "besseli",
        "kv" => "besselk",
        "eval_chebyt" => "chebyt",
        "eval_chebyu" => "chebyu",
        "eval_legendre" => "legendre",
        "eval_gegenbauer" => "gegenbauer",
        "eval_genlaguerre" => "laguerre",
        "eval_jacobi" => "jacobi",
        "eval_laguerre" => return Some(vec![nearest("laguerre", &[reals[0], 0.0], z, None)]),
        "sici" => return Some(["si", "ci"].map(|f| nearest(f, &[], z, None)).to_vec()),
        "fresnel" => {
            let both = ["fresnels", "fresnelc"];
            return Some(both.map(|f| nearest(f, &[], z, None)).to_vec());
        }
        "airy" => {
            let all = [
                ("airyai", 0.0),
                ("airyai", 1.0),
                ("airybi", 0.0),
                ("airybi", 1.0),
            ];
            return Some(all.map(|(f, d)| nearest(f, &[], z, Some(d))).to_vec());
        }
        _ => return None,
    };
    Some(vec![nearest(one, reals, z, None)])
}

/// The gamma function and its neighbours, which mpmath has built in.
fn gamma_kind(name: &str, z: C) -> Option<C> {
    let [re, im] = [z.0, z.1].map(|x| from_float(x, 53, ROUND_FAST));
    let z = (re, im);
    let gamma = |kind| mpc_gamma(&z, PRECISION, ROUND_FAST, kind);
    let w = match name {
        "gamma" => gamma(GammaType::Gamma),
        "rgamma" => gamma(GammaType::Reciprocal),
        "loggamma" => mpc_loggamma(&z, PRECISION, ROUND_FAST),
        "psi" | "digamma" => mpc_psi0(&z, PRECISION, ROUND_FAST),
        _ => return None,
    };
    Some(w.map_or((NAN, NAN), |(re, im)| (to_f64(&re), to_f64(&im))))
}

fn nearest(name: &str, reals: &[f64], z: C, more: Option<f64>) -> C {
    ctx::workprec(PRECISION, || {
        let mut args: Vec<N> = reals.iter().map(|x| N::from(*x).conv()).collect();
        args.push(N::C(z.0, z.1).conv());
        args.extend(more.map(|d| N::from(d as i64)));
        match call(name, &args) {
            Some(Ok(v)) => (to_f64(&v.real()), to_f64(&v.imag())),
            _ => (NAN, NAN),
        }
    })
}
