//! `sympy.physics.optics.gaussopt`: Gaussian optics.

use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::parsing::eval::Args;
use crate::parsing::pyobj::Obj;
use crate::physics::pyval::{V, args, f, or, sympify, v};

fn pi() -> V {
    v(crate::numbers::s::pi())
}

fn sqrt(x: V) -> V {
    f("sqrt", args![x])
}

/// `BeamParameter.__new__`.
pub(super) fn new_beam(mut a: Args) -> Obj {
    let [wavelen, z, z_r, w, n] = a.bind(["wavelen", "z", "z_r", "w", "n"], 2);
    let given = |o: Option<Obj>| o.filter(|o| !matches!(o, Obj::None));
    let wavelen = sympify(&wavelen.expect("required"));
    let z = sympify(&z.expect("required"));
    let n = sympify(&or(n, 1));
    let z_r = match (given(z_r), given(w)) {
        (Some(z_r), None) => sympify(&z_r),
        (None, Some(w)) => waist2rayleigh(&sympify(&w), &wavelen, &n),
        (None, None) => raise(ErrorKind::ValueError, "Must specify one of w and z_r."),
        // (it stays what was given)
        (Some(z_r), Some(_)) => V(z_r),
    };
    let args = [wavelen, z, z_r, n].iter().map(V::expr).collect();
    Obj::Expr(crate::construct::raw(C::BeamParameter, args))
}

/// The properties of a `BeamParameter`.
pub(super) fn attribute(e: &Expr, name: &str) -> Option<Obj> {
    let own = |name: &str| V(attribute(e, name).expect("a property of a BeamParameter"));
    Some(
        match name {
            "wavelen" => v(e.arg(0)),
            "z" => v(e.arg(1)),
            "z_r" => v(e.arg(2)),
            "n" => v(e.arg(3)),
            "q" => own("z") + v(crate::numbers::s::imaginary_unit()) * own("z_r"),
            "radius" => own("z") * (1 + (own("z_r") / own("z")).pow(2)),
            "w" => own("w_0") * sqrt(1 + (own("z") / own("z_r")).pow(2)),
            "w_0" => sqrt(own("z_r") / (pi() * own("n")) * own("wavelen")),
            "divergence" => own("wavelen") / pi() / own("w_0"),
            "gouy" => f("atan2", args![own("z"), own("z_r")]),
            "waist_approximation_limit" => 2 * own("wavelen") / pi(),
            _ => return None,
        }
        .0,
    )
}

/// `waist2rayleigh(w, wavelen, n)`.
fn waist2rayleigh(w: &V, wavelen: &V, n: &V) -> V {
    w.pow(2) * n * pi() / wavelen
}

/// `geometric_conj_ab(a, b)`.
fn geometric_conj_ab(a: V, b: V) -> V {
    let infinite = |x: &V| x.attr("is_infinite").is_true();
    if infinite(&a) || infinite(&b) {
        if infinite(&b) { a } else { b }
    } else {
        &a * &b / (&a + &b)
    }
}

/// `gaussian_conj(s_in, z_r_in, f)`.
fn gaussian_conj(s_in: &V, z_r_in: &V, f: &V) -> [V; 3] {
    let s_out = 1 / (-1 / (s_in + z_r_in.pow(2) / (s_in - f)) + 1 / f);
    let d = || (1 - (s_in / f).pow(2)) + (z_r_in / f).pow(2);
    let m = 1 / sqrt(d());
    let z_r_out = z_r_in / d();
    [s_out, z_r_out, m]
}

/// The module's functions.
pub(super) fn function(name: &str, mut a: Args) -> Result<Obj, Args> {
    let need = |o: Option<Obj>| sympify(&o.expect("required"));
    Ok(match name {
        "waist2rayleigh" => {
            let [w, wavelen, n] = a.bind(["w", "wavelen", "n"], 2);
            waist2rayleigh(&need(w), &need(wavelen), &V(or(n, 1)))
        }
        "rayleigh2waist" => {
            let [z_r, wavelen] = a.bind(["z_r", "wavelen"], 2).map(need);
            sqrt(z_r / pi() * wavelen)
        }
        "geometric_conj_ab" => {
            let [x, y] = a.bind(["a", "b"], 2).map(need);
            geometric_conj_ab(x, y)
        }
        "geometric_conj_af" | "geometric_conj_bf" => {
            let [x, f] = a.bind(["a", "f"], 2).map(need);
            -geometric_conj_ab(x, -f)
        }
        "gaussian_conj" => {
            let [s_in, z_r_in, f] = &a.bind(["s_in", "z_r_in", "f"], 3).map(need);
            V(Obj::tuple(
                gaussian_conj(s_in, z_r_in, f).map(|x| x.0).to_vec(),
            ))
        }
        "conjugate_gauss_beams" => {
            let mut b = Args {
                name: a.name.clone(),
                pos: a.pos.clone(),
                kw: vec![],
            };
            for k in ["wavelen", "waist_in", "waist_out"] {
                if let Some(x) = a.take(k) {
                    b.kw.push((k.to_string(), x));
                }
            }
            let [wavelen, waist_in, waist_out] =
                &b.bind(["wavelen", "waist_in", "waist_out"], 3).map(need);
            let m = waist_out / waist_in;
            let z = waist2rayleigh(waist_in, wavelen, &v(1));
            if a.kw.len() != 1 {
                raise(
                    ErrorKind::ValueError,
                    "The function expects only one named argument",
                );
            }
            match a.kw[0].0.as_str() {
                "dist" | "s_in" => raise(
                    ErrorKind::NotImplementedError,
                    "Currently only focal length is supported as a parameter",
                ),
                "f" => {}
                _ => raise(
                    ErrorKind::ValueError,
                    "The functions expects the focal length as a named argument",
                ),
            }
            let f = sympify(&a.kw[0].1);
            let s_in = &f * (1 - sqrt(1 / m.pow(2) - z.pow(2) / f.pow(2)));
            let [s_out, ..] = gaussian_conj(&s_in, &z, &f);
            V(Obj::tuple(args![s_in, s_out, f]))
        }
        _ => return Err(a),
    }
    .0)
}
