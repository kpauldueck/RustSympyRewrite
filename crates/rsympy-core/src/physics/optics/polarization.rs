//! `sympy.physics.optics.polarization`: Jones and Stokes vectors and the
//! matrices of polarizers.

use crate::parsing::eval::Args;
use crate::parsing::pyobj::Obj;
use crate::physics::pyval::{V, args, call, f, or, v};

fn matrix<const N: usize>(items: [V; N]) -> V {
    f("Matrix", args![items.to_vec()])
}

fn rows<const M: usize, const N: usize>(rows: [[V; N]; M]) -> V {
    let rows: Vec<Vec<V>> = rows.iter().map(|r| r.to_vec()).collect();
    f("Matrix", args![rows])
}

fn i() -> V {
    v(crate::numbers::s::imaginary_unit())
}

fn sqrt(x: &V) -> V {
    f("sqrt", args![x])
}
fn sin(x: &V) -> V {
    f("sin", args![x])
}
fn cos(x: &V) -> V {
    f("cos", args![x])
}
fn exp(x: V) -> V {
    f("exp", args![x])
}

/// `phase_retarder(theta, delta)`.
fn phase_retarder(theta: &V, delta: &V) -> V {
    let e = || exp(i() * delta);
    let off = || (1 - e()) * cos(theta) * sin(theta);
    let r = rows([
        [cos(theta).pow(2) + e() * sin(theta).pow(2), off()],
        [off(), sin(theta).pow(2) + e() * cos(theta).pow(2)],
    ]);
    r * exp(-i() * delta / 2)
}

/// The module's functions.
pub(super) fn function(name: &str, mut a: Args) -> Result<Obj, Args> {
    let need = |o: Option<Obj>| V(o.expect("required"));
    let pi = || v(crate::numbers::s::pi());
    Ok(match name {
        "jones_vector" => {
            let [psi, chi] = &a.bind(["psi", "chi"], 2).map(need);
            matrix([
                -i() * sin(chi) * sin(psi) + cos(chi) * cos(psi),
                i() * sin(chi) * cos(psi) + sin(psi) * cos(chi),
            ])
        }
        "stokes_vector" => {
            let [psi, chi, p, i] = a.bind(["psi", "chi", "p", "I"], 2);
            let (psi, chi) = (&need(psi), &need(chi));
            let (p, i) = (V(or(p, 1)), V(or(i, 1)));
            let ip = &i * p;
            matrix([
                i,
                &ip * cos(&(2 * psi)) * cos(&(2 * chi)),
                &ip * sin(&(2 * psi)) * cos(&(2 * chi)),
                &ip * sin(&(2 * chi)),
            ])
        }
        "jones_2_stokes" => {
            let [e] = a.bind(["e"], 1).map(need);
            let e = e.items();
            let [ex, ey] = e.as_slice() else {
                crate::error::raise(
                    crate::error::ErrorKind::ValueError,
                    "another number of values to unpack than 2",
                )
            };
            let abs2 = |x: &V| f("Abs", args![x]).pow(2);
            let cross = || ex * ey.m("conjugate", vec![]);
            matrix([
                abs2(ex) + abs2(ey),
                abs2(ex) - abs2(ey),
                2 * f("re", args![cross()]),
                -2 * f("im", args![cross()]),
            ])
        }
        "linear_polarizer" => {
            let [theta] = a.bind(["theta"], 0);
            let theta = &V(or(theta, 0));
            let off = || sin(theta) * cos(theta);
            rows([[cos(theta).pow(2), off()], [off(), sin(theta).pow(2)]])
        }
        "phase_retarder" => {
            let [theta, delta] = a.bind(["theta", "delta"], 0).map(|o| V(or(o, 0)));
            phase_retarder(&theta, &delta)
        }
        "half_wave_retarder" => {
            let [theta] = a.bind(["theta"], 1).map(need);
            phase_retarder(&theta, &pi())
        }
        "quarter_wave_retarder" => {
            let [theta] = a.bind(["theta"], 1).map(need);
            phase_retarder(&theta, &(pi() / 2))
        }
        "transmissive_filter" => {
            let [t] = &a.bind(["T"], 1).map(need);
            rows([[sqrt(t), v(0)], [v(0), sqrt(t)]])
        }
        "reflective_filter" => {
            let [r] = &a.bind(["R"], 1).map(need);
            rows([[sqrt(r), v(0)], [v(0), -sqrt(r)]])
        }
        "mueller_matrix" => {
            let [j] = &a.bind(["J"], 1).map(need);
            let a = rows([
                [v(1), v(0), v(0), v(1)],
                [v(1), v(0), v(0), v(-1)],
                [v(0), v(1), v(1), v(0)],
                [v(0), -i(), i(), v(0)],
            ]);
            let product = call(
                "sympy.physics.quantum.tensorproduct.TensorProduct",
                args![j, j.m("conjugate", vec![])],
                vec![],
            );
            f(
                "simplify",
                args![&a * product * a.m("inv", vec![])],
            )
        }
        "polarizing_beam_splitter" => {
            let [tp, rs, ts, rp, phia, phib] =
                a.bind(["Tp", "Rs", "Ts", "Rp", "phia", "phib"], 0);
            let [tp, rs] = [tp, rs].map(|o| V(or(o, 1)));
            let [ts, rp, phia, phib] = [ts, rp, phia, phib].map(|o| V(or(o, 0)));
            rows([
                [sqrt(&tp), v(0), i() * sqrt(&rp), v(0)],
                [
                    v(0),
                    sqrt(&ts),
                    v(0),
                    -i() * sqrt(&rs) * exp(i() * phia),
                ],
                [i() * sqrt(&rp), v(0), sqrt(&tp), v(0)],
                [
                    v(0),
                    -i() * sqrt(&rs) * exp(i() * phib),
                    v(0),
                    sqrt(&ts),
                ],
            ])
        }
        _ => return Err(a),
    }
    .0)
}
