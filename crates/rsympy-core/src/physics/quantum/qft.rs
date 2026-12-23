//! `sympy.physics.quantum.qft`: the quantum Fourier transform.

use super::gate::{gate_eval_args, nqubits_option, qapply, quantum_error, to_i64};
use super::matrixutils::{check_format, dense, eye, tensor_product};
use super::{Module, Options, construct, format_of, items, objs, option, qexpr, text_value};
use crate::expr::Expr;
use crate::functions::misc::sqrt;
use crate::generated::ClassId as C;
use crate::numbers::{py_eq, s};
use crate::ops;
use crate::parsing::Obj;
use crate::parsing::eval::{Args, sympify_expr};
use crate::parsing::matobj::wrap;

pub(super) static MODULE: Module = Module {
    name: "qft",
    method,
    class_method,
    ..Module::NONE
};

fn int(i: i64) -> Expr {
    Expr::integer(i)
}

fn mul(v: &[&Expr]) -> Expr {
    v[1..].iter().fold(v[0].clone(), |a, b| ops::mul(&a, b))
}

fn class_method(class: &str, name: &str, cls: C, a: &Args) -> Option<Obj> {
    Some(match (class, name) {
        ("RkGate", "__new__") => {
            if a.pos.len() != 2 {
                quantum_error("Rk gates only take two arguments");
            }
            // For small k, Rk gates simplify to other gates
            let k = sympify_expr(&a.pos[1]);
            for (n, simple) in [(1, C::ZGate), (2, C::PhaseGate), (3, C::TGate)] {
                if py_eq(&k, &int(n)) {
                    let target = super::args(vec![a.pos[0].clone()], &vec![]);
                    return Some(super::construct_with(simple, &target));
                }
            }
            Obj::Expr(crate::construct::raw(cls, qexpr::qsympify_sequence(&a.pos)))
        }
        // Gate._eval_args assumes that args is all targets
        ("RkGate", "_eval_args") => {
            Obj::tuple(objs(&qexpr::qsympify_sequence(&items(a.pos.first()?))))
        }
        ("Fourier", "_eval_args") => {
            let v = items(a.pos.first()?);
            let [start, finish] = v.as_slice() else {
                quantum_error("QFT/IQFT only takes two arguments");
            };
            if crate::relational::ge(&sympify_expr(start), &sympify_expr(finish)).truthy() {
                quantum_error("Start must be smaller than finish");
            }
            Obj::tuple(objs(&gate_eval_args(&v)))
        }
        _ => return None,
    })
}

fn method(class: &str, name: &str, e: &Expr, a: &Args) -> Option<Obj> {
    let other = |cls| Obj::Expr(construct(cls, e.args()));
    let bounds = || (to_i64(e.arg(0)), to_i64(e.arg(1)));
    let two_pi_i = |k: i64| mul(&[&int(k), &s::pi(), &s::imaginary_unit()]);
    let exp = |angle: Expr| Obj::Expr(crate::functions::exp(&ops::div(&angle, &size(e))));
    Some(match (class, name) {
        ("RkGate", "k") => Obj::Expr(e.arg(1).clone()),
        ("RkGate", "targets") => Obj::tuple(objs(&e.args()[..1])),
        ("RkGate", "gate_name_plot") => Obj::str(&format!(
            "${}_{}$",
            text_value(e, "gate_name_latex"),
            e.arg(1)
        )),
        ("RkGate", "get_target_matrix") => {
            if let Some(Obj::Str(f)) = a.pos.first().or_else(|| option(&a.kw, "format"))
                && &**f != "sympy"
            {
                super::not_implemented(format!("Invalid format for the R_k gate: '{f}'"));
            }
            let k = e.arg(1);
            let sign = crate::functions::call(C::Sign, vec![k.clone()]);
            let angle = mul(&[&sign, &int(2), &s::pi(), &s::imaginary_unit()]);
            let angle = ops::div(&angle, &ops::pow(&int(2), &ops::abs(k)));
            let last = crate::functions::exp(&angle);
            wrap(dense(2, 2, vec![s::one(), s::zero(), s::zero(), last]))
        }
        ("Fourier", "_represent_default_basis") => {
            super::call(e, "_represent_ZGate", vec![Obj::None], &a.kw)
        }
        ("Fourier", "_represent_ZGate") => represent(e, &a.kw),
        ("Fourier", "targets") => {
            let i = |n| super::gate::to_i64(e.arg(n));
            Obj::PyRange(i(0), i(1), 1)
        }
        ("Fourier", "min_qubits") => Obj::Expr(e.arg(1).clone()),
        ("Fourier", "size") => Obj::Expr(size(e)),
        ("Fourier", "omega") => Obj::Expr(crate::symbol::symbol("omega")),
        ("QFT", "omega") => exp(two_pi_i(2)),
        ("IQFT", "omega") => exp(two_pi_i(-2)),
        ("QFT", "_eval_inverse") => other(C::IQFT),
        ("IQFT", "_eval_inverse") => other(C::QFT),
        ("QFT", "decompose") => Obj::Expr(decompose(bounds())),
        ("IQFT", "decompose") => Obj::Expr(inverse_decompose(bounds())),
        ("QFT", "_apply_operator_Qubit") => {
            let circuit = decompose(bounds());
            Obj::Expr(qapply(&ops::mul(&circuit, a.pos[0].as_expr()?)))
        }
        _ => return None,
    })
}

/// `2**(finish - start)`.
fn size(e: &Expr) -> Expr {
    ops::pow(&int(2), &ops::sub(e.arg(1), e.arg(0)))
}

/// `Fourier._represent_ZGate(basis, **options)`.
fn represent(e: &Expr, options: &Options) -> Obj {
    check_format(&format_of(options));
    let nqubits = nqubits_option(e, options);
    let (start, finish) = (to_i64(e.arg(0)), to_i64(e.arg(1)));
    let omega = super::expr(super::gate::attribute(e, "omega"));
    // Make a matrix that has the basic Fourier Transform Matrix
    let size = 1i64 << (finish - start);
    let root = sqrt(&int(size), None);
    let mut flat = Vec::new();
    for j in 0..size {
        for i in 0..size {
            flat.push(ops::div(&ops::pow(&omega, &int(i * j % size)), &root));
        }
    }
    let mut m = dense(size as usize, size as usize, flat);
    // Embed the FT Matrix in a higher space, if necessary
    if start != 0 {
        m = tensor_product(&[eye(1 << start), m]);
    }
    if finish < nqubits {
        m = tensor_product(&[m, eye(1 << (nqubits - finish))]);
    }
    wrap(m)
}

fn swaps(mut circuit: Expr, (start, finish): (i64, i64)) -> Expr {
    for i in 0..(finish - start) / 2 {
        let swap = construct(C::SwapGate, &[int(i + start), int(finish - i - 1)]);
        circuit = ops::mul(&swap, &circuit);
    }
    circuit
}

/// `CGate(level - i - 1, RkGate(level, k))*circuit`.
fn controlled(level: i64, i: i64, k: i64, circuit: &Expr) -> Expr {
    let gate = construct(C::RkGate, &[int(level), int(k)]);
    ops::mul(&construct(C::CGate, &[int(level - i - 1), gate]), circuit)
}

fn hadamard(level: i64, circuit: &Expr) -> Expr {
    ops::mul(&construct(C::HadamardGate, &[int(level)]), circuit)
}

/// `QFT.decompose()`.
fn decompose((start, finish): (i64, i64)) -> Expr {
    let mut circuit = s::one();
    for level in (start..finish).rev() {
        circuit = hadamard(level, &circuit);
        for i in 0..level - start {
            circuit = controlled(level, i, i + 2, &circuit);
        }
    }
    swaps(circuit, (start, finish))
}

/// `IQFT.decompose()`.
fn inverse_decompose((start, finish): (i64, i64)) -> Expr {
    let mut circuit = swaps(s::one(), (start, finish));
    for level in start..finish {
        for i in (0..level - start).rev() {
            circuit = controlled(level, i, -i - 2, &circuit);
        }
        circuit = hadamard(level, &circuit);
    }
    circuit
}
