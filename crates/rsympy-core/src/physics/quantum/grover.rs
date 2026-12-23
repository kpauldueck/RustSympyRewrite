//! `sympy.physics.quantum.grover`: Grover's search. `OracleGate` holds a
//! Python function, which an expression cannot.

use super::gate::{attribute, quantum_error, to_i64};
use super::qubit::int_qubit;
use super::{Module, expr, items, objs, qexpr};
use crate::error::not_ported;
use crate::expr::Expr;
use crate::functions::misc::sqrt;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::parsing::Obj;
use crate::parsing::eval::{Args, type_error};

pub(super) static MODULE: Module = Module {
    name: "grover",
    method,
    class_method: |class, name, _, a| match (class, name) {
        ("WGate", "_eval_args") => {
            let v = items(a.pos.first()?);
            if v.len() != 1 {
                quantum_error("Insufficient/excessive arguments to W gate.");
            }
            let v = qexpr::qsympify_sequence(&v);
            if !v[0].is_Integer() {
                type_error(format!("Integer expected, got: {}", v[0]));
            }
            Some(Obj::tuple(objs(&v)))
        }
        _ => None,
    },
    function,
    ..Module::NONE
};

fn int(i: i64) -> Expr {
    Expr::integer(i)
}

/// `sqrt(2**n)`.
fn root(n: i64) -> Expr {
    sqrt(&ops::pow(&int(2), &int(n)), None)
}

/// `superposition_basis(nqubits)`.
fn superposition_basis(nqubits: i64) -> Expr {
    if !(0..20).contains(&nqubits) {
        not_ported("superposition_basis of so many qubits");
    }
    let amp = ops::div(&s::one(), &root(nqubits));
    (0..1i64 << nqubits).fold(s::zero(), |sum, n| {
        ops::add(&sum, &ops::mul(&amp, &int_qubit(n, nqubits)))
    })
}

fn method(class: &str, name: &str, e: &Expr, a: &Args) -> Option<Obj> {
    Some(match (class, name) {
        ("WGate", "targets") => {
            let n = to_i64(e.arg(0));
            let v = (0..n).rev().map(int).collect();
            Obj::Expr(crate::construct::raw(C::Tuple, v))
        }
        ("WGate", "_apply_operator_Qubit") => {
            let qubits = expr(a.pos[0].clone());
            let nqubits = to_i64(e.arg(0));
            if qubits.args().len() as i64 != nqubits {
                quantum_error(format!(
                    "WGate operates on {nqubits} qubits, got: {}",
                    qubits.args().len()
                ));
            }
            // See 'Quantum Computer Science' by David Mermin p.92 -> W|a>
            // result: (2/(sqrt(2^n)))|phi> - |a>
            let factor = ops::div(&int(2), &root(nqubits));
            let change_to_basis = ops::mul(&factor, &superposition_basis(nqubits));
            Obj::Expr(ops::sub(&change_to_basis, &qubits))
        }
        _ => return None,
    })
}

fn function(name: &str, a: &Args) -> Option<Obj> {
    let mut a = a.clone();
    Some(match name {
        "superposition_basis" => {
            let [n] = a.bind(["nqubits"], 1);
            Obj::Expr(superposition_basis(to_i64(&expr(n?))))
        }
        "grover_iteration" => {
            let [qstate, oracle] = a.bind(["qstate", "oracle"], 2);
            let oracle = expr(oracle?);
            let n = expr(attribute(&oracle, "nqubits"));
            let wgate = super::construct(C::WGate, &[n]);
            Obj::Expr(ops::mul(&ops::mul(&wgate, &oracle), &expr(qstate?)))
        }
        _ => return None,
    })
}
