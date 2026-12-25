//! `sympy.physics.quantum.grover`: Grover's search. `OracleGate` holds a
//! Python function, by its number in `pyrun::nodes`.

use super::gate::{attribute, quantum_error, to_i64};
use super::qubit::int_qubit;
use super::{Module, expr, items, objs, qexpr};
use crate::error::not_ported;
use crate::expr::{Data, Expr};
use crate::functions::misc::sqrt;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::parsing::Obj;
use crate::parsing::ast::Kind;
use crate::parsing::eval::{Args, type_error};
use crate::parsing::pyrun::class_nodes;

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
        ("OracleGateFunction", "__new__") => Some(Obj::Expr(oracle_function(a.pos.first()?))),
        ("OracleGate", "_eval_args") => {
            let v = items(a.pos.first()?);
            let [n, f] = v.as_slice() else {
                quantum_error(
                    "Insufficient/excessive arguments to Oracle.  Please supply the number of \
                     qubits and an unknown function.",
                );
            };
            let n = qexpr::qsympify_sequence(std::slice::from_ref(n)).remove(0);
            if !n.is_Integer() {
                type_error(format!("Integer expected, got: {n}"));
            }
            let f = match f {
                Obj::Expr(f) if f.is_cls(C::OracleGateFunction) => f.clone(),
                f => oracle_function(f),
            };
            Some(Obj::tuple(objs(&[n, f])))
        }
        ("OracleGate", "_eval_hilbert_space") => {
            let v = items(a.pos.first()?);
            let space = super::construct(C::ComplexSpace, &[int(2)]);
            Some(crate::parsing::eval::binop(
                Kind::Pow,
                &Obj::Expr(space),
                &v[0],
            ))
        }
        _ => None,
    },
    function,
    ..Module::NONE
};

/// `OracleGateFunction(function)`.
pub(crate) fn oracle_function(f: &Obj) -> Expr {
    if !f.callable() {
        type_error("Callable expected");
    }
    Expr::make(
        C::OracleGateFunction,
        Data::Function(class_nodes::keep(f)),
        vec![],
    )
}

/// `e.function`.
pub(crate) fn function_of(e: &Expr) -> Obj {
    match e.data() {
        Data::Function(id) => class_nodes::kept(*id),
        _ => unreachable!("only made by oracle_function"),
    }
}

/// `gate.search_function(state)`.
fn found(gate: &Expr, state: &Expr) -> bool {
    let state = vec![Obj::Expr(state.clone())];
    crate::parsing::eval::call(&function_of(gate.arg(1)), state, vec![]).truthy()
}

/// `apply_grover(oracle, nqubits, iterations)`.
fn apply_grover(oracle: &Obj, nqubits: &Obj, iterations: Option<Obj>) -> Expr {
    let n = to_i64(&expr(nqubits.clone()));
    if n <= 0 {
        quantum_error(format!(
            "Grover's algorithm needs nqubits > 0, received {n} qubits"
        ));
    }
    let iterations = match iterations {
        None | Some(Obj::None) => {
            let quarter = ops::div(&s::pi(), &int(4));
            let v = ops::mul(&root(n), &quarter);
            crate::functions::call(C::Floor, vec![v])
        }
        Some(o) => expr(o),
    };
    let args = super::plain_args(vec![nqubits.clone(), oracle.clone()]);
    let v = expr(super::construct_with(C::OracleGate, &args));
    (0..to_i64(&iterations)).fold(superposition_basis(n), |iterated, _| {
        super::qapply::qapply(&grover_iteration(&iterated, &v), &vec![])
    })
}

/// `grover_iteration(qstate, oracle)`.
fn grover_iteration(qstate: &Expr, oracle: &Expr) -> Expr {
    let n = expr(attribute(oracle, "nqubits"));
    let wgate = super::construct(C::WGate, &[n]);
    ops::mul(&ops::mul(&wgate, oracle), qstate)
}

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
        ("OracleGateFunction", "__call__") => {
            crate::parsing::eval::call(&function_of(e), a.pos.clone(), a.kw.clone())
        }
        // (called, it is what the property gives that is called)
        ("OracleGate", "search_function") if !a.pos.is_empty() => {
            crate::parsing::eval::call(&function_of(e.arg(1)), a.pos.clone(), a.kw.clone())
        }
        ("OracleGate", "search_function") => Obj::Expr(e.arg(1).clone()),
        ("OracleGate", "targets") => {
            let v = (0..to_i64(e.arg(0))).map(int).collect();
            Obj::Expr(crate::construct::raw(C::Tuple, v))
        }
        ("OracleGate", "_apply_operator_Qubit") => {
            let qubits = expr(a.pos[0].clone());
            let (n, given) = (
                expr(attribute(e, "nqubits")),
                expr(attribute(&qubits, "nqubits")),
            );
            if n != given {
                quantum_error(format!("OracleGate operates on {n} qubits, got: {given}"));
            }
            // If function returns 1 on qubits
            // return the negative of the qubits (flip the sign)
            Obj::Expr(if found(e, &qubits) {
                ops::neg(&qubits)
            } else {
                qubits
            })
        }
        ("OracleGate", "_represent_ZGate") => {
            let n = to_i64(&expr(attribute(e, "nqubits")));
            if !(0..12).contains(&n) {
                not_ported("a matrix for so many qubits");
            }
            let nbasis = 1i64 << n; // compute it only once
            let size = vec![Obj::Int(nbasis.into())];
            let matrix = super::call_path("sympy.matrices.dense.eye", false, size);
            // Flip the sign given the output of the oracle function
            for i in 0..nbasis {
                if found(e, &int_qubit(i, n)) {
                    super::set_item(&matrix, i, i, s::negative_one());
                }
            }
            matrix
        }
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
            Obj::Expr(grover_iteration(&expr(qstate?), &expr(oracle?)))
        }
        "apply_grover" => {
            let [oracle, n, iterations] = a.bind(["oracle", "nqubits", "iterations"], 2);
            Obj::Expr(apply_grover(&oracle?, &n?, iterations))
        }
        _ => return None,
    })
}
