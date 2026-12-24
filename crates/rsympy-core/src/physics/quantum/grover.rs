//! `sympy.physics.quantum.grover`: Grover's search. `OracleGate` holds a
//! Python function, which an expression cannot: an `OracleGateFunction` node
//! has the number of the function in [`FUNCTIONS`].

use std::cell::RefCell;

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
        ("OracleGate", "_eval_args") => {
            let v = items(a.pos.first()?);
            let [n, function] = v.as_slice() else {
                quantum_error("Insufficient/excessive arguments to Oracle.")
            };
            let n = qexpr::qsympify_sequence(std::slice::from_ref(n));
            if !n[0].is_Integer() {
                type_error(format!("Integer expected, got: {}", n[0]));
            }
            let function = match function {
                Obj::Expr(f) if f.is_cls(C::OracleGateFunction) => f.clone(),
                f => oracle_function(f),
            };
            Some(Obj::tuple(objs(&[n[0].clone(), function])))
        }
        ("OracleGate", "_eval_hilbert_space") => {
            let v = items(a.pos.first()?);
            let two = super::construct(C::ComplexSpace, &[int(2)]);
            Some(Obj::Expr(ops::pow(&two, &expr(v[0].clone()))))
        }
        ("OracleGateFunction", "__new__") => {
            let [f] = a.clone().bind(["function"], 1);
            Some(Obj::Expr(oracle_function(&f?)))
        }
        _ => None,
    },
    function,
    ..Module::NONE
};

thread_local! {
    /// The functions of the `OracleGateFunction`s made so far.
    static FUNCTIONS: RefCell<Vec<Obj>> = const { RefCell::new(vec![]) };
}

/// `OracleGateFunction(function)`.
pub(crate) fn oracle_function(f: &Obj) -> Expr {
    if !f.callable() {
        type_error(format!("Callable expected, got: {f:?}"));
    }
    let i = FUNCTIONS.with_borrow_mut(|all| {
        // two of them are equal if their functions are
        let same = |g: &Obj| crate::parsing::eval::is_same_object(f, g);
        all.iter().position(same).unwrap_or_else(|| {
            all.push(f.clone());
            all.len() - 1
        })
    });
    let number = Data::Str(i.to_string().into());
    Expr::make(C::OracleGateFunction, number, vec![])
}

/// `e.function` of an `OracleGateFunction`.
pub(crate) fn python_function(e: &Expr) -> Obj {
    let Data::Str(i) = e.data() else {
        unreachable!("made by oracle_function")
    };
    let i: usize = i.parse().expect("a number");
    FUNCTIONS.with_borrow(|all| all[i].clone())
}

/// `gate.search_function(qubits)`, as a condition.
fn finds(gate: &Expr, qubits: Expr) -> bool {
    let f = python_function(gate.arg(1));
    crate::parsing::eval::call(&f, vec![Obj::Expr(qubits)], vec![]).truthy()
}

/// `apply_grover(oracle, nqubits, iterations)`.
fn apply_grover(oracle: Obj, nqubits: &Expr, iterations: Option<Expr>) -> Expr {
    if ops::le(nqubits, &s::zero()).truthy() {
        quantum_error(format!(
            "Grover's algorithm needs nqubits > 0, received {nqubits} qubits"
        ));
    }
    let n = to_i64(nqubits);
    let iterations = iterations.map_or_else(
        || {
            let quarter = ops::div(&s::pi(), &int(4));
            let x = ops::mul(&root(n), &quarter);
            to_i64(&crate::functions::call(C::Floor, vec![x]))
        },
        |i| to_i64(&i),
    );
    let args = super::plain_args(vec![Obj::Expr(nqubits.clone()), oracle]);
    let v = expr(super::construct_with(C::OracleGate, &args));
    let mut iterated = superposition_basis(n);
    for _ in 0..iterations {
        iterated = grover_iteration(&iterated, &v);
        iterated = super::qapply::qapply(&iterated, &vec![]);
    }
    iterated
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
        ("OracleGate", "search_function") => Obj::Expr(e.arg(1).clone()),
        ("OracleGate", "targets") => {
            let v = (0..to_i64(e.arg(0))).map(int).collect();
            Obj::Expr(crate::construct::raw(C::Tuple, v))
        }
        ("OracleGate", "_apply_operator_Qubit") => {
            let qubits = expr(a.pos[0].clone());
            let nqubits = to_i64(e.arg(0));
            if qubits.args().len() as i64 != nqubits {
                quantum_error(format!(
                    "OracleGate operates on {nqubits} qubits, got: {}",
                    qubits.args().len()
                ));
            }
            // If function returns 1 on qubits
            // return the negative of the qubits (flip the sign)
            Obj::Expr(if finds(e, qubits.clone()) {
                ops::neg(&qubits)
            } else {
                qubits
            })
        }
        ("OracleGate", "_represent_ZGate") => {
            let n = to_i64(e.arg(0));
            let nbasis = 1i64 << n;
            let rows: Vec<Vec<Expr>> = (0..nbasis)
                .map(|i| {
                    let mut row = vec![s::zero(); nbasis as usize];
                    // Flip the sign given the output of the oracle function
                    row[i as usize] = if finds(e, int_qubit(i, n)) {
                        s::negative_one()
                    } else {
                        s::one()
                    };
                    row
                })
                .collect();
            let rows: Vec<&[Expr]> = rows.iter().map(Vec::as_slice).collect();
            super::matrix(&rows)
        }
        ("OracleGateFunction", "__call__") => {
            crate::parsing::eval::call(&python_function(e), a.pos.clone(), a.kw.clone())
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
            let [oracle, nqubits, iterations] = a.bind(["oracle", "nqubits", "iterations"], 2);
            let iterations = iterations.filter(|i| !matches!(i, Obj::None)).map(expr);
            Obj::Expr(apply_grover(oracle?, &expr(nqubits?), iterations))
        }
        _ => return None,
    })
}
