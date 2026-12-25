//! `sympy.physics.quantum.gate`: the gates that act on qubits.

use std::cell::Cell;

use super::matrixcache::get_matrix;
use super::matrixutils::{check_format, eye, tensor_product, to_mat};
use super::{
    Module, Options, Printer, args, call, call_owner, construct, doit, expr, format_of, gate_text,
    hilbert, is, items, not_implemented, objs, option, print, qexpr, text_value,
};
use crate::compare::{default_sort_key, key_lt};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::misc::sqrt;
use crate::generated::{ClassId as C, Tag};
use crate::matrices::Mat;
use crate::numbers::s;
use crate::ops;
use crate::parsing::Obj;
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, new_integer, type_error, type_name};
use crate::parsing::matobj::{matrix, wrap};

pub(super) static MODULE: Module = Module {
    name: "gate",
    method,
    class_method,
    print: printing,
    function,
};

thread_local! {
    /// `_normalized`.
    static NORMALIZED: Cell<bool> = const { Cell::new(true) };
}

// ---------------------------------------------------------------------------
// helpers

pub(crate) fn quantum_error(msg: impl Into<String>) -> ! {
    raise(ErrorKind::QuantumError, msg)
}

fn int(i: i64) -> Expr {
    Expr::integer(i)
}

/// `e.name`, for a property.
pub(crate) fn attribute(e: &Expr, name: &str) -> Obj {
    call(e, name, vec![], &vec![])
}

/// A function of another module of the package, as `module.name`.
pub(crate) fn run(path: &str, a: Vec<Obj>, options: &Options) -> Obj {
    let f = dispatch::object(&format!("sympy.physics.quantum.{path}"), false);
    dispatch::call(&f, a, options.clone())
}

/// `qapply(e)`.
pub(crate) fn qapply(e: &Expr) -> Expr {
    expr(run("qapply.qapply", vec![Obj::Expr(e.clone())], &vec![]))
}

fn py_int(i: usize) -> Obj {
    Obj::Int((i as i64).into())
}

pub(crate) fn is_gate(e: &Expr) -> bool {
    is(e, "gate.Gate")
}

/// `_max(*args)`: by `default_sort_key`.
pub(crate) fn sort_key_max(v: &[Expr]) -> Expr {
    extreme(v, false)
}

fn extreme(v: &[Expr], min: bool) -> Expr {
    let mut keyed = v.iter().map(|e| (default_sort_key(e, None), e));
    let Some(mut best) = keyed.next() else {
        raise(ErrorKind::ValueError, "max() iterable argument is empty");
    };
    for x in keyed {
        let better = if min {
            key_lt(&x.0, &best.0)
        } else {
            key_lt(&best.0, &x.0)
        };
        if better {
            best = x;
        }
    }
    best.1.clone()
}

/// `int(e)` for a number that has to be a small one.
pub(crate) fn to_i64(e: &Expr) -> i64 {
    match e.as_int() {
        Some(i) => i
            .as_i64()
            .unwrap_or_else(|| not_ported("a number this large")),
        None if e.is_Symbol() => type_error("Cannot convert symbols to int"),
        None => not_ported(format!("int() of a {}", e.class_name())),
    }
}

/// `_validate_targets_controls(tandc)`.
fn validate_targets_controls(tandc: &[Expr]) {
    if let Some(bit) = tandc.iter().find(|b| !b.is_Integer() && !b.is_Symbol()) {
        type_error(format!("Integer expected, got: {}", bit.class_name()));
    }
    if (1..tandc.len()).any(|i| tandc[..i].contains(&tandc[i])) {
        quantum_error("Target/control qubits in a gate cannot be duplicated");
    }
}

/// `ComplexSpace(2)**exp`.
pub(crate) fn qubit_space(exp: &Expr) -> Expr {
    hilbert::power(&construct(C::ComplexSpace, &[int(2)]), exp)
}

/// The expressions of the tuple `e.name`.
pub(crate) fn tuple_of(e: &Expr, name: &str) -> Vec<Expr> {
    qexpr::exprs(&attribute(e, name))
}

pub(crate) fn targets(e: &Expr) -> Vec<Expr> {
    tuple_of(e, "targets")
}

pub(crate) fn min_qubits(e: &Expr) -> Expr {
    expr(attribute(e, "min_qubits"))
}

fn plus_one(e: &Expr) -> Expr {
    ops::add(e, &s::one())
}

/// Whether it is a sequence for `is_sequence`: not a symbol or a gate.
fn is_sequence(o: &Obj) -> bool {
    match o {
        Obj::Tuple(_) | Obj::List(_) => true,
        Obj::Expr(e) => e.is_cls(C::Tuple),
        _ => false,
    }
}

fn sequence(o: &Obj) -> Vec<Obj> {
    if is_sequence(o) {
        items(o)
    } else {
        vec![o.clone()]
    }
}

/// `e.get_target_matrix(format)`.
fn target_matrix(e: &Expr, format: &str) -> Mat {
    to_mat(&call(
        e,
        "get_target_matrix",
        vec![Obj::str(format)],
        &vec![],
    ))
}

// ---------------------------------------------------------------------------
// methods

fn method(class: &str, name: &str, e: &Expr, a: &Args) -> Option<Obj> {
    if matches!(name, "plot_gate" | "plot_gate_plus") && a.pos.len() + a.kw.len() < 2 {
        type_error(format!(
            "{class}.plot_gate() missing required positional arguments"
        ));
    }
    let r = match class {
        "Gate" => return gate_method(name, e, a),
        "CGate" => return cgate_method(name, e, a),
        "CNotGate" => return cnot_method(name, e, a),
        "SwapGate" => return swap_method(name, e, a),
        "UGate" => match name {
            "targets" => return Some(Obj::tuple(objs(e.arg(0).args()))),
            "get_target_matrix" => e.arg(1).clone(),
            _ => return None,
        },
        "OneQubitGate" | "TwoQubitGate" => {
            let other = || expr(a.pos[0].clone());
            let commute = |other: &Expr| {
                is(other, "gate.OneQubitGate")
                    && (targets(e) != targets(other) || e.cls() == other.cls())
            };
            match (class, name) {
                ("OneQubitGate", "nqubits") => s::one(),
                ("TwoQubitGate", "nqubits") => int(2),
                ("OneQubitGate", "_eval_commutator") => {
                    if !commute(&other()) {
                        return Some(call_owner("operator.Operator", name, e, a));
                    }
                    s::zero()
                }
                ("OneQubitGate", "_eval_anticommutator") => {
                    let other = other();
                    if !commute(&other) {
                        return Some(call_owner("operator.Operator", name, e, a));
                    }
                    ops::mul(&ops::mul(&int(2), e), &other)
                }
                _ => return None,
            }
        }
        _ if name == "get_target_matrix" => {
            let format = match a.pos.first().or_else(|| option(&a.kw, "format")) {
                None => "sympy",
                Some(Obj::Str(s)) => s,
                _ => return None,
            };
            let matrix = match class {
                "IdentityGate" => "eye2",
                "HadamardGate" if NORMALIZED.get() => "H",
                "HadamardGate" => "Hsqrt2",
                "XGate" => "X",
                "YGate" => "Y",
                "ZGate" => "Z",
                "PhaseGate" => "S",
                "TGate" => "T",
                _ => return None,
            };
            return Some(wrap(get_matrix(matrix, format)));
        }
        "IdentityGate" => match name {
            "_apply_operator_Qubit" => {
                let qubits = expr(a.pos[0].clone());
                check_size(e, &qubits);
                qubits
            }
            "_eval_commutator" => s::zero(),
            "_eval_anticommutator" => ops::mul(&int(2), &expr(a.pos[0].clone())),
            _ => return None,
        },
        _ => return commutators(class, name, e),
    };
    Some(Obj::Expr(r))
}

/// The commutators and anticommutators of two gates on one qubit.
fn commutators(class: &str, name: &str, e: &Expr) -> Option<Obj> {
    let gate = |cls| construct(cls, &targets(e)[..1]);
    let i_sqrt2 = |minus: bool| {
        let i = s::imaginary_unit();
        ops::mul(&if minus { ops::neg(&i) } else { i }, &sqrt(&int(2), None))
    };
    let two_i = || ops::mul(&int(2), &s::imaginary_unit());
    let r = match (class, name) {
        ("HadamardGate", "_eval_commutator_XGate") => ops::mul(&i_sqrt2(false), &gate(C::YGate)),
        ("HadamardGate", "_eval_commutator_YGate") => {
            ops::mul(&i_sqrt2(false), &ops::sub(&gate(C::ZGate), &gate(C::XGate)))
        }
        ("HadamardGate", "_eval_commutator_ZGate") => ops::mul(&i_sqrt2(true), &gate(C::YGate)),
        ("HadamardGate", "_eval_anticommutator_XGate" | "_eval_anticommutator_ZGate") => {
            ops::mul(&sqrt(&int(2), None), &gate(C::IdentityGate))
        }
        ("XGate", "_eval_commutator_YGate") => ops::mul(&two_i(), &gate(C::ZGate)),
        ("YGate", "_eval_commutator_ZGate") => ops::mul(&two_i(), &gate(C::XGate)),
        ("ZGate", "_eval_commutator_XGate") => ops::mul(&two_i(), &gate(C::YGate)),
        ("XGate", "_eval_anticommutator_XGate") | ("YGate", "_eval_anticommutator_YGate") => {
            ops::mul(&int(2), &gate(C::IdentityGate))
        }
        ("HadamardGate", "_eval_anticommutator_YGate")
        | ("XGate", "_eval_anticommutator_YGate" | "_eval_anticommutator_ZGate")
        | ("YGate", "_eval_anticommutator_ZGate")
        | ("ZGate", "_eval_anticommutator_YGate")
        | ("PhaseGate", "_eval_commutator_ZGate" | "_eval_commutator_TGate")
        | ("TGate", "_eval_commutator_ZGate" | "_eval_commutator_PhaseGate") => s::zero(),
        _ => return None,
    };
    Some(Obj::Expr(r))
}

/// Checks the number of qubits the gate acts on.
fn check_size(e: &Expr, qubits: &Expr) {
    let min = min_qubits(e);
    if crate::relational::lt(&int(qubits.args().len() as i64), &min).truthy() {
        quantum_error(format!(
            "Gate needs a minimum of {min} qubits to act on, got: {}",
            qubits.args().len()
        ));
    }
}

fn gate_method(name: &str, e: &Expr, a: &Args) -> Option<Obj> {
    Some(match name {
        "nqubits" => py_int(items(&attribute(e, "targets")).len()),
        "min_qubits" => Obj::Expr(plus_one(&sort_key_max(&targets(e)))),
        "targets" => Obj::tuple(objs(&qexpr::label(e))),
        "gate_name_plot" => Obj::str(&format!("${}$", gate_text(e, "gate_name_latex"))),
        "get_target_matrix" => not_implemented("get_target_matrix is not implemented in Gate."),
        "_apply_operator_IntQubit" => call(e, "_apply_operator_Qubit", a.pos.clone(), &a.kw),
        "_apply_operator_Qubit" => Obj::Expr(apply_operator_qubit(e, &expr(a.pos[0].clone()))),
        "_represent_default_basis" => call(e, "_represent_ZGate", vec![Obj::None], &a.kw),
        "_represent_ZGate" => represent_zgate(e, &a.kw),
        "plot_gate" => not_implemented("plot_gate is not implemented."),
        _ => return None,
    })
}

/// `Gate._apply_operator_Qubit(qubits)`.
fn apply_operator_qubit(e: &Expr, qubits: &Expr) -> Expr {
    use super::qubit::{bit, flip};
    check_size(e, qubits);
    if is(e, "gate.CGate")
        && !call(e, "eval_controls", vec![Obj::Expr(qubits.clone())], &vec![]).truthy()
    {
        return qubits.clone();
    }
    let targets = targets(e);
    let target_matrix = target_matrix(e, "sympy");
    // Find which column of the target matrix this applies to.
    let mut column_index = s::zero();
    for (k, target) in targets.iter().enumerate() {
        column_index = ops::add(&column_index, &ops::mul(&int(1 << k), &bit(qubits, target)));
    }
    let column = to_i64(&column_index) as usize;
    // Now apply each column element to the qubit.
    let mut result = s::zero();
    for index in 0..target_matrix.rows() {
        let mut new_qubit = construct(qubits.cls(), qubits.args());
        // Flip the bits that need to be flipped.
        for (k, target) in targets.iter().enumerate() {
            if bit(&new_qubit, target) != int((index as i64 >> k) & 1) {
                new_qubit = flip(&new_qubit, std::slice::from_ref(target));
            }
        }
        let term = ops::mul(&target_matrix.get(index, column), &new_qubit);
        result = ops::add(&result, &term);
    }
    result
}

/// `options.get('nqubits', 0)`, checked against `min_qubits`.
pub(crate) fn nqubits_option(e: &Expr, options: &Options) -> i64 {
    let nqubits = match option(options, "nqubits") {
        None => s::zero(),
        Some(n) => expr(n.clone()),
    };
    if nqubits.is_zero() == Some(true) {
        quantum_error("The number of qubits must be given as nqubits.");
    }
    // Make sure we have enough qubits for the gate.
    if crate::relational::lt(&nqubits, &min_qubits(e)).truthy() {
        quantum_error(format!(
            "The number of qubits {nqubits} is too small for the gate."
        ));
    }
    to_i64(&nqubits)
}

/// `Gate._represent_ZGate(basis, **options)`.
fn represent_zgate(e: &Expr, options: &Options) -> Obj {
    let format = format_of(options);
    let nqubits = nqubits_option(e, options);
    let target_matrix = target_matrix(e, &format);
    let controls = if is(e, "gate.CGate") {
        tuple_of(e, "controls")
    } else {
        vec![]
    };
    wrap(represent_zbasis(
        &controls,
        &targets(e),
        &target_matrix,
        nqubits,
        &format,
    ))
}

/// `represent_zbasis(controls, targets, target_matrix, nqubits, format)`.
fn represent_zbasis(
    controls: &[Expr],
    targets: &[Expr],
    target_matrix: &Mat,
    nqubits: i64,
    format: &str,
) -> Mat {
    let controls: Vec<i64> = controls.iter().map(to_i64).collect();
    let targets: Vec<i64> = targets.iter().map(to_i64).collect();
    // This checks for the format as well.
    let op11 = get_matrix("op11", format);
    let eye2 = get_matrix("eye2", format);
    check_format(format);
    let power = |n: i64| -> usize {
        if n < 0 {
            not_ported("a negative qubit index");
        }
        1 << n
    };
    let at = |n: i64| -> usize {
        // a Python list's index
        let i = if n < 0 { n + nqubits } else { n };
        if !(0..nqubits).contains(&i) {
            raise(ErrorKind::IndexError, "list assignment index out of range");
        }
        i as usize
    };
    match (controls.len(), targets.as_slice()) {
        // Plain single qubit case
        (0, [bit]) => {
            let mut product = vec![];
            if *bit != nqubits - 1 {
                product.push(eye(power(nqubits - bit - 1)));
            }
            product.push(target_matrix.clone());
            if *bit != 0 {
                product.push(eye(power(*bit)));
            }
            tensor_product(&product)
        }
        // Single target, multiple controls.
        (_, [target]) => {
            let mut product = vec![eye(2); nqubits.max(0) as usize];
            for control in controls {
                product[at(nqubits - 1 - control)] = op11.clone();
            }
            product[at(nqubits - 1 - target)] = target_matrix.sub(&eye2);
            eye(power(nqubits)).add(&tensor_product(&product))
        }
        // Multi-target, multi-control is not yet implemented.
        _ => not_implemented(
            "The representation of multi-target, multi-control gates is not implemented.",
        ),
    }
}

fn cgate_method(name: &str, e: &Expr, a: &Args) -> Option<Obj> {
    // C(controls, gate), but CNotGate has its own
    let gate = || expr(attribute(e, "gate"));
    let controls = || tuple_of(e, "controls");
    let hermitian = || is(&gate(), "operator.HermitianOperator");
    let inverse = || {
        call_owner(
            "operator.Operator",
            "_eval_inverse",
            e,
            &args(vec![], &vec![]),
        )
    };
    let this = Obj::Expr(e.clone());
    Some(match name {
        "control_value" => Obj::Expr(s::one()),
        "nqubits" => py_int(targets(e).len() + controls().len()),
        "min_qubits" => Obj::Expr(plus_one(&sort_key_max(&[
            sort_key_max(&controls()),
            sort_key_max(&targets(e)),
        ]))),
        "targets" => attribute(&gate(), "targets"),
        "controls" => Obj::tuple(objs(e.arg(0).args())),
        "gate" => Obj::Expr(e.arg(1).clone()),
        "get_target_matrix" => call(&gate(), name, a.pos.clone(), &a.kw),
        "eval_controls" => {
            let one = s::one();
            let qubit = match &a.pos[0] {
                Obj::Expr(e) => e.clone(),
                // (whatever can be indexed)
                o => {
                    let bit = |b| crate::parsing::dispatch::subscript(o, &Obj::Expr(b));
                    let one = Obj::Expr(one);
                    let mut all = controls().into_iter().map(bit);
                    return Some(Obj::Bool(
                        all.all(|b| crate::parsing::eval::py_eq(&b, &one)),
                    ));
                }
            };
            Obj::Bool(
                controls()
                    .iter()
                    .all(|b| super::qubit::bit(&qubit, b) == one),
            )
        }
        "decompose" => {
            let controls = controls();
            if controls.len() != 1 {
                return Some(this);
            }
            let g = gate();
            let t = targets(&g)[..1].to_vec();
            let one = |cls| construct(cls, &t);
            let cnot = construct(C::CNotGate, &[controls[0].clone(), t[0].clone()]);
            let product = if is(&g, "gate.YGate") {
                vec![one(C::PhaseGate), cnot, one(C::PhaseGate), one(C::ZGate)]
            } else if is(&g, "gate.ZGate") {
                vec![one(C::HadamardGate), cnot, one(C::HadamardGate)]
            } else {
                return Some(Obj::None);
            };
            Obj::Expr(product.into_iter().reduce(|x, y| ops::mul(&x, &y))?)
        }
        "_eval_inverse" if hermitian() => this,
        "_eval_inverse" => inverse(),
        "_eval_power" => {
            let exp = expr(a.pos[0].clone());
            // Gate._eval_power is Expr's, which knows nothing
            if !hermitian() || exp == s::negative_one() {
                Obj::None
            } else if ops::rem(&ops::abs(&exp), &int(2)).is_zero() == Some(true) {
                Obj::Expr(ops::mul(e, &expr(inverse())))
            } else {
                this
            }
        }
        _ => return None,
    })
}

fn cnot_method(name: &str, e: &Expr, a: &Args) -> Option<Obj> {
    let zero_if = |same: bool| {
        if !same {
            not_implemented(format!("Commutator not implemented: {:?}", a.pos[0]));
        }
        Obj::Expr(s::zero())
    };
    let other = || expr(a.pos[0].clone());
    Some(match name {
        "min_qubits" => Obj::Expr(plus_one(&sort_key_max(&qexpr::label(e)))),
        "targets" => Obj::tuple(objs(&e.args()[1..2])),
        "controls" => Obj::tuple(objs(&e.args()[..1])),
        "gate" => Obj::Expr(construct(C::XGate, &e.args()[1..2])),
        "_eval_commutator_ZGate" => zero_if(*e.arg(0) == targets(&other())[0]),
        "_eval_commutator_TGate" | "_eval_commutator_PhaseGate" => {
            call(e, "_eval_commutator_ZGate", a.pos.clone(), &a.kw)
        }
        "_eval_commutator_XGate" => zero_if(*e.arg(1) == targets(&other())[0]),
        "_eval_commutator_CNotGate" => zero_if(e.arg(0) == other().arg(0)),
        _ => return None,
    })
}

fn swap_method(name: &str, e: &Expr, a: &Args) -> Option<Obj> {
    Some(match name {
        "get_target_matrix" => {
            let format = match a.pos.first().or_else(|| option(&a.kw, "format")) {
                None => "sympy",
                Some(Obj::Str(s)) => s,
                _ => return None,
            };
            wrap(get_matrix("SWAP", format))
        }
        "decompose" => {
            let t = targets(e);
            let g1 = construct(C::CNotGate, &[t[0].clone(), t[1].clone()]);
            let g2 = construct(C::CNotGate, &[t[1].clone(), t[0].clone()]);
            Obj::Expr(ops::mul(&ops::mul(&g1, &g2), &g1))
        }
        "_represent_ZGate" => {
            let format = format_of(&a.kw);
            let targets: Vec<i64> = targets(e).iter().map(to_i64).collect();
            // SymPy compares the ints by the sort key of ints, their value
            let (min, max) = (*targets.iter().min()?, *targets.iter().max()?);
            let nqubits = match option(&a.kw, "nqubits") {
                Some(n) => expr(n.clone()),
                None => min_qubits(e),
            };
            let nqubits = to_i64(&nqubits);
            let get = |name| get_matrix(name, &format);
            let eye2 = get("eye2");
            let mut result: Option<Mat> = None;
            for (i, j) in [
                ("op01", "op10"),
                ("op10", "op01"),
                ("op00", "op00"),
                ("op11", "op11"),
            ] {
                let mut product = vec![eye2.clone(); nqubits.max(0) as usize];
                for (target, m) in [(min, i), (max, j)] {
                    let at = nqubits - target - 1;
                    let at = if at < 0 { at + nqubits } else { at };
                    if !(0..nqubits).contains(&at) {
                        raise(ErrorKind::IndexError, "list assignment index out of range");
                    }
                    product[at as usize] = get(m);
                }
                let new_result = tensor_product(&product);
                result = Some(match result {
                    None => new_result,
                    Some(r) => r.add(&new_result),
                });
            }
            wrap(result?)
        }
        _ => return None,
    })
}

// ---------------------------------------------------------------------------
// class methods

/// `Gate._eval_args(args)`.
pub(crate) fn gate_eval_args(v: &[Obj]) -> Vec<Expr> {
    let v = qexpr::qsympify_sequence(v);
    validate_targets_controls(&v);
    v
}

fn class_method(class: &str, name: &str, _: C, a: &Args) -> Option<Obj> {
    let v = items(a.pos.first()?);
    let e = |i: usize| expr(v[i].clone());
    let r = match (class, name) {
        ("Gate" | "CNotGate", "_eval_args") => return Some(Obj::tuple(objs(&gate_eval_args(&v)))),
        ("Gate" | "CNotGate", "_eval_hilbert_space") => {
            let v: Vec<Expr> = v.into_iter().map(expr).collect();
            qubit_space(&plus_one(&sort_key_max(&v)))
        }
        ("CGate" | "UGate", "_eval_args") if v.len() < 2 => {
            raise(ErrorKind::IndexError, "tuple index out of range")
        }
        ("CGate", "_eval_args") => {
            let controls = qexpr::qsympify_sequence(&sequence(&v[0]));
            let gate = match &v[1] {
                Obj::Expr(g) if super::is_quantum(g) => g.clone(),
                o => raise(
                    ErrorKind::AttributeError,
                    format!("'{}' object has no attribute 'targets'", type_name(o)),
                ),
            };
            let all: Vec<Expr> = controls.iter().cloned().chain(targets(&gate)).collect();
            validate_targets_controls(&all);
            let controls = crate::construct::raw(C::Tuple, controls);
            return Some(Obj::tuple(objs(&[controls, gate])));
        }
        ("CGate", "_eval_hilbert_space") => qubit_space(&sort_key_max(&[
            plus_one(&sort_key_max(e(0).args())),
            min_qubits(&e(1)),
        ])),
        ("UGate", "_eval_args") => {
            let targets = gate_eval_args(&sequence(&v[0]));
            // make sure this matrix is of a Basic type
            let Some(mat) = matrix(&v[1]) else {
                type_error(format!("Matrix expected, got: {}", type_name(&v[1])));
            };
            let dim = 1usize << targets.len();
            if mat.shape() != (dim, dim) {
                raise(
                    ErrorKind::IndexError,
                    "Number of targets must match the matrix size",
                );
            }
            let targets = crate::construct::raw(C::Tuple, targets);
            return Some(Obj::tuple(objs(&[targets, mat.as_immutable().to_expr()])));
        }
        ("UGate", "_eval_hilbert_space") => qubit_space(&plus_one(&sort_key_max(e(0).args()))),
        _ => return None,
    };
    Some(Obj::Expr(r))
}

// ---------------------------------------------------------------------------
// printing

fn printing(class: &str, name: &str, e: &Expr, p: &Printer) -> Option<String> {
    let subscript = |label: &str| format!("{}_{{{label}}}", gate_text(e, "gate_name_latex"));
    let controls = || qexpr::print_sequence(&tuple_of(e, "controls"), ",", p);
    let gate = || p.print(&expr(attribute(e, "gate")));
    Some(match (class, name) {
        ("Gate", "_sympystr") => {
            format!(
                "{}({})",
                gate_text(e, "gate_name"),
                print(e, "_print_label", p)
            )
        }
        ("Gate" | "CNotGate", "_latex") => subscript(&print(e, "_print_label", p)),
        ("CNotGate", "_print_label") => {
            qexpr::print_sequence(&qexpr::label(e), text_value(e, "_label_separator"), p)
        }
        ("CGate", "_print_label") => format!("({}),{}", controls(), gate()),
        ("CGate", "_latex") => format!(r"{}{{\left({}\right)}}", subscript(&controls()), gate()),
        ("UGate", "_latex") => subscript(&qexpr::print_sequence(&targets(e), ",", p)),
        _ => return None,
    })
}

// ---------------------------------------------------------------------------
// functions

fn function(name: &str, a: &Args) -> Option<Obj> {
    let mut a = a.clone();
    let is_expr = |o: &Option<Obj>| matches!(o, Some(Obj::Expr(_)));
    Some(match name {
        "normalized" => {
            let [v] = a.bind(["normalize"], 1);
            NORMALIZED.set(v?.truthy());
            Obj::None
        }
        "gate_simp" | "gate_sort" => {
            let [circuit] = a.bind(["circuit"], 1);
            if !is_expr(&circuit) {
                return circuit;
            }
            let circuit = expr(circuit?);
            Obj::Expr(if name == "gate_simp" {
                gate_simp(&circuit)
            } else {
                gate_sort(&circuit)
            })
        }
        "represent_zbasis" => {
            let names = ["controls", "targets", "target_matrix", "nqubits", "format"];
            let [controls, targets, matrix, nqubits, format] = a.bind(names, 4);
            let bits = |o: Option<Obj>| -> Option<Vec<Expr>> {
                Some(
                    super::items(&o?)
                        .iter()
                        .map(crate::parsing::eval::sympify_expr)
                        .collect(),
                )
            };
            let format = match format {
                Some(Obj::Str(s)) => s.to_string(),
                _ => "sympy".to_string(),
            };
            wrap(represent_zbasis(
                &bits(controls)?,
                &bits(targets)?,
                &to_mat(&matrix?),
                to_i64(&crate::parsing::eval::sympify_expr(&nqubits?)),
                &format,
            ))
        }
        "random_circuit" => {
            let [ngates, nqubits, space] = a.bind(["ngates", "nqubits", "gate_space"], 2);
            let count = |o: Obj| match crate::parsing::eval::index(&o) {
                Some(n) => n.as_usize().unwrap_or(0),
                None => type_error("'range' of what is no integer"),
            };
            let space = space.map(|o| items(&o));
            Obj::Expr(random_circuit(count(ngates?), count(nqubits?), space))
        }
        "CPHASE" => {
            let [c, t] = a.bind(["a", "b"], 2);
            Obj::Expr(cphase(&c?, &t?))
        }
        "zx_basis_transform" | "zy_basis_transform" => {
            let m = if name == "zx_basis_transform" {
                "ZX"
            } else {
                "ZY"
            };
            wrap(get_matrix(m, &format_of(&a.kw)))
        }
        _ => return None,
    })
}

/// `random_circuit(ngates, nqubits, gate_space)`.
fn random_circuit(ngates: usize, nqubits: usize, gate_space: Option<Vec<Obj>>) -> Expr {
    let gate_space = gate_space.unwrap_or_else(|| {
        let classes = [
            C::XGate,
            C::YGate,
            C::ZGate,
            C::PhaseGate,
            C::TGate,
            C::HadamardGate,
            C::CNotGate,
            C::SwapGate,
        ];
        classes.map(super::class_obj).to_vec()
    });
    // `random.choice(range(n))`
    let choice = |n: usize| {
        if n == 0 {
            raise(
                ErrorKind::IndexError,
                "Cannot choose from an empty sequence",
            );
        }
        random_below(n)
    };
    let gate = |_| {
        let g = &gate_space[choice(gate_space.len())];
        let two = matches!(super::class_id(g), Some(C::CNotGate | C::SwapGate));
        let qubits = if two {
            sample_two(nqubits).to_vec()
        } else {
            vec![choice(nqubits)]
        };
        let qubits = qubits.into_iter().map(py_int).collect();
        expr(dispatch::call(g, qubits, vec![]))
    };
    crate::mul::mul((0..ngates).map(gate).collect())
}

/// A number below `n` from Python's `random`.
fn random_below(n: usize) -> usize {
    let n = rsympy_num::Int::from(n as i64);
    let i = crate::ctx::with_py_random(|r| r.randbelow(&n));
    i.as_usize().expect("an index")
}

/// `random.sample(range(n), 2)`.
fn sample_two(n: usize) -> [usize; 2] {
    if n < 2 {
        raise(
            ErrorKind::ValueError,
            "Sample larger than population or is negative",
        );
    }
    let first = random_below(n);
    if n <= 21 {
        // the pool is a list, where the last one takes the place of the
        // one that is taken
        let second = random_below(n - 1);
        return [first, if second == first { n - 1 } else { second }];
    }
    loop {
        let second = random_below(n);
        if second != first {
            return [first, second];
        }
    }
}

/// `CPHASE(a, b)`.
pub(crate) fn cphase(a: &Obj, b: &Obj) -> Expr {
    let z = super::construct_with(C::ZGate, &args(vec![b.clone()], &vec![]));
    let v = vec![Obj::tuple(vec![a.clone()]), z];
    expr(super::construct_with(C::CGateS, &args(v, &vec![])))
}

/// `sum(f(t) for t in circuit.args)`.
fn sum_of(circuit: &Expr, f: fn(&Expr) -> Expr) -> Expr {
    circuit
        .args()
        .iter()
        .fold(s::zero(), |acc, t| ops::add(&acc, &f(t)))
}

/// `Integer(exp/2)`.
fn half(exp: &Expr) -> Expr {
    new_integer(&Obj::Expr(ops::div(exp, &int(2))))
}

/// `gate_simp(circuit)`.
pub(crate) fn gate_simp(circuit: &Expr) -> Expr {
    // Bubble sort out gates that commute.
    let circuit = gate_sort(circuit);
    let circuit_args = match circuit.cls() {
        C::Add => return sum_of(&circuit, gate_simp),
        C::Mul => circuit.args().to_vec(),
        C::Pow => {
            let (b, e) = circuit.as_base_exp();
            vec![ops::pow(&gate_simp(&b), &e)]
        }
        _ => return circuit,
    };
    // Iterate through each element in circuit, simplify if possible.
    // H,X,Y or Z squared is 1; T**2 = S, S**2 = Z
    for (i, arg) in circuit_args.iter().enumerate() {
        if !arg.is_Pow() {
            continue;
        }
        let (base, exp) = (arg.arg(0), arg.arg(1));
        let involution = ["HadamardGate", "XGate", "YGate", "ZGate"]
            .iter()
            .any(|c| is(base, &format!("gate.{c}")));
        let rest = ops::pow(base, &ops::rem(exp, &int(2)));
        let gate = |cls| construct(cls, &base.args()[..1]);
        let new = if involution && exp.is_a(Tag::Number) {
            vec![rest]
        } else if is(base, "gate.PhaseGate") {
            // Replace PhaseGate**2 with ZGate.
            vec![ops::pow(&gate(C::ZGate), &half(exp)), rest]
        } else if is(base, "gate.TGate") {
            // Put an Phasegate in place of any TGate**2.
            vec![ops::pow(&gate(C::PhaseGate), &half(exp)), rest]
        } else {
            continue;
        };
        let mut newargs = circuit_args[..i].to_vec();
        newargs.extend(new);
        newargs.extend_from_slice(&circuit_args[i + 1..]);
        // Recursively simplify the new circuit.
        return gate_simp(&crate::mul::mul(newargs));
    }
    circuit
}

/// `cls(first, second).doit() == 0`.
fn vanishes(cls: C, first: &Expr, second: &Expr) -> bool {
    let c = construct(cls, &[first.clone(), second.clone()]);
    doit(&c, &vec![]).is_zero() == Some(true)
}

/// `gate_sort(circuit)`.
pub(crate) fn gate_sort(circuit: &Expr) -> Expr {
    match circuit.cls() {
        C::Add => return sum_of(circuit, gate_sort),
        C::Pow => return ops::pow(&gate_sort(circuit.arg(0)), circuit.arg(1)),
        C::Mul => {}
        _ => return circuit.clone(),
    }
    let sortable = |e: &Expr| e.is_Pow() || is_gate(e);
    let mut circuit = circuit.clone();
    'changes: loop {
        let v = circuit.args().to_vec();
        for i in 0..v.len().saturating_sub(1) {
            // Go through each element and switch ones that are in wrong order
            if !(sortable(&v[i]) && sortable(&v[i + 1])) {
                continue;
            }
            // If we have a Pow object, look at only the base
            let (first_base, first_exp) = v[i].as_base_exp();
            let (second_base, second_exp) = v[i + 1].as_base_exp();
            if crate::compare::compare_method(&first_base, &second_base).is_le() {
                continue;
            }
            let switched = || {
                let mut v = v.clone();
                v.swap(i, i + 1);
                crate::mul::mul(v)
            };
            if vanishes(C::Commutator, &first_base, &second_base) {
                circuit = switched();
                continue 'changes;
            }
            if vanishes(C::AntiCommutator, &first_base, &second_base) {
                let sign = ops::pow(&s::negative_one(), &ops::mul(&first_exp, &second_exp));
                circuit = ops::mul(&sign, &switched());
                continue 'changes;
            }
        }
        return circuit;
    }
}
