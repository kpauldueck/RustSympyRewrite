//! `sympy.physics.quantum.qubit`: states of qubits, and measuring them.

use super::gate::{attribute, quantum_error, qubit_space, run};
use super::matrixutils::{dense, to_mat, zeros};
use super::{
    Module, Options, Printer, args, call, class_obj, construct, expr, format_of, is, items, objs,
    option,
};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::Hints;
use crate::generated::ClassId as C;
use crate::matrices::Mat;
use crate::numbers::{py_eq, s};
use crate::ops;
use crate::parsing::Obj;
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, index, sympify_strict, type_error, type_name};
use crate::parsing::matobj::wrap;

pub(super) static MODULE: Module = Module {
    name: "qubit",
    method,
    class_method,
    print: printing,
    function,
};

fn int(i: i64) -> Expr {
    Expr::integer(i)
}

fn is_qubit_state(e: &Expr) -> bool {
    is(e, "qubit.QubitState")
}

fn value_error(msg: impl Into<String>) -> ! {
    raise(ErrorKind::ValueError, msg)
}

/// A small Python int or `Integer`.
fn small(o: &Obj) -> Option<i64> {
    match o {
        Obj::Int(_) | Obj::Bool(_) => {}
        Obj::Expr(e) if e.is_Integer() => {}
        _ => return None,
    }
    let i = index(o)?.as_i64();
    Some(i.unwrap_or_else(|| not_ported("a qubit's number this large")))
}

// ---------------------------------------------------------------------------
// making them

/// `QubitState._eval_args(args)`.
fn eval_args(v: &[Obj]) -> Vec<Expr> {
    // If we are passed a QubitState or subclass, we just take its qubit
    // values directly.
    if let [Obj::Expr(e)] = v
        && is_qubit_state(e)
    {
        return e.args().to_vec();
    }
    let v: Vec<Expr> = match v {
        // Turn strings into tuple of strings
        [Obj::Str(t)] => t
            .chars()
            .map(|c| if c == '0' { s::zero() } else { s::one() })
            .collect(),
        _ => v
            .iter()
            .map(|qb| match qb {
                Obj::Str(t) if &**t == "0" => s::zero(),
                Obj::Str(t) if &**t == "1" => s::one(),
                qb => sympify_strict(qb),
            })
            .collect(),
    };
    // Validate input (must have 0 or 1 input)
    for element in &v {
        if !py_eq(element, &s::zero()) && !py_eq(element, &s::one()) {
            value_error(format!("Qubit values must be 0 or 1, got: {element}"));
        }
    }
    v
}

/// The lowest `n` bits of a number, the highest first.
fn bits(number: i64, n: i64) -> Vec<Obj> {
    (0..n)
        .rev()
        .map(|i| Obj::Expr(int((number >> i.min(63)) & 1)))
        .collect()
}

fn bitcount(number: i64) -> i64 {
    64 - i64::from(number.unsigned_abs().leading_zeros())
}

/// `IntQubitState._eval_args(args, nqubits=None)`.
fn int_eval_args(v: &[Obj], nqubits: Option<&Obj>) -> Vec<Expr> {
    if let [Obj::Expr(e)] = v
        && is_qubit_state(e)
    {
        return eval_args(v);
    }
    let Some(numbers) = v.iter().map(small).collect::<Option<Vec<i64>>>() else {
        value_error("values must be integers");
    };
    let with_nqubits = |number: i64, nqubits: i64| {
        if nqubits < bitcount(number) {
            value_error(format!("cannot represent {number} with {nqubits} bits"));
        }
        eval_args(&bits(number, nqubits))
    };
    // use nqubits if specified
    if let Some(n) = nqubits.filter(|n| !matches!(n, Obj::None)) {
        let Some(n) = small(n) else {
            value_error(format!(
                "nqubits must be an integer, got ({})",
                type_name(n)
            ));
        };
        let [number] = numbers[..] else {
            value_error("too many positional arguments. should be (number, nqubits=n)");
        };
        return with_nqubits(number, n);
    }
    match numbers[..] {
        // For a single argument, we construct the binary representation of
        // that integer with the minimal number of bits.
        [n] if n > 1 => eval_args(&bits(n, bitcount(n))),
        // For two numbers, the second number is the number of bits
        // on which it is expressed, so IntQubit(0,5) == |00000>.
        [number, n] if n > 1 => with_nqubits(number, n),
        _ => eval_args(v),
    }
}

/// `IntQubit(number, nqubits=nqubits)`.
pub(crate) fn int_qubit(number: i64, nqubits: i64) -> Expr {
    let v = int_eval_args(&[Obj::Expr(int(number))], Some(&Obj::Int(nqubits.into())));
    crate::construct::raw(C::IntQubit, v)
}

fn class_method(class: &str, name: &str, _: C, a: &Args) -> Option<Obj> {
    if name == "dual_class" {
        return Some(class_obj(match class {
            "Qubit" => C::QubitBra,
            "QubitBra" => C::Qubit,
            "IntQubit" => C::IntQubitBra,
            "IntQubitBra" => C::IntQubit,
            _ => return None,
        }));
    }
    let v = items(a.pos.first()?);
    Some(match (class, name) {
        ("QubitState", "_eval_args") => {
            a.no_more_keywords();
            Obj::tuple(objs(&eval_args(&v)))
        }
        ("IntQubitState", "_eval_args") => {
            if let Some((k, _)) = a.kw.iter().find(|(k, _)| k != "nqubits") {
                type_error(format!(
                    "IntQubitState._eval_args() got an unexpected keyword argument '{k}'"
                ));
            }
            let nqubits = a.pos.get(1).or_else(|| option(&a.kw, "nqubits"));
            Obj::tuple(objs(&int_eval_args(&v, nqubits)))
        }
        ("QubitState", "_eval_hilbert_space") => Obj::Expr(qubit_space(&int(v.len() as i64))),
        _ => return None,
    })
}

// ---------------------------------------------------------------------------
// their methods

/// `int(self.dimension - bit - 1)` as an index of the values.
fn position(e: &Expr, bit: &Expr) -> usize {
    let n = e.args().len() as i64;
    let i = n - super::gate::to_i64(bit) - 1;
    let i = if i < 0 { i + n } else { i };
    if !(0..n).contains(&i) {
        raise(ErrorKind::IndexError, "tuple index out of range");
    }
    i as usize
}

/// `e[bit]`.
pub(crate) fn bit(e: &Expr, bit: &Expr) -> Expr {
    e.arg(position(e, bit)).clone()
}

/// `e.flip(*bits)`.
pub(crate) fn flip(e: &Expr, bits: &[Expr]) -> Expr {
    let mut newargs = e.args().to_vec();
    for i in bits {
        let slot = &mut newargs[position(e, i)];
        *slot = if *slot == s::one() {
            s::zero()
        } else {
            s::one()
        };
    }
    construct(e.cls(), &newargs)
}

/// `e.as_int()`.
fn as_int(e: &Expr) -> Expr {
    let digits = e.args().iter().rev().enumerate();
    digits.fold(s::zero(), |acc, (k, i)| {
        let n = ops::pow(&int(2), &int(k as i64));
        ops::add(&acc, &ops::mul(&n, i))
    })
}

fn method(class: &str, name: &str, e: &Expr, a: &Args) -> Option<Obj> {
    let first = || expr(a.pos[0].clone());
    let n = e.args().len();
    Some(match (class, name) {
        ("QubitState", "dimension" | "nqubits" | "__len__") => Obj::Int((n as i64).into()),
        ("QubitState", "qubit_values") => attribute(e, "label"),
        ("QubitState", "__getitem__") => Obj::Expr(bit(e, &first())),
        ("QubitState", "flip") => {
            let bits: Vec<Expr> = a.pos.iter().cloned().map(expr).collect();
            Obj::Expr(flip(e, &bits))
        }
        ("Qubit", "_eval_innerproduct_QubitBra")
        | ("IntQubit", "_eval_innerproduct_IntQubitBra") => {
            let same = e.args() == first().args();
            Obj::Expr(if same { s::one() } else { s::zero() })
        }
        ("Qubit", "_represent_default_basis") => {
            call(e, "_represent_ZGate", vec![Obj::None], &a.kw)
        }
        ("Qubit", "_represent_ZGate") => {
            if format_of(&a.kw) != "sympy" {
                raise(ErrorKind::ImportError, "no NumPy");
            }
            let size = 1usize << n;
            let state = super::gate::to_i64(&as_int(e)) as usize;
            let v = (0..size).map(|i| int((i == state) as i64)).collect();
            wrap(dense(size, 1, v))
        }
        ("Qubit", "_eval_trace") => eval_trace(e, &first(), &a.kw),
        ("IntQubitState", "as_int") => Obj::Expr(as_int(e)),
        _ => return None,
    })
}

/// `Qubit._eval_trace(bra, **kwargs)`.
fn eval_trace(e: &Expr, bra: &Expr, options: &Options) -> Obj {
    let n = e.args().len() as i64;
    let indices = option(options, "indices").map(items).unwrap_or_default();
    // sort index list to begin trace from most-significant qubit
    let mut sorted_idx: Vec<i64> = indices
        .iter()
        .map(|i| small(i).unwrap_or_else(|| not_ported("Qubit._eval_trace: symbolic indices")))
        .collect();
    if sorted_idx.is_empty() {
        sorted_idx = (0..n).collect();
    }
    sorted_idx.sort_unstable();
    // trace out for each of index
    let product = Obj::Expr(ops::mul(e, bra));
    let mut new_mat = to_mat(&run("represent.represent", vec![product], &vec![]));
    for qubit in sorted_idx.iter().rev() {
        // start from tracing out from leftmost qubit
        new_mat = reduced_density(&new_mat, *qubit);
    }
    if sorted_idx.len() as i64 == n {
        // in case full trace was requested
        Obj::Expr(new_mat.nth(0))
    } else {
        matrix_to_density(&new_mat)
    }
}

/// `Qubit._reduced_density(matrix, qubit)`, for the matrix `represent` gave.
fn reduced_density(old: &Mat, qubit: i64) -> Mat {
    let projected = |j: usize, k: usize| {
        let bit_mask = (1usize << qubit) - 1;
        ((j >> qubit) << (1 + qubit)) + (j & bit_mask) + (k << qubit)
    };
    // we expect the old size to be even
    let new_size = old.cols() / 2;
    let mut new_matrix = zeros(new_size, new_size);
    for i in 0..new_size {
        for j in 0..new_size {
            for k in 0..2 {
                let (row, col) = (projected(i, k), projected(j, k));
                if row >= old.rows() || col >= old.cols() {
                    raise(ErrorKind::IndexError, "Index out of range");
                }
                let v = ops::add(&new_matrix.get(i, j), &old.get(row, col));
                new_matrix.set(i, j, v);
            }
        }
    }
    new_matrix
}

fn printing(class: &str, name: &str, e: &Expr, _: &Printer) -> Option<String> {
    match (class, name) {
        ("IntQubitState", "_print_label" | "_print_label_repr" | "_print_label_latex") => {
            Some(as_int(e).to_string())
        }
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// Qubit <---> Matrix conversion functions

/// `matrix_to_qubit(matrix)`.
fn matrix_to_qubit(m: &Mat) -> Expr {
    // Make sure it is of correct dimensions for a Qubit-matrix representation.
    let (len, cls) = match m.shape() {
        (1, n) => (n, C::QubitBra),
        (n, 1) => (n, C::Qubit),
        _ => quantum_error("Matrix must be a row/column vector"),
    };
    if !len.is_power_of_two() {
        quantum_error("Matrix must be a row/column vector of size 2**nqubits");
    }
    let nqubits = len.trailing_zeros() as i64;
    // Go through each item in matrix, if element is non-zero, make it into a
    // Qubit item times the element.
    let mut result = s::zero();
    for i in 0..len {
        let element = m.nth(i);
        if element.truthy() {
            let qubits: Vec<Expr> = bits(i as i64, nqubits).into_iter().map(expr).collect();
            let term = ops::mul(&element, &construct(cls, &qubits));
            result = ops::add(&result, &term);
        }
    }
    // If SymPy simplified by pulling out a constant coefficient, undo that.
    if result.is_Mul() || result.is_Add() || result.is_Pow() {
        result = result.expand(true, &Hints::default());
    }
    result
}

/// `matrix_to_density(mat)`.
fn matrix_to_density(m: &Mat) -> Obj {
    let eigen = dispatch::method(&wrap(m.clone()), "eigenvects", vec![], vec![]);
    let mut pairs = vec![];
    for x in items(&eigen) {
        let x = items(&x);
        let value = expr(x[0].clone());
        for vector in items(&x[2]) {
            if !crate::numbers::py_eq(&value, &s::zero()) {
                let state = Obj::Expr(matrix_to_qubit(&to_mat(&vector)));
                pairs.push(Obj::list(vec![state, Obj::Expr(value.clone())]));
            }
        }
    }
    if pairs.is_empty() {
        return Obj::Expr(s::zero());
    }
    super::construct_with(C::QuantumDensity, &args(pairs, &vec![]))
}

/// `qubit_to_matrix(qubit, format)`.
fn qubit_to_matrix(qubit: &Obj, format: &Obj) -> Obj {
    let options = vec![("format".to_string(), format.clone())];
    run("represent.represent", vec![qubit.clone()], &options)
}

// ---------------------------------------------------------------------------
// Measurement

/// `measure_all(qubit, normalize=normalize)`.
fn measure_all(m: Mat, normalize: bool) -> Obj {
    let m = if normalize {
        m.normalized(&crate::matrices::simp::iszero)
    } else {
        m
    };
    let size = m.rows().max(m.cols());
    let nqubits = ((size as f64).ln() / 2f64.ln()) as i64;
    let mut results = vec![];
    for i in 0..size {
        let x = m.nth(i);
        if x.truthy() {
            let state = construct(C::Qubit, &[int_qubit(i as i64, nqubits)]);
            let conjugate = crate::functions::call(C::Conjugate, vec![x.clone()]);
            let probability = ops::mul(&x, &conjugate);
            results.push(Obj::tuple(vec![Obj::Expr(state), Obj::Expr(probability)]));
        }
    }
    Obj::list(results)
}

/// `random.random()`.
fn random_number() -> Expr {
    crate::numbers::float_from_f64(crate::ctx::with_py_random(|r| r.random()))
}

/// `measure_all_oneshot(qubit)`, for its normalized matrix.
fn measure_all_oneshot(m: &Mat) -> Expr {
    let random_number = random_number();
    let len = m.rows() * m.cols();
    let mut total = s::zero();
    let mut result = 0;
    while result < len {
        let i = m.nth(result);
        let conjugate = crate::functions::call(C::Conjugate, vec![i.clone()]);
        total = ops::add(&total, &ops::mul(&i, &conjugate));
        if crate::relational::gt(&total, &random_number).truthy() {
            break;
        }
        result += 1;
    }
    let size = m.rows().max(m.cols());
    let nqubits = ((size as f64).log2() + 0.1) as i64;
    construct(C::Qubit, &[int_qubit(result as i64, nqubits)])
}

/// `measure_partial_oneshot(qubit, bits)`, for its normalized matrix.
fn measure_partial_oneshot(m: &Mat, bits: &Obj) -> Obj {
    let bits: Vec<i64> = items(bits)
        .iter()
        .map(|b| small(b).unwrap_or_else(|| type_error("the bit is no integer")))
        .collect();
    let possible_outcomes = possible_outcomes(m, &bits);
    // Form output from function
    let random_number = random_number();
    let mut total_prob = s::zero();
    for outcome in possible_outcomes {
        // Calculate probability of finding the specified bits with given
        // values
        let product = dispatch::binary("*", &wrap(outcome.adjoint()), &wrap(outcome.clone()));
        total_prob = ops::add(&total_prob, &to_mat(&product).nth(0));
        if crate::relational::ge(&total_prob, &random_number).truthy() {
            return Obj::Expr(matrix_to_qubit(
                &outcome.normalized(&crate::matrices::simp::iszero),
            ));
        }
    }
    Obj::None
}

/// `measure_partial(qubit, bits, normalize=normalize)`.
fn measure_partial(m: Mat, bits: &Obj, normalize: bool) -> Obj {
    let bits = match small(bits) {
        Some(b) => vec![b],
        None => items(bits)
            .iter()
            .map(|b| small(b).unwrap_or_else(|| type_error("the bit is no integer")))
            .collect(),
    };
    let m = if normalize {
        m.normalized(&crate::matrices::simp::iszero)
    } else {
        m
    };
    let mut output = vec![];
    for outcome in possible_outcomes(&m, &bits) {
        // Calculate probability of finding the specified bits with
        // given values.
        let product = dispatch::binary("*", &wrap(outcome.adjoint()), &wrap(outcome.clone()));
        let probability = to_mat(&product).nth(0);
        // If the output has a chance, append it to output with found
        // probability.
        if probability != s::zero() {
            let next = if normalize {
                outcome.normalized(&crate::matrices::simp::iszero)
            } else {
                outcome
            };
            output.push(Obj::tuple(vec![
                Obj::Expr(matrix_to_qubit(&next)),
                Obj::Expr(probability),
            ]));
        }
    }
    Obj::list(output)
}

/// `_get_possible_outcomes(m, bits)`.
fn possible_outcomes(m: &Mat, bits: &[i64]) -> Vec<Mat> {
    let size = m.rows().max(m.cols());
    let nqubits = ((size as f64).log2() + 0.1) as u32; // Number of qubits possible
    let size = 1usize << nqubits;
    // Make the output states: output_matrices[0] is the matrix which we get
    // when all measured bits return 0. and output_matrices[1] is the matrix
    // for only the 0th bit being true
    let mut output_matrices = vec![zeros(size, 1); 1 << bits.len()];
    for i in 0..size {
        // This tells us to which output_matrix this value belongs (SymPy
        // adds j + 1, not 1 << j)
        let trueness: usize = bits
            .iter()
            .enumerate()
            .filter(|(_, bit)| i & (1 << **bit) != 0)
            .map(|(j, _)| j + 1)
            .sum();
        output_matrices[trueness].set(i, 0, m.nth(i));
    }
    output_matrices
}

fn function(name: &str, a: &Args) -> Option<Obj> {
    let mut a = a.clone();
    let sympy = Obj::str("sympy");
    let as_matrix = |qubit: &Obj, format: &Obj| {
        let m = qubit_to_matrix(qubit, format);
        if !matches!(format, Obj::Str(f) if &**f == "sympy") {
            super::not_implemented("This function cannot handle non-SymPy matrix formats yet");
        }
        to_mat(&m)
    };
    let truthy = |o: Option<Obj>| o.is_none_or(|o| o.truthy());
    Some(match name {
        "matrix_to_qubit" => {
            let [m] = a.bind(["matrix"], 1);
            Obj::Expr(matrix_to_qubit(&to_mat(&m?)))
        }
        "matrix_to_density" => {
            let [m] = a.bind(["mat"], 1);
            matrix_to_density(&to_mat(&m?))
        }
        "qubit_to_matrix" => {
            let [qubit, format] = a.bind(["qubit", "format"], 1);
            qubit_to_matrix(&qubit?, &format.unwrap_or(sympy))
        }
        "measure_all" => {
            let [qubit, format, normalize] = a.bind(["qubit", "format", "normalize"], 1);
            measure_all(
                as_matrix(&qubit?, &format.unwrap_or(sympy)),
                truthy(normalize),
            )
        }
        "measure_partial" => {
            let [qubit, bits, format, normalize] =
                a.bind(["qubit", "bits", "format", "normalize"], 2);
            let m = as_matrix(&qubit?, &format.unwrap_or(sympy));
            measure_partial(m, &bits?, truthy(normalize))
        }
        "measure_partial_oneshot" => {
            let [qubit, bits, format] = a.bind(["qubit", "bits", "format"], 2);
            let m = as_matrix(&qubit?, &format.unwrap_or(sympy));
            measure_partial_oneshot(&m.normalized(&crate::matrices::simp::iszero), &bits?)
        }
        "measure_all_oneshot" => {
            let [qubit, format] = a.bind(["qubit", "format"], 1);
            let qubit = Obj::Expr(expr(qubit?));
            // (the matrix is SymPy's in any case)
            let m = as_matrix(&qubit, &sympy);
            if format.is_some_and(|f| !matches!(&f, Obj::Str(f) if &**f == "sympy")) {
                super::not_implemented("This function cannot handle non-SymPy matrix formats yet");
            }
            Obj::Expr(measure_all_oneshot(
                &m.normalized(&crate::matrices::simp::iszero),
            ))
        }
        _ => return None,
    })
}
