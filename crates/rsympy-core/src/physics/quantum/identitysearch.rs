//! `sympy.physics.quantum.identitysearch`: products of gates that are the
//! identity, up to a factor.

use rsympy_num::{HashMap, HashSet};
use std::collections::VecDeque;

use super::dagger::dagger;
use super::gate::{min_qubits, run};
use super::{Module, expr, objs};
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::mul::mul;
use crate::numbers::{equal_valued, s};
use crate::ops;
use crate::parsing::Obj;
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, index, type_error};
use crate::parsing::matobj::matrix;

pub(super) static MODULE: Module = Module {
    name: "identitysearch",
    method,
    class_method: |class, name, cls, a| match (class, name) {
        ("GateIdentity", "__new__") => {
            let v: Vec<Expr> = a.pos.iter().cloned().map(expr).collect();
            generate_gate_rules(&v); // for its errors
            Some(Obj::Expr(crate::construct::raw(cls, v)))
        }
        _ => None,
    },
    function,
    ..Module::NONE
};

type Circuit = Vec<Expr>;
/// The two sides of an equality of circuits.
type Rule = (Circuit, Circuit);

/// `is_scalar_nonsparse_matrix(circuit, nqubits, identity_only)`, which is
/// `is_scalar_matrix` where there is no NumPy.
fn is_scalar_matrix(circuit: &[Expr], nqubits: &Obj, identity_only: bool) -> bool {
    let options = vec![("nqubits".to_string(), nqubits.clone())];
    let product = Obj::Expr(mul(circuit.to_vec()));
    let represented = run("represent.represent", vec![product], &options);
    // In some cases, represent returns a 1D scalar value in place
    // of a multi-dimensional scalar matrix
    if let Obj::Expr(e) = &represented
        && e.is_a(Tag::Number)
    {
        return !identity_only || e.is_cls(C::One);
    }
    let Some(m) = matrix(&represented) else {
        raise(ErrorKind::AttributeError, "no attribute 'trace'");
    };
    // Added up the diagonal elements
    let matrix_trace = m.trace();
    let first = m.nth(0);
    // Divide the trace by the first element in the matrix
    // if matrix is not required to be the identity matrix
    let trace = if identity_only {
        matrix_trace
    } else {
        ops::div(&matrix_trace, &first)
    };
    let is_identity = !identity_only || equal_valued(&first, &s::one());
    let has_correct_trace = trace == ops::pow(&Expr::integer(2), &expr(nqubits.clone()));
    // The matrix is scalar if it's diagonal and the adjusted trace
    // value is equal to 2^nqubits
    m.is_diagonal() == Some(true) && has_correct_trace && is_identity
}

/// Whether `Dagger(gate)*gate` is the identity, and `Dagger(gate)`.
struct Unitary(HashMap<Expr, Option<Expr>>);

impl Unitary {
    fn dagger(&mut self, gate: &Expr) -> Option<Expr> {
        if let Some(v) = self.0.get(gate) {
            return v.clone();
        }
        let d = dagger(gate);
        let size = min_qubits(if gate.is_Pow() { gate.arg(0) } else { gate });
        let v = is_scalar_matrix(&[d.clone(), gate.clone()], &Obj::Expr(size), true).then_some(d);
        self.0.insert(gate.clone(), v.clone());
        v
    }

    /// `ll_op`, `lr_op`, `rl_op` and `rr_op`: moves the first or the last
    /// gate of one side to the same end of the other.
    fn step(&mut self, op: &str, left: &[Expr], right: &[Expr]) -> Option<Rule> {
        let (from, to) = if op.starts_with('l') {
            (left, right)
        } else {
            (right, left)
        };
        let first = op[1..].starts_with('l');
        let gate = if first { from.first() } else { from.last() }?;
        let d = self.dagger(gate)?;
        let mut new_to = to.to_vec();
        let new_from = if first {
            new_to.insert(0, d);
            from[1..].to_vec()
        } else {
            new_to.push(d);
            from[..from.len() - 1].to_vec()
        };
        Some(if op.starts_with('l') {
            (new_from, new_to)
        } else {
            (new_to, new_from)
        })
    }
}

/// `generate_gate_rules(gate_seq)`, for a sequence of gates.
fn generate_gate_rules(gate_seq: &[Expr]) -> Vec<Rule> {
    let mut unitary = Unitary(HashMap::default());
    // Each item in queue is a rule and the number of operations performed.
    // gate_seq starts on the left side, and the right side is empty,
    // implying the presence of an identity.
    let mut queue: VecDeque<(Rule, usize)> = VecDeque::new();
    let mut rules: Vec<Rule> = vec![];
    let mut known: HashSet<Rule> = HashSet::default();
    // Maximum number of operations to perform
    let max_ops = gate_seq.len();
    let start: Rule = (gate_seq.to_vec(), vec![]);
    queue.push_back((start.clone(), 0));
    known.insert(start.clone());
    rules.push(start);
    while let Some(((left, right), ops)) = queue.pop_front() {
        for op in ["ll", "lr", "rl", "rr"] {
            let Some(rule) = unitary.step(op, &left, &right) else {
                continue;
            };
            if !known.contains(&rule) && !known.contains(&(rule.1.clone(), rule.0.clone())) {
                known.insert(rule.clone());
                rules.push(rule.clone());
            }
            // If haven't reached the max limit on operations
            if ops + 1 < max_ops {
                queue.push_back((rule, ops + 1));
            }
        }
    }
    rules
}

/// `generate_equivalent_ids(gate_seq)`, for a sequence of gates.
pub(super) fn equivalent_ids(gate_seq: &[Expr]) -> Vec<Circuit> {
    // the rules with an empty tuple either on the left or right side
    let mut eq_ids: Vec<Circuit> = vec![];
    for (l, r) in generate_gate_rules(gate_seq) {
        let id = if l.is_empty() {
            r
        } else if r.is_empty() {
            l
        } else {
            continue;
        };
        if !eq_ids.contains(&id) {
            eq_ids.push(id);
        }
    }
    eq_ids
}

/// The gates of a tuple or a product; `None` for a number.
fn gates(o: &Obj) -> Option<Circuit> {
    match o {
        Obj::Expr(e) if e.is_a(Tag::Number) => None,
        Obj::Expr(e) if e.is_Mul() => Some(e.args().to_vec()),
        Obj::Tuple(v) => Some(v.iter().cloned().map(expr).collect()),
        Obj::Expr(e) => type_error(format!("object of type '{}' has no len()", e.class_name())),
        _ => type_error("unhashable type: 'list'"),
    }
}

fn tuple(c: &[Expr]) -> Obj {
    Obj::tuple(objs(c))
}

fn set(items: Vec<Obj>) -> Obj {
    crate::parsing::eval::new_set(items)
}

fn rules_obj(rules: &[Rule]) -> Obj {
    set(rules
        .iter()
        .map(|(l, r)| Obj::tuple(vec![tuple(l), tuple(r)]))
        .collect())
}

fn method(class: &str, name: &str, e: &Expr, _: &Args) -> Option<Obj> {
    if class != "GateIdentity" {
        return None;
    }
    let circuit = || mul(e.args().to_vec());
    Some(match name {
        "circuit" => Obj::Expr(circuit()),
        "gate_rules" => rules_obj(&generate_gate_rules(e.args())),
        "equivalent_ids" => set(equivalent_ids(e.args()).iter().map(|c| tuple(c)).collect()),
        "sequence" => tuple(e.args()),
        "__str__" => Obj::str(&circuit().to_string()),
        _ => return None,
    })
}

/// `bfs_identity_search(gate_list, nqubits, max_depth, identity_only)`.
fn bfs_identity_search(
    gate_list: &[Expr],
    nqubits: &Expr,
    max_depth: usize,
    id_only: bool,
) -> Vec<Expr> {
    // SymPy asks the same questions again and again
    let mut scalar: HashMap<(Circuit, bool), bool> = HashMap::default();
    let mut is_scalar = |c: &[Expr], only: bool| {
        *scalar
            .entry((c.to_vec(), only))
            .or_insert_with(|| is_scalar_matrix(c, &Obj::Expr(nqubits.clone()), only))
    };
    // Start with an empty sequence (implicitly contains an IdentityGate)
    let mut queue: VecDeque<Circuit> = VecDeque::from([vec![]]);
    let mut ids: Vec<Expr> = vec![];
    let mut degenerate: HashSet<Circuit> = HashSet::default();
    while let Some(current) = queue.pop_front() {
        for next_gate in gate_list {
            let mut new_circuit = current.clone();
            new_circuit.push(next_gate.clone());
            // Determines if a (strict) subcircuit is a scalar matrix
            let len = new_circuit.len();
            let reducible = (1..len).rev().any(|i| is_scalar(&new_circuit[i..], false));
            // In many cases when the matrix is a scalar value,
            // the evaluated matrix will actually be an integer
            if is_scalar(&new_circuit, id_only) && !degenerate.contains(&new_circuit) && !reducible
            {
                degenerate.extend(equivalent_ids(&new_circuit));
                let id = crate::construct::raw(C::GateIdentity, new_circuit);
                if !ids.contains(&id) {
                    ids.push(id);
                }
            } else if len < max_depth && !reducible {
                queue.push_back(new_circuit);
            }
        }
    }
    ids
}

fn function(name: &str, a: &Args) -> Option<Obj> {
    if crate::parsing::scipy::on() && matches!(name, "is_scalar_matrix" | "is_scalar_sparse_matrix")
    {
        let path = "sympy.physics.quantum.identitysearch#packages.is_scalar_sparse_matrix";
        let f = crate::parsing::pyrun::library::python_object(path)?;
        return Some(dispatch::call(&f, a.pos.clone(), a.kw.clone()));
    }
    let mut a = a.clone();
    let truthy = |o: Option<Obj>| o.is_some_and(|o| o.truthy());
    let circuit = |o: &Obj| -> Circuit { dispatch::iterate(o).into_iter().map(expr).collect() };
    Some(match name {
        "is_scalar_nonsparse_matrix" => {
            let [c, nqubits, only, _] = a.bind(["circuit", "nqubits", "identity_only", "eps"], 3);
            Obj::Bool(is_scalar_matrix(&circuit(&c?), &nqubits?, truthy(only)))
        }
        "is_scalar_sparse_matrix" => {
            let [c, nqubits, only, _] = a.bind(["circuit", "nqubits", "identity_only", "eps"], 3);
            let c = circuit(&c?);
            if !c.iter().all(|e| e.is_a(Tag::Number)) {
                crate::error::not_ported("a matrix of scipy.sparse");
            }
            // represent returns a number
            Obj::Bool(is_scalar_matrix(&c, &nqubits?, truthy(only)))
        }
        "ll_op" | "lr_op" | "rl_op" | "rr_op" => {
            let [left, right] = a.bind(["left", "right"], 2);
            let (left, right) = (left?, right?);
            let is_list = |o: &Obj| matches!(o, Obj::List(_));
            // the side that loses a gate is sliced (keeps its type); the
            // other gets a tuple added, which a list refuses
            let (sliced, added) = if name.starts_with('l') {
                (is_list(&left), is_list(&right))
            } else {
                (is_list(&right), is_list(&left))
            };
            let (l, r) = (circuit(&left), circuit(&right));
            match Unitary(HashMap::default()).step(name, &l, &r) {
                Some(_) if added => crate::error::raise(
                    crate::error::ErrorKind::TypeError,
                    "can only concatenate list (not \"tuple\") to list",
                ),
                Some((l, r)) => {
                    let side = |c: &[Expr], list: bool| {
                        if list { Obj::list(objs(c)) } else { tuple(c) }
                    };
                    let (ll, rl) = if name.starts_with('l') {
                        (sliced, false)
                    } else {
                        (false, sliced)
                    };
                    Obj::tuple(vec![side(&l, ll), side(&r, rl)])
                }
                None => Obj::None,
            }
        }
        "generate_gate_rules" => {
            let [seq, muls] = a.bind(["gate_seq", "return_as_muls"], 1);
            let rules = match gates(&seq?) {
                None => vec![(vec![], vec![])],
                Some(v) => generate_gate_rules(&v),
            };
            if truthy(muls) {
                let product = |c: &Circuit| Obj::Expr(mul(c.clone()));
                set(rules
                    .iter()
                    .map(|(l, r)| Obj::tuple(vec![product(l), product(r)]))
                    .collect())
            } else {
                rules_obj(&rules)
            }
        }
        "generate_equivalent_ids" => {
            let [seq, muls] = a.bind(["gate_seq", "return_as_muls"], 1);
            let Some(v) = gates(&seq?) else {
                return Some(set(vec![Obj::Expr(s::one())]));
            };
            let muls = truthy(muls);
            set(equivalent_ids(&v)
                .iter()
                .map(|c| {
                    if muls {
                        Obj::Expr(mul(c.clone()))
                    } else {
                        tuple(c)
                    }
                })
                .collect())
        }
        "is_degenerate" => {
            let [ids, gate_identity] = a.bind(["identity_set", "gate_identity"], 2);
            let ids = match ids? {
                Obj::Set(v) => v.to_vec(), // (any order will do)
                o => dispatch::iterate(&o),
            };
            let gate_identity = gate_identity?;
            Obj::Bool(ids.into_iter().any(|id| {
                equivalent_ids(expr(id).args())
                    .iter()
                    .any(|c| crate::parsing::eval::py_eq(&tuple(c), &gate_identity))
            }))
        }
        "is_reducible" => {
            let [c, nqubits, begin, end] = a.bind(["circuit", "nqubits", "begin", "end"], 4);
            let (c, nqubits) = (circuit(&c?), expr(nqubits?));
            let at = |o: Option<Obj>| index(&o?)?.as_i64().and_then(|i| usize::try_from(i).ok());
            let (begin, end) = (at(begin)?, at(end)?);
            if end > begin && end > c.len() {
                raise(ErrorKind::IndexError, "tuple index out of range");
            }
            let mut from = (begin..end).rev();
            Obj::Bool(
                from.any(|i| is_scalar_matrix(&c[i..end], &Obj::Expr(nqubits.clone()), false)),
            )
        }
        "bfs_identity_search" => {
            let [gate_list, nqubits, depth, only] =
                a.bind(["gate_list", "nqubits", "max_depth", "identity_only"], 2);
            let gate_list = circuit(&gate_list?);
            let depth = match depth.unwrap_or(Obj::None) {
                Obj::None => 0,
                d => index(&d)?.as_i64()?,
            };
            let depth = if depth <= 0 {
                gate_list.len()
            } else {
                depth as usize
            };
            set(objs(&bfs_identity_search(
                &gate_list,
                &expr(nqubits?),
                depth,
                truthy(only),
            )))
        }
        _ => return None,
    })
}
