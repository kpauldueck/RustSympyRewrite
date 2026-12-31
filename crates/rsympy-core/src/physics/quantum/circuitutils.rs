//! `sympy.physics.quantum.circuitutils`: finding and replacing parts of
//! circuits.

use rsympy_num::Int;

use super::gate::is_gate;
use super::identitysearch::equivalent_ids;
use super::{Module, args, construct_with, expr, objs};
use crate::compare::{SortKey, default_sort_key, key_eq, key_lt, py_sort_by};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::parsing::Obj;
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, index, py_eq, sympify, type_error, type_name};
use crate::parsing::protocol::dict_get;

pub(super) static MODULE: Module = Module {
    name: "circuitutils",
    function,
    ..Module::NONE
};

/// `if isinstance(o, Mul): o = o.args`.
fn unpack(o: Obj) -> Obj {
    match &o {
        Obj::Expr(e) if e.is_Mul() => Obj::tuple(objs(e.args())),
        _ => o,
    }
}

/// The items of a circuit.
fn sequence(o: &Obj) -> Vec<Obj> {
    match o {
        Obj::Tuple(t) => t.to_vec(),
        Obj::List(l) => l.borrow().clone(),
        Obj::Expr(e) if e.is_cls(C::Tuple) => objs(e.args()),
        // ("this is applicable to strings")
        Obj::Str(s) => s.chars().map(|c| Obj::str(&c.to_string())).collect(),
        // (its items are not asked for)
        Obj::Dict(d) if d.borrow().len() <= 2 => vec![Obj::None; d.borrow().len()],
        Obj::Expr(e) => type_error(format!("object of type '{}' has no len()", e.class_name())),
        _ => not_ported(format!("a circuit that is a {}", type_name(o))),
    }
}

/// `kmp_table(word)`.
fn kmp_table(word: &[Obj]) -> Vec<i64> {
    // Current position in subcircuit
    let mut pos = 2;
    // Beginning position of candidate substring that
    // may reappear later in word
    let mut cnd = 0;
    // The 'partial match' table that helps one determine
    // the next location to start substring search
    let mut table: Vec<i64> = vec![-1, 0];
    while pos < word.len() {
        if py_eq(&word[pos - 1], &word[cnd]) {
            cnd += 1;
            table.push(cnd as i64);
            pos += 1;
        } else if cnd > 0 {
            cnd = table[cnd] as usize;
        } else {
            table.push(0);
            pos += 1;
        }
    }
    table
}

/// `find_subcircuit(circuit, subcircuit, start, end)`.
fn find_subcircuit(circuit: &[Obj], subcircuit: &[Obj], start: i64, end: i64) -> i64 {
    if subcircuit.is_empty() || subcircuit.len() > circuit.len() {
        return -1;
    }
    let end = if end < 1 { circuit.len() as i64 } else { end };
    // Location in circuit
    let mut pos = start;
    // Location in the subcircuit
    let mut at = 0;
    let table = kmp_table(subcircuit);
    let len = circuit.len() as i64;
    while pos + (at as i64) < end {
        let i = pos + at as i64;
        let i = if i < 0 { i + len } else { i };
        if !(0..len).contains(&i) {
            raise(ErrorKind::IndexError, "tuple index out of range");
        }
        if py_eq(&subcircuit[at], &circuit[i as usize]) {
            at += 1;
        } else {
            pos = pos + at as i64 - table[at];
            at = table[at].max(0) as usize;
        }
        if at == subcircuit.len() {
            return pos;
        }
    }
    -1
}

/// `replace_subcircuit(circuit, subcircuit, replace, pos)`.
fn replace_subcircuit(circuit: &Obj, subcircuit: &Obj, replace: &Obj, pos: i64) -> Obj {
    let (v, sub) = (sequence(circuit), sequence(subcircuit));
    // Look for the subcircuit starting at pos
    let loc = find_subcircuit(&v, &sub, pos.max(0), 0);
    if loc < 0 {
        return circuit.clone();
    }
    // Recombine the left and right side gates into a circuit
    let part = |items: &[Obj]| match circuit {
        Obj::List(_) => Obj::list(items.to_vec()),
        _ => Obj::tuple(items.to_vec()),
    };
    let left = part(&v[..loc as usize]);
    let right = part(&v[loc as usize + sub.len()..]);
    dispatch::binary("+", &dispatch::binary("+", &left, replace), &right)
}

/// `convert_to_real_indices(seq, qubit_map)`, with the map sympified.
fn convert_to_real_indices(seq: &[Obj], qubit_map: &Obj) -> Vec<Obj> {
    seq.iter()
        .map(|item| match item {
            // Nested items, so recurse
            Obj::Expr(e) if is_gate(e) => {
                let v = convert_to_real_indices(&objs(e.args()), qubit_map);
                construct_with(e.cls(), &args(v, &vec![]))
            }
            Obj::Tuple(v) => Obj::tuple(convert_to_real_indices(v, qubit_map)),
            Obj::Expr(e) if e.is_cls(C::Tuple) => {
                Obj::tuple(convert_to_real_indices(&objs(e.args()), qubit_map))
            }
            item => dict_get(qubit_map.as_dict(), item)
                .unwrap_or_else(|| raise(ErrorKind::KeyError, format!("{item:?}"))),
        })
        .collect()
}

/// The state of `convert_to_symbolic_indices(seq, start, gen, qubit_map)`,
/// which its recursive calls hand on.
struct Symbolic {
    /// `cur_ndx`.
    index: Obj,
    /// `index_gen`.
    numbers: Obj,
    /// `ndx_map`: real indices by symbolic ones.
    map: Vec<(Obj, Obj)>,
}

impl Symbolic {
    fn new(start: Option<Obj>, gener: Option<Obj>, map: Vec<(Obj, Obj)>) -> Symbolic {
        let f = dispatch::object("sympy.utilities.iterables.numbered_symbols", false);
        let options = vec![
            ("prefix".to_string(), Obj::str("i")),
            ("start".to_string(), Obj::Int((-1).into())),
        ];
        let numbers = dispatch::call(&f, vec![], options);
        let index = next(&numbers);
        Symbolic {
            index: start.unwrap_or(index),
            numbers: gener.unwrap_or(numbers),
            map,
        }
    }

    fn convert(&mut self, seq: &[Obj]) -> Vec<Obj> {
        // (what is inverted later in the dict wins)
        let mut inverse: Vec<(Obj, Obj)> = invert(&self.map);
        let mut out = vec![];
        for item in seq {
            let nested = match item {
                Obj::Expr(e) if is_gate(e) || e.is_cls(C::Tuple) => Some(objs(e.args())),
                Obj::Tuple(v) => Some(v.to_vec()),
                _ => None,
            };
            let new = if let Some(v) = nested {
                let v = self.convert(&v);
                inverse = invert(&self.map);
                match item {
                    Obj::Expr(e) if is_gate(e) => construct_with(e.cls(), &args(v, &vec![])),
                    _ => Obj::tuple(v),
                }
            } else if let Some((_, v)) = inverse.iter().find(|(k, _)| py_eq(k, item)).cloned() {
                v
            } else {
                self.index = next(&self.numbers);
                insert(&mut self.map, self.index.clone(), item.clone());
                insert(&mut inverse, item.clone(), self.index.clone());
                self.index.clone()
            };
            out.push(new);
        }
        out
    }
}

/// `next(numbers)`.
fn next(numbers: &Obj) -> Obj {
    match numbers {
        Obj::Iter(i) => i
            .next()
            .unwrap_or_else(|| not_ported("a generator that ends")),
        _ => unreachable!("a generator"),
    }
}

/// `d[k] = v`.
fn insert(d: &mut Vec<(Obj, Obj)>, k: Obj, v: Obj) {
    match d.iter_mut().find(|(x, _)| py_eq(x, &k)) {
        Some(slot) => slot.1 = v,
        None => d.push((k, v)),
    }
}

/// `create_inverse_map(d)`.
fn invert(d: &[(Obj, Obj)]) -> Vec<(Obj, Obj)> {
    let mut out = vec![];
    for (k, v) in d {
        insert(&mut out, v.clone(), k.clone());
    }
    out
}

/// `default_sort_key` of tuples of expressions: their length, then their
/// items' keys.
fn sort_circuits(v: Vec<Vec<Expr>>) -> Vec<Vec<Expr>> {
    let mut keyed: Vec<(Vec<SortKey>, Vec<Expr>)> = v
        .into_iter()
        .map(|c| (c.iter().map(|e| default_sort_key(e, None)).collect(), c))
        .collect();
    py_sort_by(&mut keyed, |(a, _), (b, _)| {
        if a.len() != b.len() {
            return a.len() < b.len();
        }
        a.iter()
            .zip(b)
            .find(|(x, y)| !key_eq(x, y))
            .is_some_and(|(x, y)| key_lt(x, y))
    });
    keyed.into_iter().map(|(_, c)| c).collect()
}

/// `flatten_ids(ids)`.
fn flatten_ids(ids: &Obj) -> Vec<Vec<Expr>> {
    let ids = match ids {
        Obj::Set(v) => v.to_vec(), // sorted below
        o => sequence(o),
    };
    let all = ids
        .into_iter()
        .flat_map(|id| {
            let id = expr(id);
            if !id.is_instance("sympy.physics.quantum.identitysearch.GateIdentity") {
                raise(ErrorKind::AttributeError, "no attribute 'equivalent_ids'");
            }
            sort_circuits(equivalent_ids(id.args()))
        })
        .collect();
    sort_circuits(all)
}

/// `_randrange(seed)`: SymPy's own generator, or the numbers of a list.
struct RandRange(Option<Vec<i64>>);

impl RandRange {
    fn new(seed: &Obj) -> RandRange {
        match seed {
            Obj::None => RandRange(None),
            Obj::Int(i) => {
                crate::ctx::with_nt(|nt| nt.rng.seed(i));
                RandRange(None)
            }
            Obj::List(_) | Obj::Tuple(_) => {
                let mut v: Vec<i64> = sequence(seed).iter().map(small).collect();
                v.reverse();
                RandRange(Some(v))
            }
            _ => raise(ErrorKind::ValueError, "_randrange got an unexpected arg"),
        }
    }

    /// `randrange(n)`.
    fn give(&mut self, n: usize) -> usize {
        if n < 1 {
            raise(ErrorKind::ValueError, "_randrange got empty range");
        }
        let Some(v) = &mut self.0 else {
            let zero = Int::from(0i64);
            let i = crate::ctx::with_nt(|nt| nt.rng.randrange(&zero, &Int::from(n as i64)));
            let i = i.ok().and_then(|i| i.as_i64());
            return i.expect("the range is not empty") as usize;
        };
        loop {
            match v.pop() {
                Some(x) if (0..n as i64).contains(&x) => return x as usize,
                Some(_) => {}
                None => raise(ErrorKind::ValueError, "_randrange sequence was too short"),
            }
        }
    }
}

fn small(o: &Obj) -> i64 {
    index(o)
        .and_then(|i| i.as_i64())
        .unwrap_or_else(|| type_error(format!("a {} where an int is expected", type_name(o))))
}

fn function(name: &str, a: &Args) -> Option<Obj> {
    let mut a = a.clone();
    let or_zero = |o: Option<Obj>| o.map_or(0, |o| small(&o));
    let int = |i: i64| Obj::Int(i.into());
    Some(match name {
        "kmp_table" => {
            let [word] = a.bind(["word"], 1);
            Obj::list(kmp_table(&sequence(&word?)).into_iter().map(int).collect())
        }
        "find_subcircuit" => {
            let [circuit, sub, start, end] = a.bind(["circuit", "subcircuit", "start", "end"], 2);
            int(find_subcircuit(
                &sequence(&unpack(circuit?)),
                &sequence(&unpack(sub?)),
                or_zero(start),
                or_zero(end),
            ))
        }
        "replace_subcircuit" => {
            let [circuit, sub, replace, pos] =
                a.bind(["circuit", "subcircuit", "replace", "pos"], 2);
            let replace = match replace {
                None | Some(Obj::None) => Obj::tuple(vec![]),
                Some(r) => unpack(r),
            };
            replace_subcircuit(&unpack(circuit?), &unpack(sub?), &replace, or_zero(pos))
        }
        "convert_to_symbolic_indices" => {
            let [seq, start, gener, map] = a.bind(["seq", "start", "gen", "qubit_map"], 1);
            let given = |o: Option<Obj>| o.filter(|o| !matches!(o, Obj::None));
            let start = match given(start) {
                Some(Obj::Expr(e)) if e.is_Symbol() => Some(Obj::Expr(e)),
                None => None,
                Some(o) => type_error(format!("Expected Symbol for starting index, got {o:?}.")),
            };
            let gener = match given(gener) {
                Some(o @ Obj::Iter(_)) => Some(o),
                None => None,
                Some(o) => type_error(format!("Expected a generator, got {o:?}.")),
            };
            let map = match given(map) {
                Some(Obj::Dict(d)) => d
                    .borrow()
                    .iter()
                    .map(|(k, v)| (k.clone(), sympify(v)))
                    .collect(),
                None => vec![],
                Some(o) => type_error(format!("Expected dict for existing map, got {o:?}.")),
            };
            let seq = sequence(&unpack(seq?));
            let mut state = Symbolic::new(start, gener, map);
            let v = state.convert(&seq);
            Obj::tuple(vec![
                Obj::tuple(v),
                Obj::dict(state.map),
                state.index,
                state.numbers,
            ])
        }
        "convert_to_real_indices" => {
            let [seq, map] = a.bind(["seq", "qubit_map"], 2);
            let Obj::Dict(map) = map? else {
                type_error("Expected dict for qubit_map");
            };
            let map = map
                .borrow()
                .iter()
                .map(|(k, v)| (k.clone(), sympify(v)))
                .collect();
            let seq = sequence(&unpack(seq?));
            Obj::tuple(convert_to_real_indices(&seq, &Obj::dict(map)))
        }
        "random_reduce" => {
            let [circuit, ids, seed] = a.bind(["circuit", "gate_ids", "seed"], 2);
            let (circuit, ids) = (circuit?, ids?);
            if !ids.truthy() {
                return Some(circuit);
            }
            let circuit = unpack(circuit);
            let mut ids = flatten_ids(&ids);
            // Create the random integer generator with the seed
            let mut randrange = RandRange::new(&seed.unwrap_or(Obj::None));
            // Look for an identity in the circuit
            let v = sequence(&circuit);
            while !ids.is_empty() {
                let i = randrange.give(ids.len());
                let id = objs(&ids.remove(i));
                if find_subcircuit(&v, &id, 0, 0) != -1 {
                    let id = Obj::tuple(id);
                    return Some(replace_subcircuit(&circuit, &id, &Obj::tuple(vec![]), 0));
                }
            }
            // no identity was found
            circuit
        }
        "random_insert" => {
            let [circuit, choices, seed] = a.bind(["circuit", "choices", "seed"], 2);
            let (circuit, choices) = (circuit?, choices?);
            if !choices.truthy() {
                return Some(circuit);
            }
            let mut circuit = sequence(&unpack(circuit));
            // get the location in the circuit and the element to insert from
            // choices
            let mut randrange = RandRange::new(&seed.unwrap_or(Obj::None));
            let loc = randrange.give(circuit.len() + 1);
            let choices = sequence(&choices);
            let choice = sequence(&choices[randrange.give(choices.len())]);
            circuit.splice(loc..loc, choice);
            Obj::tuple(circuit)
        }
        "flatten_ids" => {
            let [ids] = a.bind(["ids"], 1);
            let ids = flatten_ids(&ids?);
            Obj::list(ids.iter().map(|c| Obj::tuple(objs(c))).collect())
        }
        _ => return None,
    })
}
