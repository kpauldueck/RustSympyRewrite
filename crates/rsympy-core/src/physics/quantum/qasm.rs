//! `sympy.physics.quantum.qasm`: reading circuits written in QASM.

use std::rc::Rc;

use super::gate::cphase;
use super::{args, construct_with, items};
use crate::error::{ErrorKind, not_ported, raise};
use crate::generated::ClassId as C;
use crate::parsing::Obj;
use crate::parsing::dispatch;
use crate::parsing::eval::{self, Args, py_eq, type_name};
use crate::parsing::instance::Inst;
use crate::parsing::protocol::{dict_get, dict_set};

const MODULE: &str = "sympy.physics.quantum.qasm.";
const QASM: &str = "sympy.physics.quantum.qasm.Qasm";

fn text(o: &Obj) -> String {
    match o {
        Obj::Str(s) => s.to_string(),
        o => raise(
            ErrorKind::AttributeError,
            format!("'{}' object is no string", type_name(o)),
        ),
    }
}

/// `trim(line)`.
fn trim(line: &str) -> &str {
    line.split('#').next().expect("one part")
}

fn is_space(line: &str) -> bool {
    !line.is_empty() && line.chars().all(char::is_whitespace)
}

/// `nonblank(args)`.
fn nonblank(lines: &[Obj]) -> Vec<String> {
    lines
        .iter()
        .map(|l| trim(&text(l)).to_string())
        .filter(|l| !is_space(l))
        .collect()
}

/// `fixcommand(c)`: the 'def' command is a keyword of Python.
fn fixcommand(c: &str) -> String {
    match c.to_lowercase().replace('-', "").as_str() {
        "def" => "qdef".to_string(),
        c => c.to_string(),
    }
}

/// `fullsplit(line)`.
fn fullsplit(line: &str) -> (String, Vec<Obj>) {
    let words: Vec<&str> = line.split_whitespace().collect();
    let Some((command, rest)) = words.split_first() else {
        raise(ErrorKind::IndexError, "list index out of range");
    };
    let rest = rest.join(" ");
    let rest = rest.split(',').map(|s| Obj::str(s.trim())).collect();
    (fixcommand(command), rest)
}

/// `stripquotes(s)`.
fn stripquotes(s: &str) -> String {
    s.replace(['"', '\''], "")
}

/// `get_index(target, labels)`: qubits are numbered from the last.
fn get_index(target: &Obj, labels: &[Obj]) -> Obj {
    let Some(i) = labels.iter().position(|l| py_eq(l, target)) else {
        raise(ErrorKind::ValueError, format!("{target:?} is not in list"));
    };
    Obj::Int(((labels.len() - i - 1) as i64).into())
}

/// The module's functions, by their dotted path.
pub(super) fn function(path: &str, a: &mut Args) -> Option<Obj> {
    let name = path.strip_prefix(MODULE)?;
    Some(match name {
        "read_qasm" => {
            let [lines] = a.bind(["lines"], 1);
            let lines = text(&lines?).lines().map(Obj::str).collect();
            dispatch::call(&dispatch::object(QASM, true), lines, vec![])
        }
        "flip_index" => {
            let [i, n] = a.bind(["i", "n"], 2);
            let one = Obj::Int(1i64.into());
            dispatch::binary("-", &dispatch::binary("-", &n?, &i?), &one)
        }
        "trim" => {
            let [line] = a.bind(["line"], 1);
            Obj::str(trim(&text(&line?)))
        }
        "nonblank" => {
            let [lines] = a.bind(["args"], 1);
            let lines = nonblank(&dispatch::iterate(&lines?));
            Obj::list(lines.iter().map(|l| Obj::str(l)).collect())
        }
        "get_index" => {
            let [target, labels] = a.bind(["target", "labels"], 2);
            get_index(&target?, &items(&labels?))
        }
        "get_indices" => {
            let [targets, labels] = a.bind(["targets", "labels"], 2);
            let labels = items(&labels?);
            let v = items(&targets?)
                .iter()
                .map(|t| get_index(t, &labels))
                .collect();
            Obj::list(v)
        }
        "fullsplit" => {
            let [line] = a.bind(["line"], 1);
            let (command, rest) = fullsplit(&text(&line?));
            Obj::tuple(vec![Obj::str(&command), Obj::list(rest)])
        }
        "fixcommand" => {
            let [c] = a.bind(["c"], 1);
            Obj::str(&fixcommand(&text(&c?)))
        }
        "stripquotes" => {
            let [s] = a.bind(["s"], 1);
            Obj::str(&stripquotes(&text(&s?)))
        }
        _ => return None,
    })
}

/// The methods of `Qasm`.
pub(super) fn method(owner: &str, name: &str, q: &Rc<Inst>, a: &mut Args) -> Option<Obj> {
    if owner != QASM {
        return None;
    }
    if name == "__init__" {
        q.set("defs", Obj::dict(vec![]));
        q.set("circuit", Obj::list(vec![]));
        q.set("labels", Obj::list(vec![]));
        q.set("inits", Obj::dict(vec![]));
        add(q, &a.pos);
        let kwargs = a.kw.iter().map(|(k, v)| (Obj::str(k), v.clone()));
        q.set("kwargs", Obj::dict(kwargs.collect()));
        return Some(Obj::None);
    }
    let labels = || items(&q.attr("labels"));
    let index_of = |o: &Obj| get_index(o, &labels());
    let mut one_gate = |cls: C| {
        let [arg] = a.bind(["arg"], 1);
        append(q, new(cls, vec![index_of(&arg.expect("required"))]))
    };
    Some(match name {
        // (CircuitPlot.__init__)
        "plot" => {
            let path = "sympy.physics.quantum.circuitplot";
            let Some(plot) = crate::parsing::matplotlib::sympy(path, "CircuitPlot") else {
                crate::error::raise(
                    crate::error::ErrorKind::ImportError,
                    "numpy or matplotlib not available.",
                )
            };
            let circuit = method(owner, "get_circuit", q, a)?;
            let mut names = labels();
            names.reverse();
            let n = Obj::Int(names.len().into());
            let kw = vec![
                ("labels".to_string(), Obj::list(names)),
                ("inits".to_string(), q.attr("inits")),
            ];
            crate::parsing::dispatch::call(&plot, vec![circuit, n], kw);
            Obj::None
        }
        "x" => one_gate(C::XGate),
        "z" => one_gate(C::ZGate),
        "h" => one_gate(C::HadamardGate),
        "s" => one_gate(C::PhaseGate),
        "t" => one_gate(C::TGate),
        "measure" => one_gate(C::Mz),
        "cnot" | "swap" | "cphase" | "cx" | "cz" => {
            let [a1, a2] = a.bind(["a1", "a2"], 2);
            let (i, j) = (index_of(&a1?), index_of(&a2?));
            let gate = match name {
                "cnot" => new(C::CNotGate, vec![i, j]),
                "swap" => new(C::SwapGate, vec![i, j]),
                "cphase" => Obj::Expr(cphase(&i, &j)),
                "cx" => new(C::CGate, vec![i, new(C::XGate, vec![j])]),
                _ => new(C::CGate, vec![i, new(C::ZGate, vec![j])]),
            };
            append(q, gate)
        }
        "toffoli" => {
            let [a1, a2, a3] = a.bind(["a1", "a2", "a3"], 3);
            let controls = Obj::tuple(vec![index_of(&a1?), index_of(&a2?)]);
            let gate = new(C::XGate, vec![index_of(&a3?)]);
            append(q, new(C::CGateS, vec![controls, gate]))
        }
        "nop" | "defbox" => Obj::None,
        "add" => {
            add(q, &a.pos);
            Obj::None
        }
        "qubit" => {
            let [arg, init] = a.bind(["arg", "init"], 1);
            let arg = arg?;
            q.attr("labels").as_list().borrow_mut().push(arg.clone());
            if let Some(init) = init.filter(Obj::truthy) {
                dict_set(q.attr("inits").as_dict(), &arg, init);
            }
            Obj::None
        }
        "index" => {
            let [arg] = a.bind(["arg"], 1);
            index_of(&arg?)
        }
        "indices" => {
            let [v] = a.bind(["args"], 1);
            Obj::list(items(&v?).iter().map(index_of).collect())
        }
        "get_labels" => Obj::list(labels().into_iter().rev().collect()),
        "get_circuit" => {
            // prod(reversed(self.circuit))
            let gates = items(&q.attr("circuit"));
            let one = Obj::Int(1i64.into());
            gates
                .iter()
                .rev()
                .fold(one, |p, g| dispatch::binary("*", &p, g))
        }
        "qdef" => {
            let [name, ncontrols, symbol] = a.bind(["name", "ncontrols", "symbol"], 3);
            let command = fixcommand(&text(&name?));
            let symbol = Obj::str(&text(&symbol?).replace(['"', '\''], ""));
            let int = dispatch::object("builtins.int", true);
            let made = match dispatch::call(&int, vec![ncontrols?], vec![]) {
                Obj::Int(n) if n > rsympy_num::Int::ZERO => "CreateCGate",
                _ => "CreateOneQubitGate",
            };
            let made = super::function("circuitplot", made, vec![symbol]);
            let defs = q.attr("defs");
            let mut defs = defs.as_dict().borrow_mut();
            let command = Obj::str(&command);
            match defs.iter_mut().find(|(k, _)| py_eq(k, &command)) {
                Some(slot) => slot.1 = made,
                None => defs.push((command, made)),
            }
            Obj::None
        }
        _ => return None,
    })
}

fn new(cls: C, v: Vec<Obj>) -> Obj {
    construct_with(cls, &args(v, &vec![]))
}

fn append(q: &Rc<Inst>, gate: Obj) -> Obj {
    q.attr("circuit").as_list().borrow_mut().push(gate);
    Obj::None
}

/// `Qasm.add(*lines)`.
fn add(q: &Rc<Inst>, lines: &[Obj]) {
    for line in nonblank(lines) {
        let (command, rest) = fullsplit(&line);
        // defs come first, since you can override built-in
        let made = dict_get(q.attr("defs").as_dict(), &Obj::str(&command));
        if let Some(f) = made.filter(Obj::truthy) {
            let mut indices = items(&q_call(q, "indices", vec![Obj::list(rest)]));
            let args = match (indices.pop(), indices.is_empty()) {
                (Some(target), true) => vec![target],
                (Some(target), false) => vec![Obj::list(indices), target],
                (None, _) => raise(ErrorKind::IndexError, "list index out of range"),
            };
            append(q, eval::call(&f, args, vec![]));
            continue;
        }
        match q.class.lookup(&command) {
            Some(_) => drop(q_call(q, &command, rest)),
            None if command.starts_with("__") || q.find(&command).is_some() => {
                not_ported(format!("Qasm.add: the command {command}"))
            }
            None => {} // (prints that it is not defined)
        }
    }
}

fn q_call(q: &Rc<Inst>, name: &str, rest: Vec<Obj>) -> Obj {
    Obj::Inst(q.clone()).call_method(name, rest)
}
