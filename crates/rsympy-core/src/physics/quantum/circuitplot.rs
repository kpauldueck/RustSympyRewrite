//! `sympy.physics.quantum.circuitplot`: the labels of the wires. (The plots
//! need matplotlib.)

use super::Module;
use crate::error::not_ported;
use crate::parsing::eval::{self, Args, py_eq, type_name};
use crate::parsing::pyrun::{Native, classes};
use crate::parsing::{Obj, dispatch};

pub(super) static MODULE: Module = Module {
    name: "circuitplot",
    function,
    ..Module::NONE
};

/// `"%s" % o`.
fn text(o: &Obj) -> String {
    match dispatch::call(
        &dispatch::object("builtins.str", true),
        vec![o.clone()],
        vec![],
    ) {
        Obj::Str(s) => s.to_string(),
        _ => unreachable!("str() gives a string"),
    }
}

fn function(name: &str, a: &Args) -> Option<Obj> {
    let mut a = a.clone();
    Some(match name {
        "render_label" => {
            let [label, inits] = a.bind(["label", "inits"], 1);
            let label = label.expect("required");
            let init = match &inits {
                None => None,
                Some(Obj::Dict(d)) => {
                    let d = d.borrow();
                    d.iter()
                        .find(|(k, _)| py_eq(k, &label))
                        .map(|(_, v)| v.clone())
                }
                Some(o) => not_ported(format!("render_label with a {}", type_name(o))),
            };
            let label = text(&label);
            match init.filter(Obj::truthy) {
                Some(init) => Obj::str(&format!(
                    r"$\left|{label}\right\rangle=\left|{}\right\rangle$",
                    text(&init)
                )),
                None => Obj::str(&format!(r"$\left|{label}\right\rangle$")),
            }
        }
        "labeller" => {
            let [n, symbol] = a.bind(["n", "symbol"], 1);
            let symbol = symbol.map_or("q".to_string(), |s| text(&s));
            let range = dispatch::object("builtins.range", true);
            let n = dispatch::iterate(&dispatch::call(&range, vec![n?], vec![])).len();
            let labels = (0..n).rev().map(|i| Obj::str(&format!("{symbol}_{i}")));
            Obj::list(labels.collect())
        }
        "CreateOneQubitGate" => {
            let [name, latexname] = a.bind(["name", "latexname"], 1);
            one_qubit_gate(name?, latexname)
        }
        "CreateCGate" => {
            let [name, latexname] = a.bind(["name", "latexname"], 1);
            Native::returned(Native::CONTROLLED, vec![one_qubit_gate(name?, latexname)])
        }
        _ => return None,
    })
}

/// `CreateOneQubitGate(name, latexname)`: a class derived from `OneQubitGate`.
fn one_qubit_gate(name: Obj, latexname: Option<Obj>) -> Obj {
    let latexname = latexname.filter(Obj::truthy).unwrap_or(name.clone());
    let Obj::Str(text) = &name else {
        not_ported(format!("CreateOneQubitGate of a {}", type_name(&name)))
    };
    let base = dispatch::object("sympy.physics.quantum.gate.OneQubitGate", true);
    let attributes = vec![
        ("gate_name".to_string(), name.clone()),
        ("gate_name_latex".to_string(), latexname),
    ];
    classes::made(&format!("{text}Gate"), vec![base], attributes)
}

/// `ControlledGate(ctrls, target)` of `CreateCGate`.
pub(crate) fn controlled_gate(gate: &Obj, ctrls: &Obj, target: Obj) -> Obj {
    let controls = Obj::tuple(super::items(ctrls));
    let gate = eval::call(gate, vec![target], vec![]);
    let cgate = dispatch::object("sympy.physics.quantum.gate.CGate", true);
    eval::call(&cgate, vec![controls, gate], vec![])
}
