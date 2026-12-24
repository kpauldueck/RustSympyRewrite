//! `sympy.physics.quantum.circuitplot`: the labels. The drawing needs
//! matplotlib.

use super::Module;
use crate::error::ErrorKind;
use crate::error::raise;
use crate::parsing::eval::index;
use crate::parsing::pyobj::Obj;
use crate::physics::py;

pub(super) static MODULE: Module = Module {
    name: "circuitplot",
    function: |name, a| {
        let mut a = a.clone();
        Some(match name {
            "labeller" => {
                let [n, symbol] = a.bind(["n", "symbol"], 1);
                let n = index(&n?).and_then(|n| n.as_i64()).unwrap_or_else(|| {
                    raise(
                        ErrorKind::TypeError,
                        "object cannot be interpreted as an integer",
                    )
                });
                let symbol = symbol.map_or("q".to_string(), |s| py::str(&s));
                let label = |i| Obj::str(&format!("{symbol}_{i}"));
                Obj::list((0..n).rev().map(label).collect())
            }
            "render_label" => {
                let [label, inits] = a.bind(["label", "inits"], 1);
                let label = label?;
                let init = inits.map(|d| py::method(&d, "get", [&label]));
                let ket = |o: &Obj| format!("\\left|{}\\right\\rangle", py::str(o));
                Obj::str(&match init.filter(Obj::truthy) {
                    Some(init) => format!("${}={}$", ket(&label), ket(&init)),
                    None => format!("${}$", ket(&label)),
                })
            }
            _ => return None,
        })
    },
    ..Module::NONE
};
