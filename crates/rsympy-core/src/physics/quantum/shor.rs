//! `sympy.physics.quantum.shor`: Shor's algorithm. Its main function draws
//! Python's own random numbers.

use super::{Module, items, not_implemented};
use crate::numbers::s;
use crate::parsing::Obj;
use crate::parsing::dispatch;
use crate::parsing::eval::Args;

pub(super) static MODULE: Module = Module {
    name: "shor",
    class_method: |class, name, _, _| match (class, name) {
        ("CMod", "_eval_args") => not_implemented("The CMod gate has not been completed."),
        _ => None,
    },
    function,
    ..Module::NONE
};

fn function(name: &str, a: &Args) -> Option<Obj> {
    let mut a = a.clone();
    Some(match name {
        "getr" => {
            let [x, y, n] = a.bind(["x", "y", "N"], 3);
            let f = "sympy.ntheory.continued_fraction.continued_fraction_periodic";
            let fraction = dispatch::call(&dispatch::object(f, false), vec![x?, y?], vec![]);
            // Now convert into r
            ratioize(&items(&fraction), &n?)
        }
        "ratioize" => {
            let [list, n] = a.bind(["list", "N"], 2);
            ratioize(&items(&list?), &n?)
        }
        _ => return None,
    })
}

/// `ratioize(list, N)`.
fn ratioize(list: &[Obj], n: &Obj) -> Obj {
    if dispatch::binary(">", &list[0], n).truthy() {
        return Obj::Expr(s::zero());
    }
    if list.len() == 1 {
        return list[0].clone();
    }
    dispatch::binary("+", &list[0], &ratioize(&list[1..], n))
}
