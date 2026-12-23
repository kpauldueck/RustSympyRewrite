//! `sympy.physics.biomechanics.activation`: how a muscle's activation
//! follows its excitation.

use std::rc::Rc;

use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::functions::call;
use crate::generated::ClassId as C;
use crate::numbers::{float_from_str, s};
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, py_eq, sympify_strict};
use crate::parsing::instance::{Inst, int, same_class};
use crate::parsing::objects::{getattr, setattr};
use crate::parsing::pyobj::Obj;
use crate::physics::vector::functions::dynamicsymbols;

pub(crate) const BASE: &str = "sympy.physics.biomechanics.activation.ActivationBase";
pub(crate) const ZEROTH: &str = "sympy.physics.biomechanics.activation.ZerothOrderActivation";
pub(crate) const FIRST: &str =
    "sympy.physics.biomechanics.activation.FirstOrderActivationDeGroote2016";

/// `Matrix(items)`.
pub(crate) fn matrix(items: Vec<Obj>) -> Obj {
    let class = dispatch::object("sympy.matrices.dense.MutableDenseMatrix", true);
    dispatch::call(&class, vec![Obj::list(items)], vec![])
}

/// `zeros(rows, cols)`.
pub(crate) fn zeros(rows: i64, cols: i64) -> Obj {
    let zeros = dispatch::object("sympy.matrices.dense.zeros", false);
    dispatch::call(&zeros, vec![int(rows), int(cols)], vec![])
}

/// `repr(o)`.
pub(crate) fn repr(o: &Obj) -> String {
    text("builtins.repr", false, o)
}

/// `str(o)`.
pub(crate) fn str_(o: &Obj) -> String {
    text("builtins.str", true, o)
}

fn text(function: &str, is_class: bool, o: &Obj) -> String {
    match dispatch::call(
        &dispatch::object(function, is_class),
        vec![o.clone()],
        vec![],
    ) {
        Obj::Str(s) => s.to_string(),
        _ => unreachable!("{function} gives a string"),
    }
}

/// `Matrix([c for c in constants if not c.is_number])`, or `zeros(0, 1)`
/// if there are none.
pub(crate) fn symbolic_constants(constants: Vec<Obj>) -> Obj {
    let symbolic: Vec<Obj> = constants
        .into_iter()
        .filter(|c| !dispatch::attribute(c, "is_number").truthy())
        .collect();
    if symbolic.is_empty() {
        zeros(0, 1)
    } else {
        matrix(symbolic)
    }
}

/// `ActivationBase.__init__`.
fn init(obj: &Rc<Inst>, name: &Obj) {
    let text = str_(name);
    setattr(obj, "name", Obj::str(&text));
    obj.set("_e", dynamicsymbols(&format!("e_{text}")));
    obj.set("_a", dynamicsymbols(&format!("a_{text}")));
}

/// The methods of the three classes.
pub(crate) fn method(owner: &str, name: &str, obj: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    Some(match (owner, name) {
        (BASE, "__init__") => {
            let [n] = args.bind(["name"], 1);
            init(obj, &n.expect("required"));
            Obj::None
        }
        (ZEROTH, "__init__") => {
            let [n] = args.bind(["name"], 1);
            init(obj, &n.expect("required"));
            // Zeroth-order activation dynamics has activation equal
            // excitation so overwrite the symbol for activation with the
            // excitation symbol.
            obj.set("_a", obj.attr("_e"));
            Obj::None
        }
        (FIRST, "__init__") => {
            let [n, tau_a, tau_d, b] = args.bind(
                [
                    "name",
                    "activation_time_constant",
                    "deactivation_time_constant",
                    "smoothing_rate",
                ],
                1,
            );
            init(obj, &n.expect("required"));
            // (the symbols are named after self.name)
            for (name, v) in [
                ("activation_time_constant", tau_a),
                ("deactivation_time_constant", tau_d),
                ("smoothing_rate", b),
            ] {
                setattr(obj, name, v.unwrap_or(Obj::None));
            }
            Obj::None
        }
        (BASE | FIRST, "__eq__") => {
            let [other] = args.bind(["other"], 1);
            let Some(Obj::Inst(other)) = other else {
                return Some(Obj::Bool(false));
            };
            let names: &[&str] = if owner == BASE {
                &["name"]
            } else {
                &["name", "tau_a", "tau_d", "b"]
            };
            Obj::Bool(
                same_class(obj, &other)
                    && names
                        .iter()
                        .all(|n| py_eq(&getattr(obj, n), &getattr(&other, n))),
            )
        }
        (BASE, "__repr__") => Obj::str(&format!(
            "{}({})",
            obj.class.name(),
            repr(&getattr(obj, "name"))
        )),
        (FIRST, "__repr__") => Obj::str(&format!(
            "{}({}, activation_time_constant={}, deactivation_time_constant={}, \
             smoothing_rate={})",
            obj.class.name(),
            repr(&getattr(obj, "name")),
            repr(&getattr(obj, "tau_a")),
            repr(&getattr(obj, "tau_d")),
            repr(&getattr(obj, "b")),
        )),
        (ZEROTH, "rhs") => {
            args.bind::<0>([], 0);
            zeros(0, 1)
        }
        (FIRST, "rhs") => {
            args.bind::<0>([], 0);
            matrix(vec![Obj::Expr(da_eqn(obj))])
        }
        _ => return None,
    })
}

/// `FirstOrderActivationDeGroote2016._da_eqn`, kept in the object's
/// `__dict__` as `cached_property` does.
fn da_eqn(obj: &Rc<Inst>) -> Expr {
    if let Some(Obj::Expr(e)) = obj.get("_da_eqn") {
        return e;
    }
    let get = |n: &str| sympify_strict(&obj.attr(n));
    let (b, e, a) = (&get("_b"), &get("_e"), &get("_a"));
    let half = &s::half();
    let a0 = half * call(C::Tanh, vec![b * (e - a)]);
    let a1 = half + Expr::rational(3, 2) * a;
    let a2 = (half + &a0) / (get("_tau_a") * &a1);
    let a3 = a1 * (half - a0) / get("_tau_d");
    let eqn = (a2 + a3) * (e - a);
    obj.set("_da_eqn", Obj::Expr(eqn.clone()));
    eqn
}

/// The properties of the three classes.
pub(crate) fn property(owner: &str, name: &str, obj: &Rc<Inst>) -> Option<Obj> {
    let first = owner == FIRST;
    Some(match (owner, name) {
        (BASE, "excitation" | "e") => obj.attr("_e"),
        (BASE, "activation" | "a") => obj.attr("_a"),
        (ZEROTH | FIRST, "order") => int(i64::from(first)),
        (ZEROTH, "state_vars" | "x" | "constants" | "p" | "F") => zeros(0, 1),
        (ZEROTH | FIRST, "input_vars" | "r") => matrix(vec![obj.attr("_e")]),
        (ZEROTH, "M") => matrix(vec![]),
        (FIRST, "state_vars" | "x") => matrix(vec![obj.attr("_a")]),
        (FIRST, "constants" | "p") => {
            symbolic_constants(vec![obj.attr("_tau_a"), obj.attr("_tau_d"), obj.attr("_b")])
        }
        (FIRST, "M") => matrix(vec![Obj::Expr(s::one())]),
        (FIRST, "F") => matrix(vec![Obj::Expr(da_eqn(obj))]),
        (FIRST, "_da_eqn") => Obj::Expr(da_eqn(obj)),
        (FIRST, "activation_time_constant" | "tau_a") => obj.attr("_tau_a"),
        (FIRST, "deactivation_time_constant" | "tau_d") => obj.attr("_tau_d"),
        (FIRST, "smoothing_rate" | "b") => obj.attr("_b"),
        _ => return None,
    })
}

/// The setters of `FirstOrderActivationDeGroote2016`: each constant is set
/// once, and `None` stands for a symbol named after the object.
pub(crate) fn set_property(owner: &str, name: &str, obj: &Rc<Inst>, value: &Obj) -> Option<()> {
    let (slot, symbol) = match (owner, name) {
        (FIRST, "activation_time_constant") => ("_tau_a", "tau_a"),
        (FIRST, "deactivation_time_constant") => ("_tau_d", "tau_d"),
        (FIRST, "smoothing_rate") => ("_b", "b"),
        // a property without a setter
        (BASE | ZEROTH | FIRST, n) if n != "_da_eqn" => raise(
            ErrorKind::AttributeError,
            format!(
                "property '{name}' of '{}' object has no setter",
                obj.class.name()
            ),
        ),
        _ => return None,
    };
    if obj.get(slot).is_some() {
        super::mixin::immutable(name);
    }
    let value = match value {
        Obj::None => {
            let name = str_(&getattr(obj, "name"));
            Obj::Expr(crate::symbol::symbol(&format!("{symbol}_{name}")))
        }
        v => v.clone(),
    };
    obj.set(slot, value);
    Some(())
}

/// `cls.with_defaults(name)`.
pub(crate) fn class_method(owner: &str, name: &str, cls: &str, args: &mut Args) -> Option<Obj> {
    if name != "with_defaults" {
        return None;
    }
    let [n] = args.bind(["name"], 1);
    let mut given = vec![n.expect("required")];
    match owner {
        ZEROTH => {}
        FIRST => given
            .extend(["0.015", "0.060", "10.0"].map(|c| Obj::Expr(float_from_str(c, None, None)))),
        // the abstract method of the base class returns None
        BASE => return Some(Obj::None),
        _ => return None,
    }
    Some(dispatch::call(&dispatch::object(cls, true), given, vec![]))
}
