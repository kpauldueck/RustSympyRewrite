//! `sympy.physics.quantum.operatorset`: which operators a state is an
//! eigenstate of, and back.

use super::{
    Module, Options, PREFIX, args, class_call, class_id, class_obj, construct_with, is,
    is_subclass, not_implemented, or_not_implemented,
};
use crate::error::{ErrorKind, catch, not_ported, reraise};
use crate::generated::ClassId as C;
use crate::parsing::Obj;
use crate::parsing::eval::type_error;
use crate::parsing::pyrun::class_nodes;

pub(super) static MODULE: Module = Module {
    name: "operatorset",
    function: |name, a| match name {
        "operators_to_state" => Some(operators_to_state(&a.pos[0], &a.kw)),
        "state_to_operators" => Some(state_to_operators(&a.pos[0], &a.kw)),
        _ => None,
    },
    ..Module::NONE
};

/// `state_mapping`: a state and the operator, or the set of operators.
const STATES: [(C, &[C]); 7] = [
    (C::JxKet, &[C::J2Op, C::JxOp]),
    (C::JyKet, &[C::J2Op, C::JyOp]),
    (C::JzKet, &[C::J2Op, C::JzOp]),
    (C::Ket, &[C::Operator]),
    (C::PositionKet3D, &[C::XOp, C::YOp, C::ZOp]),
    (C::PxKet, &[C::PxOp]),
    (C::XKet, &[C::XOp]),
];

fn instance(o: &Obj, class: &str) -> bool {
    matches!(o, Obj::Expr(e) if is(e, class))
}

/// `issubclass(o, class)`: a `TypeError` for what is no class.
fn subclass(o: &Obj, class: &str) -> bool {
    match class_id(o) {
        Some(c) => is_subclass(c, &format!("{PREFIX}{class}")),
        None if o.is_type() => false,
        None => type_error("issubclass() arg 1 must be a class"),
    }
}

/// `cls()`.
fn make(cls: C) -> Obj {
    construct_with(cls, &args(vec![], &vec![]))
}

/// `_make_default(cls)`: an instance, or the class if it needs arguments.
fn make_default(cls: C) -> Obj {
    match catch(|| make(cls)) {
        Ok(v) => v,
        Err(e) if e.kind.is_subclass_of(ErrorKind::TypeError) => class_obj(cls),
        Err(e) => reraise(e),
    }
}

/// `_get_state(cls, ops, **options)`.
fn get_state(cls: C, ops: Obj, options: &Options) -> Obj {
    or_not_implemented(|| class_call(cls, "_operators_to_state", &args(vec![ops], options)))
        .unwrap_or_else(|| make_default(cls))
}

/// The state whose operators are just these classes.
fn state_of(classes: &[C]) -> Option<C> {
    let same = |v: &[C]| v.len() == classes.len() && v.iter().all(|c| classes.contains(c));
    STATES.iter().find(|(_, v)| same(v)).map(|(s, _)| *s)
}

/// `operators_to_state(operators, **options)`.
pub(crate) fn operators_to_state(operators: &Obj, options: &Options) -> Obj {
    const OPERATOR: &str = "operator.Operator";
    let is_op = |o: &Obj| instance(o, OPERATOR) || subclass(o, OPERATOR);
    if let Obj::Set(ops) = operators {
        for s in ops.iter() {
            if !is_op(s) {
                not_implemented("Set is not all Operators!");
            }
        }
        let classes: Option<Vec<C>> = ops.iter().map(class_id).collect();
        // (one operator in a set is in no entry of the mapping)
        if let Some(classes) = classes
            && classes.len() > 1
            && let Some(state) = state_of(&classes)
        {
            return or_not_implemented(|| {
                let instances = classes.iter().map(|&c| make(c)).collect();
                get_state(state, Obj::Set(std::rc::Rc::new(instances)), options)
            })
            .unwrap_or_else(|| class_obj(state));
        }
        let mut classes: Vec<C> = vec![];
        for o in ops.iter() {
            match o {
                Obj::Expr(e) if !classes.contains(&e.cls()) => classes.push(e.cls()),
                Obj::Expr(_) => {}
                _ => return Obj::None, // type(o) is no operator
            }
        }
        return match state_of(&classes) {
            Some(state) if classes.len() > 1 => get_state(state, operators.clone(), options),
            _ => Obj::None,
        };
    }
    if !is_op(operators) {
        not_implemented("Argument is not an Operator or a set!");
    }
    if let Some(cls) = class_id(operators) {
        let Some(state) = state_of(&[cls]) else {
            return Obj::None;
        };
        return or_not_implemented(|| get_state(state, make(cls), options))
            .unwrap_or_else(|| class_obj(state));
    }
    match operators {
        // (a class of Python code is in no mapping)
        Obj::Expr(e) if class_nodes::class(e).is_some() => Obj::None,
        Obj::Expr(e) => match state_of(&[e.cls()]) {
            Some(state) => get_state(state, operators.clone(), options),
            None => Obj::None,
        },
        _ => unreachable!("an operator"),
    }
}

/// The operators of a state's class, as `_make_set(state_mapping[cls])`.
fn operators_of(cls: C) -> Option<Obj> {
    let ops = STATES.iter().find(|(s, _)| *s == cls)?.1;
    Some(match ops {
        [one] => class_obj(*one),
        v => Obj::Set(std::rc::Rc::new(v.iter().map(|&c| class_obj(c)).collect())),
    })
}

/// `_make_set(_get_ops(state_inst, op_classes, **options))`.
fn get_ops(state: &Obj, op_classes: &Obj, options: &Options) -> Obj {
    let asked = or_not_implemented(|| match state {
        Obj::Expr(e) => super::call(e, "_state_to_operators", vec![op_classes.clone()], options),
        _ => type_error("_state_to_operators() missing 1 required positional argument"),
    });
    let default = |c: &Obj| make_default(class_id(c).expect("a class"));
    match asked.unwrap_or_else(|| match op_classes {
        Obj::Set(v) => Obj::Set(std::rc::Rc::new(v.iter().map(default).collect())),
        c => default(c),
    }) {
        Obj::Tuple(v) => Obj::Set(std::rc::Rc::new(v.to_vec())),
        o => o,
    }
}

/// `state_to_operators(state, **options)`.
pub(crate) fn state_to_operators(state: &Obj, options: &Options) -> Obj {
    const STATE: &str = "state.StateBase";
    if !(instance(state, STATE) || subclass(state, STATE)) {
        not_implemented("Argument is not a state!");
    }
    // for a class: an instance's operators, else the classes
    let of_class = |cls: C, mapped: Obj, options: &Options| {
        let inst = make_default(cls);
        match catch(|| get_ops(&inst, &mapped, options)) {
            Ok(v) => v,
            Err(e)
                if e.kind.is_subclass_of(ErrorKind::NotImplementedError)
                    || e.kind.is_subclass_of(ErrorKind::TypeError) =>
            {
                mapped
            }
            Err(e) => reraise(e),
        }
    };
    if matches!(state, Obj::Expr(e) if class_nodes::class(e).is_some()) {
        not_ported("state_to_operators of a state of Python code's class");
    }
    let dual =
        |cls: C| class_id(&class_call(cls, "dual_class", &args(vec![], &vec![]))).expect("a class");
    match state {
        Obj::Expr(e) => {
            if let Some(ops) = operators_of(e.cls()) {
                return get_ops(state, &ops, options);
            }
            if is(e, "state.BraBase")
                && let Some(ops) = operators_of(dual(e.cls()))
            {
                return get_ops(state, &ops, &vec![]);
            }
            type_error("issubclass() arg 1 must be a class")
        }
        _ => {
            let cls = class_id(state).expect("a class");
            if let Some(ops) = operators_of(cls) {
                return of_class(cls, ops, options);
            }
            if subclass(state, "state.BraBase")
                && let Some(ops) = operators_of(dual(cls))
            {
                return of_class(cls, ops, &vec![]);
            }
            Obj::None
        }
    }
}
