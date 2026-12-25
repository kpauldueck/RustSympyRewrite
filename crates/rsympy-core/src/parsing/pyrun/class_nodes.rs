//! Expressions that hold what only Python code has: nodes whose class Python
//! code derives from one of SymPy's (`class Foo(Operator)`), and functions of
//! Python code in a node (`OracleGateFunction.function`).
//!
//! An expression can be shared between threads and these objects cannot, so
//! the node holds a number ([`keep`]) that stands for the object until the
//! next [`reset`].
//!
//! A node of such a class has the [`ClassId`] of SymPy's class that it
//! derives from, and `Data::Class`. What the Python class defines itself is
//! asked first: [`Expr::has_own`] says that it is there, and the hooks of
//! `parsing::areas` find it here.

use std::cell::RefCell;
use std::rc::Rc;
use std::sync::Arc;

use crate::error::not_ported;
use crate::expr::{Data, Expr};
use crate::generated::ClassId as C;
use crate::parsing::eval;
use crate::parsing::pyobj::Obj;

use super::classes::{self, PyClass};

/// The class of a node, if Python code defines it.
#[derive(Clone, PartialEq, Eq, Hash)]
pub(crate) struct ClassRef {
    id: u64,
    pub name: Arc<str>,
}

thread_local! {
    static KEPT: RefCell<Vec<Obj>> = const { RefCell::new(Vec::new()) };
}

/// Forgets the objects, and with them the meaning of their numbers.
pub(crate) fn reset() {
    let kept = KEPT.with(|k| std::mem::take(&mut *k.borrow_mut()));
    drop(kept);
}

fn same(a: &Obj, b: &Obj) -> bool {
    match (a, b) {
        (Obj::Lambda(a), Obj::Lambda(b)) => Rc::ptr_eq(a, b),
        (Obj::Entry(a), Obj::Entry(b)) => a.target == b.target,
        (Obj::Run(a), Obj::Run(b)) => match (a.class(), b.class()) {
            (Some(a), Some(b)) => Rc::ptr_eq(a, b),
            _ => Rc::ptr_eq(a, b),
        },
        _ => false,
    }
}

/// The number of a function or class.
pub(crate) fn keep(o: &Obj) -> u64 {
    KEPT.with(|k| {
        let mut k = k.borrow_mut();
        let at = k.iter().position(|x| same(x, o)).unwrap_or_else(|| {
            k.push(o.clone());
            k.len() - 1
        });
        at as u64
    })
}

/// The object with this number.
pub(crate) fn kept(id: u64) -> Obj {
    KEPT.with(|k| k.borrow().get(id as usize).cloned())
        .unwrap_or_else(|| not_ported("an expression whose Python object is gone"))
}

/// `type(e)`, if Python code defines it.
pub(crate) fn class(e: &Expr) -> Option<Rc<PyClass>> {
    let Data::Class(c) = e.data() else {
        return None;
    };
    match kept(c.id) {
        Obj::Run(p) => p.class().cloned(),
        _ => None,
    }
}

/// The attribute `name` of the node's class, if Python code defines it.
pub(crate) fn own(e: &Expr, name: &str) -> Option<Obj> {
    classes::own_attribute(&class(e)?, name)
}

/// `e.name` where Python code defines `name`: bound to `e`, or the value of a
/// property.
pub(crate) fn attribute(e: &Expr, name: &str) -> Option<Obj> {
    let c = class(e)?;
    let v = classes::own_attribute(&c, name)?;
    Some(classes::bound(
        v,
        &Obj::Expr(e.clone()),
        &classes::object(&c),
    ))
}

const FUNCTION: &str = "sympy.physics.biomechanics.curve.CharacteristicCurveFunction";

/// SymPy's class that `c` derives from, if objects of `c` are nodes.
pub(crate) fn base(c: &Rc<PyClass>) -> Option<C> {
    let entry = classes::mro(c).into_iter().find_map(|b| match b {
        Obj::Entry(e) => Some(e),
        _ => None,
    })?;
    let cls = eval::basic_class(entry)?;
    let known = entry.target == FUNCTION
        || cls == C::Lowergamma && !c.attributes().iter().any(|(n, _)| !n.starts_with("__"))
        || crate::physics::quantum::derivable(cls);
    known.then_some(cls)
}

/// Whether the code of the package asks for the method of a node's class, so
/// that a Python class may define it.
fn asked(name: &str) -> bool {
    const PREFIXES: [&str; 6] = [
        "_eval_commutator_",
        "_eval_anticommutator_",
        "_apply_operator_",
        "_apply_from_right_to_",
        "_eval_innerproduct_",
        "_represent_",
    ];
    PREFIXES.iter().any(|p| name.starts_with(p))
        || matches!(
            name,
            "gate_name"
                | "gate_name_latex"
                | "dual_class"
                | "default_args"
                | "_eval_trace"
                | "eval"
                | "doit"
                | "__doc__"
        )
}

/// `Basic.__new__(c, *args)`.
pub(crate) fn node(c: &Rc<PyClass>, args: Vec<Expr>) -> Expr {
    let cls = base(c).unwrap_or_else(|| not_ported(format!("a {} in an expression", c.name)));
    for b in classes::mro(c) {
        let Obj::Run(p) = b else { continue };
        for (name, _) in p.class().expect("a base is a class").attributes() {
            if !asked(&name)
                && (name.starts_with('_') || crate::parsing::calls::class_has(cls, &name))
            {
                not_ported(format!("a class derived from SymPy's with its own {name}"));
            }
        }
    }
    let data = Data::Class(Arc::new(ClassRef {
        id: keep(&classes::object(c)),
        name: Arc::from(&*c.name),
    }));
    Expr::make(cls, data, args)
}
