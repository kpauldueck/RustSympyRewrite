//! `sympy.multipledispatch.core`: `dispatch`, which finds the dispatcher by
//! the name of the function.

use std::cell::RefCell;

use crate::error::{catch, not_ported, reraise};
use crate::py::PyDict;

use super::dispatcher::{Dispatcher, Func, Function, OnAmbiguity, Type};
use super::utils::Item;

/// A namespace: names and their dispatchers.
pub type Namespace = PyDict<String, Dispatcher>;

thread_local! {
    static GLOBAL_NAMESPACE: RefCell<Namespace> = RefCell::default();
}

/// `dispatch(*types, on_ambiguity=...)(func)`, in `global_namespace`.
pub fn dispatch(types: &[Item<Type>], func: &Func, on_ambiguity: &OnAmbiguity) -> Dispatcher {
    let mut namespace = GLOBAL_NAMESPACE.with_borrow(Clone::clone);
    let locals = PyDict::new();
    let d = catch(|| dispatch_in(types, func, &mut namespace, &locals, on_ambiguity));
    // (it holds the dispatcher also if `add` raised)
    GLOBAL_NAMESPACE.set(namespace);
    d.unwrap_or_else(|e| reraise(e))
}

/// `dispatch(*types, namespace=..., on_ambiguity=...)(func)`.
///
/// `f_locals` are the variables where that stands: for a method, the names
/// of the class body so far. Python then sets the function's name there to
/// the answer.
pub fn dispatch_in(
    types: &[Item<Type>],
    func: &Func,
    namespace: &mut Namespace,
    f_locals: &Namespace,
    on_ambiguity: &OnAmbiguity,
) -> Dispatcher {
    let name = &func.name;
    let dispatcher = if ismethod(func) {
        let new = || Dispatcher::new_method(name, None);
        f_locals.get(name).cloned().unwrap_or_else(new)
    } else {
        let new = || Dispatcher::new(name, None);
        namespace.setdefault_with(name.clone(), new).clone()
    };
    dispatcher.add(types, func, on_ambiguity);
    dispatcher
}

/// `ismethod(func)`: whether it has a parameter called `self`.
pub fn ismethod(func: &Function) -> bool {
    match &func.info {
        Some(i) => i.params.iter().any(|p| p.name == "self"),
        None => not_ported(format!("inspecting the function {}", func.name)),
    }
}

/// A new process.
pub(crate) fn reset() {
    GLOBAL_NAMESPACE.set(PyDict::new());
}
