//! `sympy.physics.mechanics.method`: the base class `_Methods`, and what the
//! methods that form equations of motion share here.

use std::rc::Rc;

use crate::error::{ErrorKind, raise};
use crate::parsing::eval::{Args, type_error};
use crate::parsing::instance::Inst;
use crate::parsing::pyobj::Obj;
use crate::physics::mechanics::functions::{is_iterable, msubs};
use crate::physics::pyval::{Py, V, args, dict, f, tup, v};
use crate::physics::vector::functions;

/// `_Methods._form_eoms`.
pub(crate) fn method(_owner: &str, name: &str, _obj: &Rc<Inst>, _args: &mut Args) -> Option<Obj> {
    (name == "_form_eoms").then(|| {
        raise(
            ErrorKind::NotImplementedError,
            "Subclasses must implement this.",
        )
    })
}

/// `Matrix(x)`.
pub(super) fn matrix(x: impl Py) -> V {
    f("Matrix", args![x])
}

/// `Matrix([a, b, ...])`, one below the other.
pub(super) fn stack<const N: usize>(parts: [&V; N]) -> V {
    matrix(parts.to_vec())
}

/// `Matrix()`.
pub(super) fn empty() -> V {
    f("Matrix", vec![])
}

/// `Matrix(x) if x else Matrix()`.
pub(super) fn matrix_or_empty(x: &V) -> V {
    if x.truthy() { matrix(x) } else { empty() }
}

/// `zeros(rows, cols)`.
pub(super) fn zeros(rows: usize, cols: usize) -> V {
    f("zeros", args![rows as i64, cols as i64])
}

/// `eye(n)`.
pub(super) fn eye(n: usize) -> V {
    f("eye", args![n as i64])
}

fn slice(from: Option<usize>, to: Option<usize>) -> Obj {
    let end = |i: Option<usize>| i.map_or(Obj::None, |i| (i as i64).py());
    Obj::Slice(Rc::new((end(from), end(to), Obj::None)))
}

/// `m[from:to, :]`.
pub(super) fn rows(m: &V, from: usize, to: usize) -> V {
    m.at(tup(vec![slice(Some(from), Some(to)), slice(None, None)]))
}

/// `m[:, from:to]`.
pub(super) fn cols(m: &V, from: usize, to: usize) -> V {
    m.at(tup(vec![slice(None, None), slice(Some(from), Some(to))]))
}

/// `dict.fromkeys(keys, 0)`.
pub(super) fn zero_dict(keys: &V) -> V {
    let zero = dict::<V, i64>([]);
    keys.items().into_iter().for_each(|k| zero.put(k, 0));
    zero
}

/// `dynamicsymbols._t`.
pub(super) fn time() -> V {
    V(functions::time())
}

/// `x.diff(dynamicsymbols._t)`.
pub(super) fn dt(x: &V) -> V {
    x.m("diff", args![time()])
}

/// `msubs(expr, *dicts)`.
pub(super) fn sub(expr: &V, dicts: &[&V]) -> V {
    let dicts: Vec<Obj> = dicts.iter().map(|d| d.0.clone()).collect();
    V(msubs(&expr.0, &dicts, false))
}

/// Raises a `TypeError` for what Python cannot iterate.
pub(super) fn check_iterable(o: &V, what: &str) {
    if !is_iterable(&o.0) {
        type_error(format!("{what} must be an iterable."));
    }
}

/// `r = list(symbols); r.in_order(key=default_sort_key)`, and the `ValueError`
/// if a symbol's derivative is among them too.
pub(super) fn forcing_vector(symbols: &V) -> V {
    let mut r: Vec<_> = symbols.members().iter().map(V::expr).collect();
    crate::compare::sorted_default(&mut r);
    let r = v(r);
    let t = time();
    if r.items().iter().any(|i| r.has(f("diff", args![i, t]))) {
        raise(
            ErrorKind::ValueError,
            "Cannot have derivatives of specified quantities when linearizing forcing terms.",
        );
    }
    r
}

/// The operating point as one dict: that of `op_point`, a dict, several or
/// anything else for none.
pub(super) fn operating_point(op_point: &V) -> V {
    let all = dict::<V, V>([]);
    match &op_point.0 {
        Obj::Dict(_) => return op_point.clone(),
        o if is_iterable(o) => {
            for op in op_point.items() {
                op.pairs().into_iter().for_each(|(k, x)| all.put(k, x));
            }
        }
        _ => {}
    }
    all
}

/// `linearizer.linearize(**kwargs) + (linearizer.r,)`.
pub(super) fn linearize(linearizer: &V, kwargs: Vec<(String, Obj)>) -> Obj {
    let result = V(crate::parsing::dispatch::method(
        &linearizer.0,
        "linearize",
        vec![],
        kwargs,
    ));
    let mut out: Vec<Obj> = result.items().into_iter().map(|x| x.0).collect();
    out.push(linearizer.attr("r").0);
    Obj::tuple(out)
}
