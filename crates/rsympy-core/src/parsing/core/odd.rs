//! Objects that few of SymPy's tests hold: a `_MinimalMatrix`, an exception,
//! a plain `object()`, a `Tuple` with an object that is no expression here.

use crate::error::{ErrorKind, not_ported, raise};

use super::super::dispatch;
use super::super::eval::{self, Args, py_eq};
use super::super::routes::given;
use super::super::instance::Instance;
use super::super::objects;
use super::super::pyobj::Obj;
use super::{int, required};

const MINIMAL: &str = "sympy.matrices.common._MinimalMatrix";
const FAILED: &str = "sympy.testing.pytest.Failed";
const OBJECT: &str = "builtins.object";
const TUPLE: &str = "sympy.core.containers.Tuple";

pub(super) const CLASSES: &[&str] = &[MINIMAL, FAILED, OBJECT];

fn minimal(o: &Obj) -> Option<&Instance> {
    match o {
        Obj::Inst(i) if i.path() == MINIMAL => Some(i),
        _ => None,
    }
}

/// `_MinimalMatrix(rows, cols, mat)`.
fn new_minimal(mut args: Args) -> Obj {
    let [rows, cols, mat] = args.bind(["rows", "cols", "mat"], 1);
    let (rows, cols, mat) = (required(rows), given(cols), given(mat));
    let (rows, cols, mat) = match (rows, cols, mat) {
        (rows, None, None) => (Obj::None, Obj::None, rows),
        (rows, Some(cols), Some(mat)) => (rows, cols, mat),
        _ => not_ported("a _MinimalMatrix of these arguments"),
    };
    if !matches!(mat, Obj::List(_) | Obj::Tuple(_)) {
        not_ported("a _MinimalMatrix of other than a list");
    }
    let flat = dispatch::iterate(&mat);
    let is_row = |o: &Obj| matches!(o, Obj::List(_) | Obj::Tuple(_));
    let (rows, cols, flat) = match flat.first() {
        Some(first) if is_row(first) => {
            if !flat.iter().all(is_row) {
                not_ported("a _MinimalMatrix of rows and numbers");
            }
            let rows = int(flat.len() as i64);
            let cols = int(dispatch::iterate(first).len() as i64);
            (rows, cols, flat.iter().flat_map(dispatch::iterate).collect())
        }
        _ => (rows, cols, flat),
    };
    if matches!(rows, Obj::None) {
        raise(
            ErrorKind::NotImplementedError,
            "Cannot initialize matrix with given parameters",
        );
    }
    let flat = flat.iter().map(eval::sympify).collect();
    let state = vec![("mat", Obj::tuple(flat)), ("rows", rows), ("cols", cols)];
    Obj::Inst(Instance::new(MINIMAL, Obj::None, state))
}

pub(super) fn call(target: &str, args: Args) -> Result<Obj, Args> {
    match target {
        MINIMAL => Ok(new_minimal(args)),
        TUPLE if args.kw.is_empty() && args.pos.iter().any(is_other_basic) => {
            let items = args.pos.iter().map(|o| match is_other_basic(o) {
                true => o.clone(),
                false => eval::sympify(o),
            });
            Ok(objects::tuple_of(items.collect()))
        }
        "builtins.str" => match args.pos.as_slice() {
            [Obj::Inst(i)] if i.path() == FAILED => match i.args().as_slice() {
                [o @ Obj::Str(_)] => Ok(o.clone()),
                _ => not_ported("str() of an exception with other than one argument"),
            },
            _ => Err(args),
        },
        _ => Err(args),
    }
}

/// Whether `o` is a `Basic` that is no expression here.
fn is_other_basic(o: &Obj) -> bool {
    objects::groups::is_group(o) || matches!(o, Obj::Inst(i) if objects::is_basic(i.path()))
}

pub(super) fn method(o: &Obj, name: &str, args: Args) -> Result<Obj, Args> {
    match (o, name, args.pos.as_slice()) {
        (Obj::Inst(i), "has", [x]) if i.path() == TUPLE && is_other_basic(x) => {
            fn within(o: &Obj, x: &Obj) -> bool {
                py_eq(o, x)
                    || matches!(o, Obj::Inst(i) if i.path() == TUPLE
                        && i.args().iter().any(|o| within(o, x)))
            }
            if within(o, x) {
                return Ok(Obj::Bool(true));
            }
            not_ported("Tuple.has of an object it does not hold itself")
        }
        _ => Err(args),
    }
}

pub(super) fn attribute(o: &Obj, name: &str) -> Option<Obj> {
    let m = minimal(o)?;
    Some(match name {
        "shape" => Obj::tuple(vec![m.get("rows"), m.get("cols")]),
        "is_Matrix" | "is_MatrixLike" => Obj::Bool(true),
        "is_MatrixExpr" => Obj::Bool(false),
        _ => return None,
    })
}

pub(super) fn subscript(o: &Obj, key: &Obj) -> Option<Obj> {
    let m = minimal(o)?;
    let key = match key {
        Obj::Tuple(t) => match &t[..] {
            [Obj::Int(i), Obj::Int(j)] => {
                let Obj::Int(cols) = m.get("cols") else {
                    not_ported("a _MinimalMatrix of this shape")
                };
                Obj::Int(&(i * &cols) + j)
            }
            _ => not_ported("a _MinimalMatrix at this index"),
        },
        key => key.clone(),
    };
    Some(eval::subscript(&m.get("mat"), &key))
}

pub(super) fn iterate(o: &Obj) -> Option<Vec<Obj>> {
    minimal(o).map(|m| dispatch::iterate(&m.get("mat")))
}

pub(super) fn eq(a: &Obj, b: &Obj) -> Option<bool> {
    if let (Some(x), Some(y)) = (minimal(a), minimal(b)) {
        return Some(["rows", "cols", "mat"].iter().all(|n| py_eq(&x.get(n), &y.get(n))));
    }
    None
}
