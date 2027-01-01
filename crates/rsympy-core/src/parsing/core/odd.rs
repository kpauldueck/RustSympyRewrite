//! Objects that few of SymPy's tests hold: a `_MinimalMatrix`, an exception,
//! a plain `object()`, a `Tuple` with an object that is no expression here.

use crate::error::{ErrorKind, not_ported, raise};

use super::super::ast::Kind;
use super::super::dispatch;
use super::super::eval::{self, Args, py_eq};
use super::super::instance::Instance;
use super::super::objects;
use super::super::pyobj::Obj;
use super::super::pyrun;
use super::super::routes::given;
use super::{int, required};

/// The version of mpmath whose functions are here.
const MPMATH: &str = "1.3.0";

const MINIMAL: &str = "sympy.matrices.common._MinimalMatrix";
const FAILED: &str = "sympy.testing.pytest.Failed";
const OBJECT: &str = "builtins.object";
const TUPLE: &str = "sympy.core.containers.Tuple";

const WRAPPER: &str = "sympy.matrices.common._MatrixWrapper";

pub(super) const CLASSES: &[&str] = &[MINIMAL, FAILED, OBJECT, WRAPPER];

fn wrapper(o: &Obj) -> Option<&Instance> {
    match o {
        Obj::Inst(i) if i.path() == WRAPPER => Some(i),
        _ => None,
    }
}

fn wrap(mat: &Obj, rows: usize, cols: usize) -> Obj {
    let (rows, cols) = (int(rows as i64), int(cols as i64));
    let state = vec![
        ("mat", mat.clone()),
        ("shape", Obj::tuple(vec![rows.clone(), cols.clone()])),
        ("rows", rows),
        ("cols", cols),
    ];
    Obj::Inst(Instance::new(WRAPPER, Obj::None, state))
}

/// The rows of the mpmath matrix that a `_MatrixWrapper` holds, sympified.
fn wrapped_rows(w: &Instance) -> Vec<Vec<Obj>> {
    let mut mat = w.get("mat");
    if crate::parsing::scipy::is_sparse(&mat) {
        mat = dispatch::method(&mat, "toarray", vec![], vec![]);
    }
    if let Some((shape, items)) = crate::parsing::numpy::entries(&mat) {
        let items: Vec<Obj> = items.iter().map(eval::sympify).collect();
        return items.chunks(shape[1].max(1)).map(<[Obj]>::to_vec).collect();
    }
    let Obj::Inst(m) = mat else {
        not_ported("a _MatrixWrapper of another matrix")
    };
    let row = |r: &Obj| dispatch::iterate(r).iter().map(eval::sympify).collect();
    dispatch::iterate(&m.base()).iter().map(row).collect()
}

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
    if minimal(&mat).is_some() {
        return mat; // (the same rows)
    }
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
            (
                rows,
                cols,
                flat.iter().flat_map(dispatch::iterate).collect(),
            )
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

pub(super) fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    match target {
        MINIMAL => Ok(new_minimal(args)),
        WRAPPER => {
            let [mat, shape] = args.bind(["mat", "shape"], 1);
            let mat = required(mat);
            let shape = given(shape).unwrap_or_else(|| dispatch::attribute(&mat, "shape"));
            let sizes = dispatch::iterate(&shape);
            let size = |i: usize| match sizes.get(i).and_then(eval::index) {
                Some(n) => n.as_i64().unwrap_or(0) as usize,
                None => eval::type_error("a shape of two numbers is needed"),
            };
            Ok(wrap(&mat, size(0), size(1)))
        }
        "sympy.polys.densebasic.dup_apply_pairs" | "sympy.polys.densebasic.dmp_apply_pairs" => {
            let v = args.pos.as_slice();
            let (u, k) = match v {
                [_, _, _, _, k] => (0, k),
                [_, _, _, _, Obj::Int(u), k] => (u.as_i64().unwrap_or(-1), k),
                _ => return Err(args),
            };
            let zero = dispatch::attribute(k, "zero");
            let more = dispatch::iterate(&v[3]);
            Ok(apply_pairs(&v[0], &v[1], &v[2], &more, u, &zero))
        }
        "sympy.testing.pytest.raises" => match args.pos.as_slice() {
            [e, code] => Ok(pyrun::raises(e, code)),
            _ => Err(args),
        },
        // (rsympy has none of these packages)
        "sympy.external.importtools.import_module" => match args.pos.first() {
            Some(Obj::Str(name)) if let Some(m) = crate::parsing::numpy::import_module(name) => {
                Ok(m)
            }
            Some(Obj::Str(name))
                if matches!(
                    name.split('.').next(),
                    Some(
                        "scipy" | "numpy" | "pymc" | "pymc3" | "matplotlib" | "tensorflow" | "jax"
                    )
                ) =>
            {
                Ok(Obj::None)
            }
            Some(Obj::Str(name)) if &**name == "mpmath" => {
                let [_, least] = args.bind(["module", "min_module_version"], 1);
                let version = |s: &str| -> Vec<u64> {
                    let number = |p: &str| {
                        p.parse()
                            .unwrap_or_else(|_| not_ported("a version that is no number"))
                    };
                    s.split('.').map(number).collect()
                };
                let new = match least {
                    None | Some(Obj::None) => true,
                    Some(Obj::Str(least)) if version(MPMATH) < version(&least) => {
                        crate::warnings::give(crate::warnings::Warning {
                            category: ErrorKind::UserWarning,
                            message: Some(format!(
                                "mpmath version is too old to use ({least} or newer required)"
                            )),
                            of_user: true,
                            object: None,
                        });
                        false
                    }
                    Some(Obj::Str(_)) => true,
                    Some(_) => not_ported("import_module with this version"),
                };
                Ok(if new {
                    crate::parsing::modules::module("mpmath")
                } else {
                    Obj::None
                })
            }
            _ => Err(args),
        },
        "sympy.matrices.common._matrixify" => match args.pos.as_slice() {
            [mat @ Obj::Inst(m)] if m.path() == objects::MPMATRIX => {
                let rows = dispatch::iterate(&m.base());
                let cols = rows.first().map_or(0, |r| dispatch::iterate(r).len());
                Ok(wrap(mat, rows.len(), cols))
            }
            [mat] | [mat, _]
                if let Some((shape, _)) = crate::parsing::numpy::entries(mat)
                    && let [rows, cols] = shape[..] =>
            {
                Ok(wrap(mat, rows, cols))
            }
            [mat] | [mat, _] if crate::parsing::scipy::is_sparse(mat) => {
                let (class, shape) = (
                    dispatch::object(WRAPPER, true),
                    dispatch::attribute(mat, "shape"),
                );
                Ok(dispatch::call(&class, vec![mat.clone(), shape], vec![]))
            }
            // (without a shape)
            [
                mat @ (Obj::Matrix(_)
                | Obj::Expr(_)
                | Obj::Int(_)
                | Obj::Float(_)
                | Obj::Complex(..)
                | Obj::Bool(_)
                | Obj::Str(_)
                | Obj::List(_)
                | Obj::Tuple(_)
                | Obj::None),
            ] => Ok(mat.clone()),
            _ => Err(args),
        },
        TUPLE if args.kw.is_empty() && args.pos.iter().any(is_other_basic) => {
            let items = args.pos.iter().map(|o| match is_other_basic(o) {
                true => o.clone(),
                false => eval::sympify(o),
            });
            Ok(objects::tuple_of(items.collect()))
        }
        "builtins.str" => match args.pos.as_slice() {
            [Obj::Inst(i)] if i.path() == FAILED || i.find(pyrun::EXACT).is_some() => {
                match i.args().as_slice() {
                    [o @ Obj::Str(_)] => Ok(o.clone()),
                    _ => not_ported("str() of an exception with other than one argument"),
                }
            }
            _ => Err(args),
        },
        _ => Err(args),
    }
}

/// `dmp_apply_pairs(f, g, h, args, u, K)`.
fn apply_pairs(f: &Obj, g: &Obj, h: &Obj, args: &[Obj], u: i64, zero: &Obj) -> Obj {
    let (mut f, mut g) = (dispatch::iterate(f), dispatch::iterate(g));
    let nothing = (0..u).fold(zero.clone(), |o, i| match i {
        0 => Obj::list(vec![]),
        _ => Obj::list(vec![o]),
    });
    while f.len() < g.len() {
        f.insert(0, nothing.clone());
    }
    while g.len() < f.len() {
        g.insert(0, nothing.clone());
    }
    let pair = |(a, b): (Obj, Obj)| match u {
        0 => {
            let args = [&[a, b], args].concat();
            eval::call(h, args, vec![])
        }
        _ => apply_pairs(&a, &b, h, args, u - 1, zero),
    };
    let v: Vec<Obj> = f.into_iter().zip(g).map(pair).collect();
    // `dmp_strip`
    fn is_zero(o: &Obj, u: i64) -> bool {
        match u {
            0 => !o.truthy(),
            1 => dispatch::iterate(o).is_empty(),
            _ => matches!(dispatch::iterate(o).as_slice(), [o] if is_zero(o, u - 1)),
        }
    }
    let first = v.iter().position(|o| !is_zero(o, u));
    match first {
        Some(i) => Obj::list(v[i..].to_vec()),
        None if u == 0 => Obj::list(vec![]),
        None => Obj::list(vec![nothing]),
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

/// `m[i, j]` where one of them at least is a slice.
fn part(m: &Instance, i: &Obj, j: &Obj) -> Obj {
    let size = |name: &str| match m.get(name) {
        Obj::Int(n) => n.as_i64().unwrap_or(0),
        _ => not_ported("a _MinimalMatrix of this shape"),
    };
    let places = |n: i64, key: &Obj| {
        let all = Obj::list((0..n).map(int).collect());
        match (eval::subscript(&all, key), key) {
            (Obj::List(l), Obj::Slice(_)) => l.borrow().clone(),
            (o, Obj::Int(_)) => vec![o],
            _ => not_ported("a _MinimalMatrix at this index"),
        }
    };
    let (rows, cols) = (places(size("rows"), i), places(size("cols"), j));
    let shape = [&rows, &cols].map(|v| int(v.len() as i64));
    let (mat, width) = (m.get("mat"), int(size("cols")));
    let at = |i: &Obj, j: &Obj| {
        let row = eval::binop(Kind::Mult, i, &width);
        eval::subscript(&mat, &eval::binop(Kind::Add, &row, j))
    };
    let flat = (rows.iter())
        .flat_map(|i| cols.iter().map(move |j| (i, j)))
        .map(|(i, j)| at(i, j))
        .collect();
    let [rows, cols] = shape;
    let state = vec![("mat", Obj::tuple(flat)), ("rows", rows), ("cols", cols)];
    Obj::Inst(Instance::new(MINIMAL, Obj::None, state))
}

pub(super) fn subscript(o: &Obj, key: &Obj) -> Option<Obj> {
    if let Some(w) = wrapper(o) {
        let rows = wrapped_rows(w);
        let (n, cols) = (rows.len() as i64, rows.first().map_or(0, Vec::len) as i64);
        let place = |o: &Obj| match o {
            Obj::Int(i) => i.as_i64().unwrap_or(-1),
            _ => -1,
        };
        let (i, j) = match key {
            Obj::Tuple(t) if t.len() == 2 => (place(&t[0]), place(&t[1])),
            Obj::Int(k) => match k.as_i64() {
                // (`key // self.rows, key % self.cols`)
                Some(k) if k >= 0 && n > 0 && cols > 0 => (k / n, k % cols),
                _ => (-1, -1),
            },
            _ => (-1, -1),
        };
        if !(0..n).contains(&i) || !(0..cols).contains(&j) {
            not_ported("a _MatrixWrapper at this index");
        }
        return Some(rows[i as usize][j as usize].clone());
    }
    let m = minimal(o)?;
    let key = match key {
        Obj::Tuple(t) => match &t[..] {
            [Obj::Int(i), Obj::Int(j)] => {
                let Obj::Int(cols) = m.get("cols") else {
                    not_ported("a _MinimalMatrix of this shape")
                };
                Obj::Int(&(i * &cols) + j)
            }
            [i, j] => return Some(part(m, i, j)),
            _ => not_ported("a _MinimalMatrix at this index"),
        },
        key => key.clone(),
    };
    Some(eval::subscript(&m.get("mat"), &key))
}

pub(super) fn iterate(o: &Obj) -> Option<Vec<Obj>> {
    if let Some(w) = wrapper(o) {
        return Some(wrapped_rows(w).concat());
    }
    minimal(o).map(|m| dispatch::iterate(&m.get("mat")))
}

pub(super) fn eq(a: &Obj, b: &Obj) -> Option<bool> {
    if let (Some(x), Some(y)) = (minimal(a), minimal(b)) {
        return Some(
            ["rows", "cols", "mat"]
                .iter()
                .all(|n| py_eq(&x.get(n), &y.get(n))),
        );
    }
    None
}
