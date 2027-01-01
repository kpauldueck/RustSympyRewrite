//! Explicit matrices as Python objects: `Matrix(...)`, `M[i, j]`,
//! `M[i, j] = x`, their attributes and methods.
//!
//! A mutable matrix is an [`Obj::Matrix`], shared like any Python object, so
//! that what changes it in place shows wherever it is held; an immutable one
//! is an [`Obj::Expr`]. [`super::eval`] and [`super::dispatch`] hand every
//! operation on one of them to this module.

use rsympy_num::InOrder;
use std::cell::RefCell;
use std::collections::hash_map::Entry;
use std::rc::Rc;

use rsympy_num::{HashMap, Int};

use crate::error::{ErrorKind, catch, not_ported, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::matrices::operators::{self, Operand};
use crate::matrices::properties::Ord;
use crate::matrices::{Mat, MatClass, expressions as mex, reductions, sdm, simp, special};
use crate::numbers::s;
use crate::ops;
use crate::polys::matrices::DomainMatrix;

use super::ast::Kind;
use super::calls;
use super::domainmatrix;
use super::eval::{self, Args, index, py_eq, sympify_expr, sympify_strict, type_error, type_name};
use super::instance::Instance;
use super::matobj_more as more;
use super::namespace::{NsEntry, NsKind};
use super::protocol::{self, ObjectArea};
use super::pyobj::Obj;
use super::{dispatch, pyrun};

type Shared = RefCell<Mat>;

thread_local! {
    /// The attributes that Python code gave to matrices (`M.norm = ...`).
    static GIVEN: RefCell<Vec<(std::rc::Weak<Shared>, String, Obj)>> = const { RefCell::new(vec![]) };
}

/// `M.name = v` of a mutable matrix, for a name that its class does not have
/// or that is a method there, which only this name then hides.
pub(super) fn give_attribute(m: &Rc<Shared>, name: &str, v: Obj) {
    const CLASS: &str = "sympy.matrices.dense.MutableDenseMatrix";
    let known = super::members::owner(CLASS, name).is_some();
    if known && !super::members::is_function(CLASS, name) || matches!(name, "rows" | "cols") {
        not_ported(format!("setting the attribute {name} of a matrix"));
    }
    GIVEN.with_borrow_mut(|given| {
        given.retain(|(o, n, _)| o.upgrade().is_some_and(|o| !Rc::ptr_eq(&o, m) || n != name));
        given.push((Rc::downgrade(m), name.to_string(), v));
    });
}

pub(super) fn given_attribute(o: &Obj, name: &str) -> Option<Obj> {
    let Obj::Matrix(m) = o else { return None };
    GIVEN.with_borrow(|given| {
        let mut given = given.iter();
        let found = given.find(|(o, n, _)| n == name && std::ptr::eq(o.as_ptr(), Rc::as_ptr(m)));
        found.map(|(_, _, v)| v.clone())
    })
}

// ---------------------------------------------------------------------------
// objects

/// What the classes that derive from `MutableDenseMatrix`
/// (`RayTransferMatrix`) have from their base. Such an object is an instance
/// with the attributes `rows`, `cols` and `_rep`.
pub(super) static SUBCLASSES: ObjectArea = ObjectArea {
    method: |_, name, obj, args| match (name, args.pos.as_slice()) {
        ("__eq__", [other]) => Some(Obj::Bool(eq(&protocol::matrix_of(obj)?, other))),
        // (a slice gives an object of the subclass)
        ("__getitem__", [key]) => {
            let v = subscript(&protocol::matrix_of(obj)?, key);
            (!is_matrix(&v)).then_some(v)
        }
        // (`Matrix.__add__` gives an object of the first one's class)
        ("__add__" | "__sub__", [other]) => {
            let op = match name {
                "__add__" => Kind::Add,
                _ => Kind::Sub,
            };
            let _: Obj = eval::binop(op, &protocol::matrix_of(obj)?, &plain(other));
            None
        }
        ("__str__", []) => Some(Obj::str(&crate::physics::py::str(&protocol::matrix_of(
            obj,
        )?))),
        ("__repr__", []) => Some(Obj::str(&crate::physics::py::repr(&protocol::matrix_of(
            obj,
        )?))),
        _ => None,
    },
    ..ObjectArea::NONE
};

/// The plain matrix in an object of [`SUBCLASSES`]; any other object as it
/// is.
fn plain(o: &Obj) -> Obj {
    match o {
        Obj::Inst(i) => protocol::matrix_of(i).unwrap_or_else(|| o.clone()),
        o => o.clone(),
    }
}

/// The Python object of a matrix.
pub fn wrap(m: Mat) -> Obj {
    if m.cls.is_mutable() {
        Obj::Matrix(Rc::new(RefCell::new(m)))
    } else {
        Obj::Expr(m.to_expr())
    }
}

/// An immutable matrix whose `_rep` is over another domain than ZZ, QQ and
/// EXRAW: only its attributes can be asked for.
fn other_domain(cls: MatClass, rep: &DomainMatrix) -> Obj {
    let m = domainmatrix::from_rep(cls, &rep.to_sympy()).to_expr();
    let size = |n: usize| Obj::Int(n.into());
    let (rows, cols) = rep.shape();
    Obj::Inst(Instance::new(
        class_path(cls),
        Obj::tuple(m.args().iter().cloned().map(Obj::Expr).collect()),
        vec![
            ("_rows", size(rows)),
            ("_cols", size(cols)),
            ("_rep", domainmatrix::wrap(rep.clone())),
        ],
    ))
}

/// `m.diff(*args, evaluate=evaluate, **kwargs)`, by `ArrayDerivative`.
fn array_derivative(m: &Mat, mut args: Args, evaluate: bool) -> Obj {
    const CLASS: &str = "sympy.tensor.array.array_derivatives.ArrayDerivative";
    args.pos.insert(0, Obj::Expr(m.to_expr()));
    args.kw.push(("evaluate".into(), Obj::Bool(evaluate)));
    let v = eval::call(&dispatch::object(CLASS, true), args.pos, args.kw);
    if m.cls.is_mutable() && evaluate {
        return dispatch::method(&v, "as_mutable", vec![], vec![]);
    }
    v
}

/// Whether objects of this class are made by [`other_domain`].
pub(crate) fn is_other_domain(path: &str) -> bool {
    path == class_path(MatClass::ImmutableDense) || path == class_path(MatClass::ImmutableSparse)
}

/// The matrix over EXRAW with the entries of one that [`other_domain`] made:
/// the recorder's text shows no more of it.
pub(super) fn shown(i: &Instance) -> Option<Obj> {
    if !is_other_domain(i.path()) {
        return None;
    }
    let cls = match i.path() == class_path(MatClass::ImmutableDense) {
        true => MatClass::ImmutableDense,
        false => MatClass::ImmutableSparse,
    };
    let rep = domainmatrix::domain_matrix(&i.get("_rep"))?;
    Some(wrap(domainmatrix::from_rep(cls, &rep.to_sympy())))
}

/// The matrix, if `o` is an explicit one.
pub fn matrix(o: &Obj) -> Option<Mat> {
    match o {
        Obj::Matrix(m) => Some(m.borrow().clone()),
        Obj::Expr(e) => e.as_mat().cloned(),
        _ => None,
    }
}

pub(crate) fn is_matrix(o: &Obj) -> bool {
    match o {
        Obj::Matrix(_) => true,
        Obj::Expr(e) => e.as_mat().is_some(),
        _ => false,
    }
}

pub(super) fn is_matrix_expr(e: &Expr) -> bool {
    operators::is_symbolic(e)
}

/// The matrix class called `target`.
pub(super) fn matrix_class(target: &str) -> Option<MatClass> {
    Some(match target {
        "sympy.matrices.dense.MutableDenseMatrix" => MatClass::Dense,
        "sympy.matrices.immutable.ImmutableDenseMatrix" => MatClass::ImmutableDense,
        "sympy.matrices.sparse.MutableSparseMatrix" => MatClass::Sparse,
        "sympy.matrices.immutable.ImmutableSparseMatrix" => MatClass::ImmutableSparse,
        "sympy.matrices.repmatrix.MutableRepMatrix" => MatClass::Rep,
        _ => return None,
    })
}

/// `cls._op_priority`.
pub(super) fn op_priority(cls: MatClass) -> f64 {
    f64::from(cls.op_priority()) / 1000.0
}

/// The object of a matrix class.
pub(super) fn class_obj(cls: MatClass) -> Obj {
    super::dispatch::object(class_path(cls), true)
}

/// `isinstance(o, class)` where one of the two is about matrices; `None`
/// where the ordinary rules apply.
pub(super) fn isinstance(o: &Obj, class: &NsEntry) -> Option<bool> {
    let m = matrix(o);
    match matrix_class(class.target) {
        // (the two mutable ones are derived from it)
        Some(MatClass::Rep) => return Some(m.is_some_and(|m| m.cls.is_mutable())),
        Some(cls) => return Some(m.is_some_and(|m| m.cls == cls)),
        None => {}
    }
    let dense = m.as_ref().is_some_and(|m| m.cls != MatClass::Rep);
    let sparse = m.as_ref().map(|m| m.cls.is_sparse());
    let mutable = m.as_ref().map(|m| m.cls.is_mutable());
    Some(match class.target {
        "sympy.matrices.matrixbase.MatrixBase" | "sympy.matrices.repmatrix.RepMatrix" => {
            m.is_some()
        }
        "sympy.matrices.dense.DenseMatrix" => dense && sparse == Some(false),
        "sympy.matrices.sparse.SparseRepMatrix" => sparse == Some(true),
        "sympy.matrices.immutable.ImmutableRepMatrix" => mutable == Some(false),
        "sympy.printing.defaults.Printable" => not_ported("isinstance with Printable"),
        "collections.abc.Hashable" => {
            m?;
            mutable == Some(false)
        }
        // _MatrixDeprecatedMeta.__instancecheck__
        t if t.starts_with("sympy.matrices.common.Matrix")
            || t.starts_with("sympy.matrices.matrices.Matrix") =>
        {
            crate::ctx::warn_deprecated();
            m.is_some()
        }
        t => {
            m?;
            if mutable == Some(true) && t.starts_with("sympy.") {
                // MatrixBase, and Printable
                return Some(false);
            }
            return None;
        }
    })
}

// ---------------------------------------------------------------------------
// arguments

fn int(i: usize) -> Obj {
    Obj::Int(Int::from(i as i64))
}

fn fuzzy(b: Option<bool>) -> Obj {
    b.map_or(Obj::None, Obj::Bool)
}

fn mats(v: Vec<Mat>) -> Obj {
    Obj::list(v.into_iter().map(wrap).collect())
}

fn ints(v: &[usize]) -> Vec<Obj> {
    v.iter().map(|i| int(*i)).collect()
}

fn swaps(v: Vec<(usize, usize)>) -> Obj {
    Obj::list(
        v.into_iter()
            .map(|(a, b)| Obj::list(vec![int(a), int(b)]))
            .collect(),
    )
}

fn nested(v: Vec<Vec<usize>>) -> Obj {
    Obj::list(v.iter().map(|r| Obj::list(ints(r))).collect())
}

fn given(o: Option<Obj>) -> Option<Obj> {
    o.filter(|o| !matches!(o, Obj::None))
}

fn required(o: Option<Obj>) -> Obj {
    o.expect("a required argument")
}

/// `as_int(n)`.
fn as_int(o: &Obj) -> i64 {
    let n = match o {
        Obj::Bool(_) => None,
        Obj::Float(_) | Obj::Str(_) | Obj::None => None,
        o => index(o),
    };
    let Some(n) = n else {
        super::routes::not_an_integer(o);
    };
    match n.as_i64() {
        Some(i) if i.unsigned_abs() < 1 << 24 => i,
        _ => not_ported("a matrix of this size"),
    }
}

/// An int that Python only compares and counts with: `True` is one, a symbol
/// has no truth value once it is compared.
fn whole(o: &Obj) -> i64 {
    match o {
        Obj::Bool(b) => i64::from(*b),
        Obj::Float(_) => not_ported("a float for an int of a matrix method"),
        Obj::Expr(e) if e.is_Number() && !e.is_Integer() => {
            not_ported(format!("a {} for an int of a matrix method", type_name(o)))
        }
        o if index(o).is_some() => as_int(o),
        o => type_error(format!("a {} is no int", type_name(o))),
    }
}

/// The dimensions of `eye`, `zeros` and the other constructors.
fn dimensions(rows: &Obj, cols: Option<Obj>) -> (usize, usize) {
    let cols = given(cols).unwrap_or_else(|| rows.clone());
    // rows < 0 or cols < 0, before anything is an int
    let negative = |o: &Obj| match o {
        Obj::Expr(e) if !e.is_Number() && e.is_a(crate::generated::Tag::Expr) => {
            ops::lt(e, &s::zero()).truthy()
        }
        _ => false,
    };
    let below = |o: &Obj| index(o).is_some_and(|i| i.is_negative());
    if !negative(rows) && !below(rows) {
        negative(&cols);
    }
    if below(rows) && index(&cols).is_none() {
        raise(ErrorKind::ValueError, "Both dimensions must be positive");
    }
    let (r, c) = (as_int(rows), as_int(&cols));
    if r < 0 || c < 0 {
        raise(
            ErrorKind::ValueError,
            format!("Cannot create a {r} x {c} matrix. Both dimensions must be positive"),
        );
    }
    (r as usize, c as usize)
}

/// `is_sequence(o)`: the items.
pub(super) fn sequence(o: &Obj) -> Option<Vec<Obj>> {
    Some(match o {
        Obj::List(l) => l.borrow().clone(),
        Obj::Tuple(t) => t.to_vec(),
        Obj::PyRange(..) => super::dispatch::iterate(o),
        Obj::Expr(e) if e.is_cls(C::Tuple) => e.args().iter().cloned().map(Obj::Expr).collect(),
        Obj::Expr(e) if e.is_cls(C::Range) => crate::sets::range::finite_items(e)
            .unwrap_or_else(|| not_ported("the items of this Range"))
            .into_iter()
            .map(Obj::Expr)
            .collect(),
        // (a Point: `__getitem__` and `__iter__`)
        Obj::Expr(e) if e.info().area && e.info().own().has("__getitem__") => {
            return super::areas::iterate(o);
        }
        o if is_matrix(o) => {
            let m = matrix(o).expect("a matrix");
            m.flat().into_iter().map(Obj::Expr).collect()
        }
        Obj::Dict(_) => not_ported("a dict as a sequence"),
        Obj::Expr(e) => {
            e.check_own("__iter__");
            e.check_own("__getitem__");
            return None;
        }
        Obj::Entry(e) if e.kind == NsKind::Other => {
            not_ported(format!("{} as a sequence", e.target))
        }
        // (hasattr(i, '__getitem__') and iterable(i))
        Obj::Inst(_) if pyrun::classes::is_sequence(o) => super::dispatch::iterate(o),
        Obj::Py(_) if super::numpy::entries(o).is_some() => super::dispatch::iterate(o),
        Obj::Array(_) => super::dispatch::iterate(o),
        _ => return None,
    })
}

/// `len(o)` of a sequence with these items: an array counts its entries, not
/// its rows.
fn length(o: &Obj, items: &[Obj]) -> usize {
    use crate::tensor::array::routes::{array, is_array};
    if is_array(o) {
        array(o).len() as usize
    } else {
        items.len()
    }
}

/// An argument that has to be a matrix.
fn mat_arg(o: &Obj, what: &str) -> Mat {
    match o {
        Obj::Expr(e) if operators::is_symbolic(e) => {
            not_ported(format!("{what} with a matrix expression"))
        }
        o => matrix(o).unwrap_or_else(|| not_ported(format!("{what} with a {}", type_name(o)))),
    }
}

/// A place in range (`a2idx(j, n)`).
fn a2idx(o: &Obj, n: usize) -> usize {
    let Some(i) = index(o) else {
        raise(ErrorKind::IndexError, format!("Invalid index a[{o:?}]"));
    };
    let i = i.as_i64().map(|i| if i < 0 { i + n as i64 } else { i });
    match i {
        Some(i) if (0..n as i64).contains(&i) => i as usize,
        _ => raise(
            ErrorKind::IndexError,
            format!("Index out of range: a[{o:?}]"),
        ),
    }
}

/// `slice.indices(n)`.
fn slice_indices(sl: &(Obj, Obj, Obj), n: usize) -> (i64, i64, i64) {
    let part = |o: &Obj| match o {
        Obj::None => None,
        o => Some(
            index(o)
                .unwrap_or_else(|| type_error("slice indices must be integers or None"))
                .as_i64()
                .unwrap_or_else(|| not_ported("a slice of this size")),
        ),
    };
    crate::sets::range::slice_indices(part(&sl.0), part(&sl.1), part(&sl.2), n as i64)
}

/// `range(n)[slice]`.
pub(super) fn slice_items(sl: &(Obj, Obj, Obj), n: usize) -> Vec<usize> {
    let (mut i, stop, step) = slice_indices(sl, n);
    let mut out = Vec::new();
    while step > 0 && i < stop || step < 0 && i > stop {
        out.push(i as usize);
        i += step;
    }
    out
}

// ---------------------------------------------------------------------------
// construction

fn mismatched() -> ! {
    raise(ErrorKind::ValueError, "mismatched dimensions")
}

/// `x.as_explicit()` where `_handle_creation_inputs` calls it.
fn make_explicit(o: &Obj) -> Obj {
    match o {
        Obj::Expr(e)
            if matches!(e.cls(), C::BlockMatrix | C::BlockDiagMatrix)
                || matches!(e.cls(), C::MatrixSymbol | C::RandomMatrixSymbol)
                    && e.args()[1..3].iter().all(|a| a.is_Integer()) =>
        {
            wrap(mex::as_explicit(e))
        }
        Obj::Expr(e)
            if e.info().area
                && e.is_instance("sympy.matrices.expressions.matexpr.MatrixSymbol") =>
        {
            not_ported(format!("as_explicit of a {}", e.class_name()))
        }
        o => o.clone(),
    }
}

/// `MatrixBase._handle_creation_inputs(*args)`: rows, columns, entries.
fn dense_inputs(pos: &[Obj], evaluate: bool) -> (usize, usize, Vec<Expr>) {
    match pos {
        [] => (0, 0, vec![]),
        [o] => {
            if let Some(m) = matrix(o) {
                return (m.rows(), m.cols(), m.flat());
            }
            if let Some((shape, flat)) = super::numpy::entries(o) {
                // _handle_ndarray
                let flat = flat.iter().map(sympify_expr).collect();
                return match shape[..] {
                    [n] => (n, 1, flat),
                    [rows, cols] => (rows, cols, flat),
                    _ => raise(
                        ErrorKind::NotImplementedError,
                        "SymPy supports just 1D and 2D matrices",
                    ),
                };
            }
            if let Obj::Expr(e) = o
                && operators::is_symbolic(e)
            {
                let m = mex::as_explicit(e);
                return (m.rows(), m.cols(), m.flat());
            }
            // (`isinstance(args[0], mp.matrix)`)
            if let Obj::Inst(m) = o
                && m.path() == super::objects::MPMATRIX
            {
                let rows = super::dispatch::iterate(&m.base());
                let rows: Vec<_> = rows.iter().map(super::dispatch::iterate).collect();
                let cols = rows.first().map_or(0, Vec::len);
                let flat = rows.concat().iter().map(sympify_expr).collect();
                return (rows.len(), cols, flat);
            }
            // (`hasattr(args[0], "__array__")`)
            if let Some(a) = array_of(o) {
                return dense_inputs(&[a], evaluate);
            }
            let Some(dat) = sequence(o) else {
                if let Obj::Entry(e) = o {
                    not_ported(format!("a matrix of {}", e.target));
                }
                not_understood();
            };
            sequence_inputs(dat, evaluate)
        }
        [r, c, entries] => {
            let (rows, cols) = dimensions(r, Some(c.clone()));
            if entries.callable() {
                let mut flat = Vec::new();
                for i in 0..rows {
                    for j in 0..cols {
                        let at = [i, j].map(|n| Obj::Expr(Expr::integer(n as i64)));
                        flat.push(sympify_expr(&eval::call(entries, at.to_vec(), vec![])));
                    }
                }
                return (rows, cols, flat);
            }
            let Some(flat) = sequence(entries) else {
                not_understood();
            };
            if length(entries, &flat) != rows * cols {
                raise(
                    ErrorKind::ValueError,
                    "List length should be equal to rows*columns",
                );
            }
            (rows, cols, flat.iter().map(sympify_expr).collect())
        }
        _ => not_understood(),
    }
}

/// `o.__array__()` for an object of a class that has it.
fn array_of(o: &Obj) -> Option<Obj> {
    let class = super::pyrun::classes::class_of(o)?;
    class.own_or_inherited("__array__")?;
    Some(super::dispatch::method(o, "__array__", vec![], vec![]))
}

fn not_understood() -> ! {
    type_error("Data type not understood; expecting list of lists or lists of values.")
}

fn sequence_inputs(dat: Vec<Obj>, evaluate: bool) -> (usize, usize, Vec<Expr>) {
    let ismat = |o: &Obj| is_matrix(o) && evaluate;
    let raw = |o: &Obj| !ismat(o) && sequence(o).is_some();
    let dat: Vec<Obj> = if evaluate {
        dat.iter()
            .map(|row| match row {
                Obj::List(_) | Obj::Tuple(_) => Obj::list(
                    sequence(row)
                        .expect("a sequence")
                        .iter()
                        .map(make_explicit)
                        .collect(),
                ),
                row => make_explicit(row),
            })
            .collect()
    } else {
        dat
    };
    if dat.is_empty() {
        return (0, 0, vec![]);
    }
    let len = |o: &Obj| sequence(o).map_or(0, |v| length(o, &v));
    if dat.iter().all(raw) && len(&dat[0]) == 0 {
        if !dat.iter().all(|i| len(i) == 0) {
            mismatched();
        }
        return (dat.len(), 0, vec![]);
    }
    if !dat.iter().any(|i| raw(i) || ismat(i)) {
        let flat: Vec<Expr> = dat.iter().map(sympify_expr).collect();
        return (flat.len(), 1, flat);
    }
    let mut width: Option<usize> = None;
    let mut widen = |c: usize| {
        if width.is_some_and(|w| w != c) {
            mismatched();
        }
        width = Some(c);
    };
    let mut flat: Vec<Expr> = Vec::new();
    if dat.iter().all(ismat) {
        for i in &dat {
            let m = matrix(i).expect("a matrix");
            if m.rows() != 0 || m.cols() != 0 {
                widen(m.cols());
            }
            flat.extend(m.flat());
        }
        return match width {
            Some(0) => raise(ErrorKind::ZeroDivisionError, "integer division by zero"),
            Some(c) => (flat.len() / c, c, flat),
            None => (0, 0, vec![]),
        };
    }
    if dat.iter().any(ismat) {
        for i in &dat {
            if ismat(i) {
                let m = matrix(i).expect("a matrix");
                flat.extend(m.flat());
                if m.rows() != 0 || m.cols() != 0 {
                    widen(m.cols());
                }
            } else if raw(i) {
                let row = sequence(i).expect("a sequence");
                if !row.is_empty() {
                    widen(length(i, &row));
                    flat.extend(row.iter().map(sympify_expr));
                }
            } else {
                widen(1);
                flat.push(sympify_expr(i));
            }
        }
        return match width {
            Some(0) => raise(ErrorKind::ZeroDivisionError, "integer division by zero"),
            Some(c) => (flat.len() / c, c, flat),
            None => raise(ErrorKind::KeyError, "pop from an empty set"),
        };
    }
    // list of lists; each sublist is a logical row
    let mut rows = 0;
    for row in &dat {
        if !raw(row) && !is_matrix(row) {
            raise(ErrorKind::ValueError, "expecting list of lists");
        }
        if let Some(m) = matrix(row)
            && m.is_empty()
        {
            continue;
        }
        let items = sequence(row).expect("a sequence");
        let (r, c, part) = if evaluate && items.iter().all(ismat) {
            if items.is_empty() {
                // reshape(flatT, [0]) divides by zero
                raise(ErrorKind::ZeroDivisionError, "integer division by zero");
            }
            let t: Vec<Obj> = items
                .iter()
                .map(|i| wrap(matrix(i).expect("a matrix").transpose()))
                .collect();
            let (r, c, flat) = sequence_inputs(t, true);
            let part = (0..c)
                .flat_map(|j| (0..r).map(move |i| (i, j)))
                .map(|(i, j)| flat[i * c + j].clone())
                .collect();
            (c, r, part)
        } else if is_matrix(row) {
            (1, 1, vec![sympify_expr(row)])
        } else {
            let part: Vec<Expr> = items.iter().map(sympify_expr).collect();
            (1, length(row, &items), part)
        };
        widen(c);
        flat.extend(part);
        rows += r;
    }
    (rows, width.unwrap_or(0), flat)
}

type Smat = Vec<((usize, usize), Expr)>;

/// `SparseRepMatrix._handle_creation_inputs(*args)`: rows, columns and the
/// entries by place.
fn sparse_inputs(pos: &[Obj], evaluate: bool) -> (usize, usize, Smat) {
    if let [o] = pos
        && let Some(m) = matrix(o)
    {
        return (m.rows(), m.cols(), m.todok());
    }
    let pos = match pos {
        [Obj::None, o] => vec![Obj::None, Obj::None, o.clone()],
        p => p.to_vec(),
    };
    let from_flat = |(rows, cols, flat): (usize, usize, Vec<Expr>)| {
        if flat.len() < rows * cols {
            raise(ErrorKind::IndexError, "list index out of range");
        }
        let smat = flat
            .into_iter()
            .enumerate()
            .filter(|(_, e)| !sdm::is_zero_value(e))
            .map(|(n, e)| ((n / cols, n % cols), e))
            .collect();
        (rows, cols, smat)
    };
    match pos.as_slice() {
        [Obj::List(_) | Obj::Tuple(_)] => {
            let v = sequence(&pos[0]).expect("a sequence");
            let mut smat = Vec::new();
            let mut c = 0;
            for (i, row) in v.iter().enumerate() {
                let row = match row {
                    Obj::List(_) | Obj::Tuple(_) => sequence(row).expect("a sequence"),
                    o => vec![o.clone()],
                };
                for (j, x) in row.iter().enumerate() {
                    if !py_eq(x, &Obj::Expr(s::zero())) {
                        smat.push(((i, j), sympify_expr(x)));
                    }
                }
                c = c.max(row.len());
            }
            (if c == 0 { 0 } else { v.len() }, c, smat)
        }
        [r, c, entries] => {
            let shape = match (r, c) {
                (Obj::None, Obj::None) => None,
                (Obj::None, _) | (_, Obj::None) => raise(
                    ErrorKind::ValueError,
                    "Pass rows=None and no cols for autosizing.",
                ),
                _ => Some((as_int(r), as_int(c))),
            };
            let size = |n: i64| {
                usize::try_from(n).unwrap_or_else(|_| not_ported("a matrix of negative size"))
            };
            if entries.callable() {
                let Some((r, c)) = shape else {
                    raise(
                        ErrorKind::ValueError,
                        "rows and cols must be integers for this specification.",
                    );
                };
                let (rows, cols) = (Obj::Int(Int::from(r)), Obj::Int(Int::from(c)));
                return from_flat(dense_inputs(&[rows, cols, entries.clone()], evaluate));
            }
            let mut smat: Smat = Vec::new();
            let items: Option<Vec<(Obj, Obj)>> = match entries {
                Obj::Dict(d) => Some(d.borrow().to_vec()),
                Obj::Expr(e) if e.is_cls(C::Dict) => Some(
                    crate::containers::dict_items(e)
                        .into_iter()
                        .map(|(k, v)| (Obj::Expr(k), Obj::Expr(v)))
                        .collect(),
                ),
                _ => None,
            };
            let mut places: HashMap<(usize, usize), usize> = HashMap::default();
            let mut update = |i: usize, j: usize, v: Expr| {
                if sdm::nonzero(&v) {
                    match places.entry((i, j)) {
                        Entry::Occupied(at) => {
                            if smat[*at.get()].1 != v {
                                raise(ErrorKind::ValueError, "There is a collision");
                            }
                        }
                        Entry::Vacant(new) => {
                            new.insert(smat.len());
                            smat.push(((i, j), v));
                        }
                    }
                }
            };
            if let Some(items) = items {
                for (k, v) in &items {
                    let Some([r, c]) = sequence(k).and_then(|k| <[Obj; 2]>::try_from(k).ok())
                    else {
                        not_ported("the keys of this dict as places in a matrix");
                    };
                    let at = |o: &Obj| {
                        index(o)
                            .and_then(|i| i.as_usize())
                            .unwrap_or_else(|| not_ported("a place in a matrix of this kind"))
                    };
                    let (r, c) = (at(&r), at(&c));
                    let block = match v {
                        v if is_matrix(v) => matrix(v).expect("a matrix").todok(),
                        Obj::List(_) | Obj::Tuple(_) => {
                            // (this replaces what was collected so far)
                            if items.len() > 1 {
                                not_ported("a dict of nested lists as a sparse matrix");
                            }
                            sparse_inputs(std::slice::from_ref(v), evaluate).2
                        }
                        v => vec![((0, 0), sympify_expr(v))],
                    };
                    for ((i, j), e) in block {
                        update(r + i, c + j, e);
                    }
                }
            } else if let Some(flat) = sequence(entries) {
                if flat.iter().any(|i| sequence(i).is_some()) {
                    smat = sparse_inputs(std::slice::from_ref(entries), evaluate).2;
                } else {
                    let Some((rows, cols)) = shape else {
                        type_error("unsupported operand type(s) for *: 'NoneType' and 'NoneType'");
                    };
                    if flat.len() as i64 != rows * cols {
                        raise(
                            ErrorKind::ValueError,
                            "The length of the flat list does not match the specified size",
                        );
                    }
                    return from_flat((
                        size(rows),
                        size(cols),
                        flat.iter().map(sympify_expr).collect(),
                    ));
                }
            } else if let Obj::Entry(_) | Obj::Expr(_) = entries {
                not_ported("a sparse matrix of these entries");
            }
            let end = |f: fn(&(usize, usize)) -> usize| {
                smat.iter().map(|(k, _)| f(k) + 1).max().unwrap_or(0)
            };
            let (needed_rows, needed_cols) = (end(|k| k.0), end(|k| k.1));
            let Some((rows, cols)) = shape else {
                return (needed_rows, needed_cols, smat);
            };
            for ((i, j), _) in &smat {
                if *i != 0 && *i as i64 >= rows || *j != 0 && *j as i64 >= cols {
                    raise(
                        ErrorKind::ValueError,
                        "The location is out of the designated range",
                    );
                }
            }
            (size(rows), size(cols), smat)
        }
        pos => from_flat(dense_inputs(pos, evaluate)),
    }
}

/// `cls(*args, **kwargs)`.
pub(crate) fn new(cls: MatClass, mut args: Args) -> Obj {
    if cls == MatClass::ImmutableDense
        && let [Obj::Expr(e)] = args.pos.as_slice()
        && e.is_cls(C::ImmutableDenseMatrix)
    {
        return args.pos[0].clone();
    }
    let evaluate = args.take("evaluate").is_none_or(|v| v.truthy());
    if args.take("copy").is_some_and(|v| !v.truthy()) && args.pos.len() != 3 {
        type_error("'copy=False' requires a matrix be initialized as rows,cols,[list]");
    }
    // (other keywords are ignored)
    if !args.kw.is_empty() {
        not_ported("a matrix with other keywords");
    }
    let mut m = new_from(cls, &args.pos, evaluate);
    m.integer_size = matches!(args.pos.as_slice(), [Obj::Expr(e)]
        if operators::is_symbolic(e) && mex::int_shape(e) == (false, false));
    wrap(m)
}

fn new_from(cls: MatClass, pos: &[Obj], evaluate: bool) -> Mat {
    if cls.is_sparse() {
        let (rows, cols, smat) = sparse_inputs(pos, evaluate);
        Mat::from_dok(cls, rows, cols, smat)
    } else {
        let (rows, cols, mut flat) = dense_inputs(pos, evaluate);
        // (arrays of a higher rank have fewer items than their length)
        flat.resize(rows * cols, s::zero());
        Mat::new(cls, rows, cols, flat)
    }
}

/// `cls.diag(*args, strict, unpack, rows, cols)`.
fn diag(cls: MatClass, mut args: Args, strict: bool, unpack: bool) -> Obj {
    let strict = args.take("strict").map_or(strict, |v| v.truthy());
    let unpack = args.take("unpack").map_or(unpack, |v| v.truthy());
    let rows = given(args.take("rows"));
    let cols = given(args.take("cols"));
    let cls = match given(args.take("cls")) {
        Some(Obj::Entry(e)) if matrix_class(e.target).is_some() => {
            matrix_class(e.target).expect("a matrix class")
        }
        Some(_) => not_ported("diag with this cls"),
        None => cls,
    };
    if !args.kw.is_empty() {
        not_ported("diag with other keywords");
    }
    let mut pos = args.pos;
    if unpack
        && let [one] = pos.as_slice()
        && !is_matrix(one)
        && let Some(items) = sequence(one)
    {
        pos = items;
    }
    let mut entries: Smat = Vec::new();
    let (mut rmax, mut cmax) = (0, 0);
    for m in &pos {
        let (r, c, block) = match m {
            Obj::List(_) => {
                if strict {
                    let m = new_from(MatClass::Dense, std::slice::from_ref(m), true);
                    (m.rows(), m.cols(), full(&m))
                } else {
                    let (r, c, smat) = sparse_inputs(std::slice::from_ref(m), true);
                    (r, c, smat)
                }
            }
            Obj::Expr(e) if operators::is_symbolic(e) => {
                not_ported("diag with a matrix expression")
            }
            m if is_matrix(m) => {
                let m = matrix(m).expect("a matrix");
                (m.rows(), m.cols(), full(&m))
            }
            Obj::Entry(e) => not_ported(format!("diag of {}", e.target)),
            m => (1, 1, vec![((0, 0), sympify_expr(m))]),
        };
        for ((i, j), e) in block {
            entries.push(((i + rmax, j + cmax), e));
        }
        rmax += r;
        cmax += c;
    }
    let (rows, cols) = match (rows, cols) {
        (None, None) => (rmax, cmax),
        (a, b) => {
            let first = a.clone().or(b.clone()).expect("one is given");
            let second = if a.is_some() { b } else { None };
            let first = as_int(&first).max(0) as usize;
            let second = second.map_or(first, |c| as_int(&c).max(0) as usize);
            (first, second)
        }
    };
    if rows < rmax || cols < cmax {
        raise(
            ErrorKind::ValueError,
            format!(
                "The constructed matrix is {rmax} x {cmax} but a size of {rows} x {cols} was \
                 specified."
            ),
        );
    }
    super::eval::room_for(rows.saturating_mul(cols));
    let mut flat = vec![s::zero(); rows * cols];
    for ((i, j), e) in entries {
        flat[i * cols + j] = e;
    }
    wrap(Mat::new(cls, rows, cols, flat))
}

fn full(m: &Mat) -> Smat {
    let cols = m.cols();
    m.flat()
        .into_iter()
        .enumerate()
        .map(|(n, e)| ((n / cols, n % cols), e))
        .collect()
}

/// Whether `target.name(*matrices)` of a base class of matrices is one of
/// [`class_method`].
pub(super) fn is_base_method(target: &str, name: &str) -> bool {
    matches!(
        target,
        "sympy.matrices.matrixbase.MatrixBase"
            | "sympy.matrices.repmatrix.RepMatrix"
            | "sympy.matrices.dense.DenseMatrix"
            | "sympy.matrices.sparse.SparseRepMatrix"
    ) && matches!(name, "hstack" | "vstack" | "orthogonalize")
}

/// Whether [`class_method`] knows `name`.
pub(super) fn is_class_method(name: &str) -> bool {
    [
        "eye",
        "zeros",
        "ones",
        "diag",
        "jordan_block",
        "wilkinson",
        "hstack",
        "vstack",
        "irregular",
        "companion",
        "_fromrep",
    ]
    .contains(&name)
}

/// The class methods; the arguments again for a name that is none.
fn class_method(cls: MatClass, name: &str, mut args: Args) -> Result<Obj, Args> {
    let target = |args: &mut Args| match given(args.take("cls")) {
        Some(Obj::Entry(e)) if matrix_class(e.target).is_some() => {
            matrix_class(e.target).expect("a matrix class")
        }
        Some(_) => not_ported("a constructor with this cls"),
        None => cls,
    };
    Ok(match name {
        "eye" | "zeros" | "ones" => {
            let cls = target(&mut args);
            let [rows, cols] = args.bind(["rows", "cols"], 1);
            let rows = required(rows);
            if name == "ones" {
                as_int(&rows);
                given(cols.clone()).map(|c| as_int(&c));
            }
            let (r, c) = dimensions(&rows, cols);
            wrap(match name {
                "eye" => special::eye(cls, r, c),
                "zeros" => special::zeros(cls, r, c),
                _ => special::ones(cls, r, c),
            })
        }
        "diag" => diag(cls, args, false, true),
        "_fromrep" => {
            let [rep] = args.bind(["rep"], 1);
            match domainmatrix::domain_matrix(&required(rep)) {
                Some(rep) if !cls.is_mutable() && !domainmatrix::is_plain(&rep) => {
                    other_domain(cls, &rep)
                }
                Some(rep) => wrap(domainmatrix::from_rep(cls, &rep)),
                None => not_ported("_fromrep of another object"),
            }
        }
        "jordan_block" => {
            let cls = target(&mut args);
            let band = args.take("band");
            let other = given(args.take("eigenval"));
            let [size, value] = args.bind(["size", "eigenvalue"], 0);
            let value = match (given(value), other) {
                (None, None) => raise(ErrorKind::ValueError, "Must supply an eigenvalue"),
                (Some(a), Some(b)) if !py_eq(&a, &b) => {
                    raise(ErrorKind::ValueError, "Inconsistent values are given")
                }
                (a, b) => b.or(a).expect("one is given"),
            };
            let Some(size) = given(size) else {
                raise(ErrorKind::ValueError, "Must supply a matrix size");
            };
            let n = as_int(&size);
            if n < 0 {
                dimensions(&size, None);
            }
            let lower = matches!(band, Some(Obj::Str(b)) if &*b == "lower");
            wrap(special::jordan_block(
                cls,
                n as usize,
                &sympify_expr(&value),
                lower,
            ))
        }
        "wilkinson" => {
            let cls = target(&mut args);
            let [n] = args.bind(["n"], 1);
            let n = as_int(&required(n));
            if n < 0 {
                not_ported("wilkinson of a negative number");
            }
            let (a, b) = special::wilkinson(cls, n as usize);
            Obj::tuple(vec![wrap(a), wrap(b)])
        }
        "hstack" | "vstack" => {
            args.no_more_keywords();
            if let Some(v) = pyrun::matrices::joined(name, &args.pos) {
                return Ok(v);
            }
            let v: Vec<Mat> = args.pos.iter().map(|o| mat_arg(o, name)).collect();
            wrap(if name == "hstack" {
                Mat::hstack(cls, &v)
            } else {
                Mat::vstack(cls, &v)
            })
        }
        "irregular" => {
            args.no_more_keywords();
            let Some((n, rest)) = args.pos.split_first() else {
                type_error("irregular() missing 1 required positional argument: 'ntop'");
            };
            let v: Vec<Mat> = rest
                .iter()
                .map(|o| match o {
                    Obj::Expr(e) if operators::is_symbolic(e) => mex::as_explicit(e),
                    // dat = [i.rows for i in b]
                    Obj::Int(_) => raise(
                        ErrorKind::AttributeError,
                        "'int' object has no attribute 'rows'",
                    ),
                    o => mat_arg(o, name),
                })
                .collect();
            wrap(Mat::irregular(cls, as_int(n).max(0) as usize, &v))
        }
        "orthogonalize" => {
            let normalize = args.take("normalize").is_some_and(|v| v.truthy());
            let rankcheck = args.take("rankcheck").is_some_and(|v| v.truthy());
            args.no_more_keywords();
            let v: Vec<Mat> = args.pos.iter().map(|o| mat_arg(o, name)).collect();
            mats(Mat::orthogonalize(cls, &v, normalize, rankcheck))
        }
        "companion" => {
            let [p] = args.bind(["poly"], 1);
            more::companion(cls, &required(p))
        }
        "from_dok" => {
            let [rows, cols, dok] = args.bind(["rows", "cols", "dok"], 3);
            let rows = required(rows);
            // (the sizes are kept as they are given)
            let integer_size = matches!(cols, Some(Obj::Expr(_)));
            let (r, c) = dimensions(&rows, cols);
            let entries = match required(dok) {
                Obj::Dict(d) => d.borrow().clone(),
                o => not_ported(format!("from_dok of a {}", type_name(&o))),
            };
            let entries: Vec<(Obj, Expr)> = entries
                .into_iter()
                .map(|(k, v)| (k, sympify_expr(&v)))
                .collect();
            let mut smat = Vec::new();
            for (k, v) in entries {
                let Some([i, j]) = sequence(&k).and_then(|k| <[Obj; 2]>::try_from(k).ok()) else {
                    not_ported("the keys of this dict as places in a matrix");
                };
                if !sdm::nonzero(&v) {
                    continue;
                }
                let at = |o: &Obj, n: usize| match index(o) {
                    None => not_ported("a place in a matrix of this kind"),
                    Some(i) => (i.as_usize().filter(|i| *i < n)).unwrap_or_else(|| {
                        raise(ErrorKind::DMBadInputError, "Row or column out of range")
                    }),
                };
                smat.push(((at(&i, r), at(&j, c)), v));
            }
            let mut m = Mat::from_dok(cls, r, c, smat);
            m.integer_size = integer_size;
            wrap(m)
        }
        _ => return Err(args),
    })
}

// ---------------------------------------------------------------------------
// functions

/// The functions of `sympy.matrices`; gives the arguments back if
/// `target` is none of them.
pub(super) fn call_function(target: &str, mut args: Args) -> Result<Obj, Args> {
    if let Some(cls) = matrix_class(target) {
        return Ok(new(cls, args));
    }
    match target {
        "sympy.matrices.matrixbase.a2idx" | "sympy.matrices.common.a2idx" => {
            let [j, n] = args.bind(["j", "n"], 1);
            let j = j.expect("required");
            return Ok(match given(n) {
                Some(n) => int(a2idx(&j, whole(&n).max(0) as usize)),
                None => match index(&j) {
                    Some(i) => Obj::Int(i),
                    None => raise(ErrorKind::IndexError, format!("Invalid index a[{j:?}]")),
                },
            });
        }
        "sympy.matrices.immutable.sympify_matrix" => {
            let [m] = args.bind(["arg"], 1);
            return Ok(wrap(mat_arg(&required(m), "sympify_matrix").as_immutable()));
        }
        _ => {}
    }
    let Some(name) = target.strip_prefix("sympy.matrices.dense.") else {
        return Err(args);
    };
    let dense = MatClass::Dense;
    Ok(match name {
        "eye" => return class_method(dense, name, args),
        "zeros" | "ones" => {
            if let Some(c) = args.take("c") {
                args.kw.push(("cols".to_string(), c));
            }
            return class_method(dense, name, args);
        }
        "diag" => diag(dense, args, true, false),
        "jordan_cell" => {
            let [value, n] = args.bind(["eigenval", "n"], 2);
            args.kw = vec![
                ("size".to_string(), required(n)),
                ("eigenvalue".to_string(), required(value)),
            ];
            return class_method(dense, "jordan_block", args);
        }
        "rot_givens" => {
            let [i, j, theta, dim] = args.bind(["i", "j", "theta", "dim"], 3);
            let small = |o: Obj| match &o {
                Obj::Int(n) => n.as_i64().unwrap_or_else(|| not_ported("rot_givens")),
                Obj::Bool(_) => not_ported("rot_givens of bools"),
                _ => raise(ErrorKind::ValueError, "dim, i and j must be integers"),
            };
            let dim = dim.map_or(3, small);
            wrap(special::rot_givens(
                small(required(i)),
                small(required(j)),
                &sympify_expr(&required(theta)),
                dim,
            ))
        }
        "rot_axis1" | "rot_axis2" | "rot_axis3" | "rot_ccw_axis1" | "rot_ccw_axis2"
        | "rot_ccw_axis3" => {
            let [theta] = args.bind(["theta"], 1);
            let (i, j) = match &name[name.len() - 1..] {
                "1" => (1, 2),
                "2" => (2, 0),
                _ => (0, 1),
            };
            let (i, j) = if name.contains("ccw") { (j, i) } else { (i, j) };
            wrap(special::rot_givens(
                i,
                j,
                &sympify_expr(&required(theta)),
                3,
            ))
        }
        "casoratian" => {
            let [seqs, n, zero] = args.bind(["seqs", "n", "zero"], 2);
            let seqs = exprs(&required(seqs));
            Obj::Expr(special::casoratian(
                &seqs,
                &sympify_expr(&required(n)),
                zero.is_none_or(|v| v.truthy()),
            ))
        }
        "wronskian" => {
            let [f, var, method] = args.bind(["functions", "var", "method"], 2);
            let method = method_name(method, "bareiss");
            Obj::Expr(special::wronskian(
                &exprs(&required(f)),
                &sympify_expr(&required(var)),
                &method,
            ))
        }
        "hessian" => {
            let [f, vars, constraints] = args.bind(["f", "varlist", "constraints"], 2);
            let vars = required(vars);
            if let Some(m) = matrix(&vars)
                && m.rows() != 1
                && m.cols() != 1
            {
                raise(
                    ErrorKind::ShapeError,
                    "`varlist` must be a column or row vector.",
                );
            }
            if sequence(&vars).is_none() {
                raise(
                    ErrorKind::ValueError,
                    "Improper variable list in hessian function",
                );
            }
            let f = required(f);
            let Obj::Expr(f) = f else {
                if exprs(&vars).is_empty() {
                    raise(ErrorKind::ShapeError, "`len(varlist)` must not be zero.");
                }
                not_ported("hessian of a Python object");
            };
            let constraints = constraints.map_or(vec![], |c| exprs(&c));
            wrap(special::hessian(&f, &exprs(&vars), &constraints))
        }
        "GramSchmidt" => {
            let [v, normal] = args.bind(["vlist", "orthonormal"], 1);
            let v: Vec<Mat> = super::dispatch::iterate(&required(v))
                .iter()
                .map(|o| mat_arg(o, name))
                .collect();
            let normal = normal.is_some_and(|v| v.truthy());
            mats(Mat::orthogonalize(dense, &v, normal, true))
        }
        "matrix_multiply_elementwise" => {
            let [a, b] = args.bind(["A", "B"], 2);
            let (a, b) = (required(a), required(b));
            if pyrun::matrices::is_matrix(&a) {
                return Ok(dispatch::method(
                    &a,
                    "multiply_elementwise",
                    vec![b],
                    vec![],
                ));
            }
            wrap(mat_arg(&a, name).multiply_elementwise(&mat_arg(&b, name)))
        }
        _ => return Err(args),
    })
}

/// The items of a sequence, sympified.
fn exprs(o: &Obj) -> Vec<Expr> {
    sequence(o)
        .unwrap_or_else(|| not_ported(format!("a {} as a sequence", type_name(o))))
        .iter()
        .map(sympify_expr)
        .collect()
}

fn method_name(o: Option<Obj>, default: &str) -> String {
    match o {
        None => default.to_string(),
        Some(Obj::Str(t)) => t.to_string(),
        Some(_) => not_ported("a method that is no string"),
    }
}

// ---------------------------------------------------------------------------
// items

/// `M[key]`.
pub(super) fn subscript(o: &Obj, key: &Obj) -> Obj {
    let m = matrix(o).expect("a matrix");
    let (rows, cols) = m.shape();
    if let Obj::Tuple(t) = key {
        let [i, j] = t.as_slice() else {
            raise(ErrorKind::ValueError, "not two values to unpack");
        };
        let place = |o: &Obj, n: usize| match o {
            Obj::Tuple(_) | Obj::List(_) | Obj::Slice(_) => None,
            o => index(o).and_then(|_| catch(|| a2idx(o, n)).ok()),
        };
        if let (Some(i), Some(j)) = (place(i, rows), place(j, cols)) {
            return Obj::Expr(m.get(i, j));
        }
        let symbolic = |o: &Obj| {
            matches!(o, Obj::Expr(e)
                if e.is_a(crate::generated::Tag::Expr) && !e.is_number() && !is_matrix(o))
        };
        if symbolic(i) || symbolic(j) {
            for (o, n) in [(i, rows), (j, cols)] {
                if let Some(k) = index(o)
                    && !(0..n as i64).contains(&k.as_i64().unwrap_or(-1))
                {
                    if matches!(o, Obj::Expr(_)) {
                        not_ported("a MatrixElement out of range");
                    }
                    raise(ErrorKind::ValueError, "index out of boundary");
                }
            }
            return Obj::Expr(mex::matrix_element(
                &m.to_expr(),
                &sympify_strict(i),
                &sympify_strict(j),
            ));
        }
        let axis = |o: &Obj, n: usize| match o {
            Obj::Slice(sl) => slice_items(sl, n),
            o => {
                let v = match sequence(o) {
                    Some(v) => v,
                    None => vec![o.clone()],
                };
                places(&v, n)
            }
        };
        return wrap(m.extract(&axis(i, rows), &axis(j, cols)));
    }
    if let Obj::Slice(sl) = key {
        let v = slice_items(sl, m.len());
        return Obj::list(v.into_iter().map(|n| Obj::Expr(m.nth(n))).collect());
    }
    let Some(n) = index(key) else {
        if m.is_empty() {
            type_error("list indices must be integers or slices");
        }
        type_error("this object cannot be interpreted as an integer");
    };
    let n = n.as_i64().unwrap_or(i64::MAX);
    let len = m.len() as i64;
    if !(-len..len).contains(&n) {
        raise(ErrorKind::IndexError, "index out of range");
    }
    Obj::Expr(m.nth(n.rem_euclid(len) as usize))
}

/// The rows or columns a list names (`extract`): numbers or flags.
fn places(v: &[Obj], n: usize) -> Vec<usize> {
    if !v.is_empty() && v.iter().all(|o| matches!(o, Obj::Bool(_))) {
        let v: Vec<usize> = v
            .iter()
            .enumerate()
            .filter(|(_, o)| o.truthy())
            .map(|(i, _)| i)
            .collect();
        if v.iter().any(|i| *i >= n) {
            raise(ErrorKind::IndexError, "Index out of range");
        }
        return v;
    }
    v.iter().map(|o| a2idx(o, n)).collect()
}

/// `M[key] = value`.
pub(super) fn set_item(o: &Obj, key: &Obj, value: &Obj) {
    let Obj::Matrix(rc) = o else {
        type_error("Cannot set values of an immutable matrix");
    };
    let (rows, cols) = rc.borrow().shape();
    // key2ij
    let keys: [Obj; 2] = match (sequence(key), key) {
        (Some(k), _) => {
            let Ok([i, j]) = <[Obj; 2]>::try_from(k) else {
                type_error("key must be a sequence of length 2");
            };
            let at = |o: Obj, n: usize| match o {
                Obj::Slice(_) => o,
                o => int(a2idx(&o, n)),
            };
            [at(i, rows), at(j, cols)]
        }
        (None, Obj::Slice(sl)) => {
            let (a, b, _) = slice_indices(sl, rows * cols);
            [a, b].map(|i| Obj::Int(Int::from(i)))
        }
        _ => {
            let n = a2idx(key, rows * cols);
            [int(n / cols), int(n % cols)]
        }
    };
    let slices = keys.iter().any(|k| matches!(k, Obj::Slice(_)));
    let mut value = value.clone();
    let list = !matches!(&value, Obj::Expr(_)) && !is_matrix(&value) && sequence(&value).is_some();
    let tuple = matches!(&value, Obj::Expr(e) if e.is_cls(C::Tuple));
    if slices {
        if !is_matrix(&value) && !list && !tuple {
            raise(ErrorKind::ValueError, "unexpected value");
        }
        if !is_matrix(&value) {
            let cls = rc.borrow().cls;
            value = wrap(new_from(cls, &[value], true));
        }
        let bounds = |k: &Obj, n: usize| match k {
            Obj::Slice(_) if n == 0 => (0, 0),
            Obj::Slice(sl) => {
                let (a, b, _) = slice_indices(sl, n);
                (a, b)
            }
            k => {
                let i = a2idx(k, n) as i64;
                (i, i + 1)
            }
        };
        copyin(rc, bounds(&keys[0], rows), bounds(&keys[1], cols), &value);
        return;
    }
    let [i, j] = keys.map(|k| index(&k).and_then(|i| i.as_i64()).expect("a small int"));
    if list {
        value = wrap(new_from(MatClass::Dense, &[value], true));
    }
    if let Some(m) = matrix(&value) {
        let (r, c) = if let (Obj::Slice(_), false) = (key, cols == 0) {
            // (slice(*divmod(i, cols)), slice(*divmod(j, cols)))
            let w = cols as i64;
            let part = |n: i64, len: usize| {
                let sl = (
                    Obj::Int(Int::from(n.div_euclid(w))),
                    Obj::Int(Int::from(n.rem_euclid(w))),
                    Obj::None,
                );
                let (a, b, _) = slice_indices(&sl, len);
                (a, b)
            };
            (part(i, rows), part(j, cols))
        } else {
            let (r1, c1) = (i + m.rows() as i64, j + m.cols() as i64);
            ((i, r1.min(rows as i64)), (j, c1.min(cols as i64)))
        };
        copyin(rc, r, c, &value);
        return;
    }
    if matches!(key, Obj::Slice(_)) {
        not_ported("setting a slice of a matrix to a number");
    }
    let e = sympify_expr(&value);
    rc.borrow_mut().set(i as usize, j as usize, e);
}

/// `copyin_matrix` between bounds.
fn copyin(rc: &Rc<RefCell<Mat>>, r: (i64, i64), c: (i64, i64), value: &Obj) {
    let value = matrix(value).expect("a matrix");
    if (value.rows() as i64, value.cols() as i64) != (r.1 - r.0, c.1 - c.0) {
        raise(
            ErrorKind::ShapeError,
            "The Matrix `value` doesn't have the same dimensions as the in sub-Matrix given by \
             `key`.",
        );
    }
    rc.borrow_mut().copyin(r.0 as usize, c.0 as usize, &value);
}

// ---------------------------------------------------------------------------
// operators

fn operand(o: &Obj) -> Option<Operand> {
    if let Some(m) = matrix(o) {
        return Some(Operand::Mat(m));
    }
    match o {
        Obj::Expr(e) => Some(Operand::Expr(e.clone())),
        Obj::Int(_) | Obj::Float(_) | Obj::Complex(..) => Some(Operand::Expr(sympify_strict(o))),
        // (_matrixify)
        o if let Some((shape, flat)) = super::numpy::entries(o)
            && let [rows, cols] = shape[..] =>
        {
            let flat = flat.iter().map(sympify_expr).collect();
            Some(Operand::Mat(Mat::new(MatClass::Dense, rows, cols, flat)))
        }
        o => super::numpy::converted(o).map(Operand::Expr),
    }
}

/// `a <op> b` where one is an explicit matrix.
pub(crate) fn binop(op: Kind, a: &Obj, b: &Obj) -> Obj {
    // NaN.__add__ and the like give nan, whatever the other is
    if matches!(a, Obj::Expr(e) if e.is_cls(C::NaN))
        && matches!(op, Kind::Add | Kind::Sub | Kind::Mult | Kind::Div)
    {
        return a.clone();
    }
    let (Some(x), Some(y)) = (operand(a), operand(b)) else {
        for o in [a, b] {
            match o {
                // (`scalar_mul`, for what is no `Collection`)
                Obj::None if op == Kind::Mult => raise(
                    ErrorKind::SympifyError,
                    "cannot sympify object of type 'NoneType'",
                ),
                Obj::List(_) | Obj::Tuple(_) | Obj::None | Obj::Set(_) | Obj::Dict(_) => {
                    // *: a sequence is repeated by a number only
                    type_error("unsupported operand type(s) for a matrix");
                }
                o if operand(o).is_some() => {}
                Obj::Str(_) if op == Kind::Mult => {
                    raise(ErrorKind::SympifyError, "a string is no matrix entry")
                }
                o => not_ported(format!("a matrix and a {}", type_name(o))),
            }
        }
        unreachable!("one of them is no operand");
    };
    let name = match op {
        Kind::Add => "add",
        Kind::Sub => "sub",
        Kind::Mult => "mul",
        Kind::MatMult => "matmul",
        Kind::Div => "truediv",
        Kind::Pow => "pow",
        Kind::Mod => "mod",
        Kind::FloorDiv => "floordiv",
        _ => type_error("unsupported operand type(s) for a matrix"),
    };
    for (o, other) in [(a, &y), (b, &x)] {
        // (a matrix expression sympifies the other)
        if let (Obj::Matrix(m), Operand::Expr(e)) = (o, other)
            && m.borrow().cls == MatClass::Rep
            && operators::is_symbolic(e)
        {
            eval::convert(o);
        }
    }
    // Python tries `a.__mul__(3)` first for a number too
    result(operators::binary_operands(name, &x, &y))
}

/// What the methods of `MatrixBase` do that both derived classes define.
fn only_dense_or_sparse() -> ! {
    raise(
        ErrorKind::NotImplementedError,
        "This function is implemented in DenseMatrix or SparseMatrix",
    )
}

fn result(o: Operand) -> Obj {
    match o {
        Operand::Mat(m) => wrap(m),
        Operand::Expr(e) => Obj::Expr(e),
    }
}

/// `a == b` where one is an explicit matrix.
pub(super) fn eq(a: &Obj, b: &Obj) -> bool {
    // (an object of a subclass is one more matrix)
    let (a, b) = (&plain(a), &plain(b));
    match (matrix(a), matrix(b)) {
        (Some(a), Some(b)) => a == b,
        _ => match if is_matrix(a) { b } else { a } {
            Obj::Entry(e) if !eval::is_opaque(e) => {
                not_ported(format!("comparing a matrix with {}", e.target))
            }
            _ => false,
        },
    }
}

// ---------------------------------------------------------------------------
// attributes

/// `M.name`.
pub(super) fn attribute(o: &Obj, name: &str) -> Obj {
    let m = matrix(o).expect("a matrix");
    if let Some(v) = value_attribute(&m, name).or_else(|| more::attribute(&m, name)) {
        return v;
    }
    if is_missing(m.cls, name) {
        check_attribute(o, name);
    }
    match (o, name) {
        (_, "__class__" | "func") if !(name == "func" && m.cls.is_mutable()) => class_obj(m.cls),
        (_, "D") if m.rows() == 4 => wrap(m.adjoint().matmul(&super::matrix_tools::gamma0())),
        (_, "D") if m.rows() != 4 => raise(ErrorKind::AttributeError, "D"),
        _ if more::has_method(name)
            || MORE.contains(&name)
            || name == "dual"
            || super::mateig::is_method(name)
            || is_class_method(name)
            || METHODS.contains(&name)
            || ELEMENTWISE.contains(&name) =>
        {
            Obj::Method(Rc::new((o.clone(), name.to_string())))
        }
        (Obj::Expr(e), _) => {
            calls::check_attribute(e, name);
            if let Some(fact) = name
                .strip_prefix("is_")
                .and_then(crate::facts::Fact::from_name)
            {
                return fuzzy(e.is(fact));
            }
            super::routes::attribute(e, name)
                .unwrap_or_else(|| not_ported(format!("the attribute {name} of a matrix")))
        }
        _ => {
            check_attribute(o, name);
            not_ported(format!("the attribute {name} of a matrix"))
        }
    }
}

/// What only the mutable classes have.
const IN_PLACE: [&str; 10] = [
    "col_op",
    "col_swap",
    "copyin_list",
    "copyin_matrix",
    "fill",
    "row_add",
    "row_mult",
    "row_op",
    "row_swap",
    "zip_row_op",
];

/// What only the sparse classes have.
const SPARSE: [&str; 9] = [
    "CL",
    "RL",
    "_smat",
    "col_list",
    "liupc",
    "nnz",
    "row_list",
    "row_structure_symbolic_cholesky",
    "scalar_multiply",
];

/// Whether `cls` lacks what some other matrix class has.
fn is_missing(cls: MatClass, name: &str) -> bool {
    IN_PLACE.contains(&name) && !cls.is_mutable()
        || SPARSE.contains(&name) && !cls.is_sparse()
        || name == "_mat" && cls.is_sparse()
        || name == "rewrite" && cls.is_mutable()
        || name == "as_immutable" && cls == MatClass::Rep
}

/// The dotted name of the class.
fn class_path(cls: MatClass) -> &'static str {
    match cls {
        MatClass::Dense => "sympy.matrices.dense.MutableDenseMatrix",
        MatClass::ImmutableDense => "sympy.matrices.immutable.ImmutableDenseMatrix",
        MatClass::Sparse => "sympy.matrices.sparse.MutableSparseMatrix",
        MatClass::ImmutableSparse => "sympy.matrices.immutable.ImmutableSparseMatrix",
        MatClass::Rep => "sympy.matrices.repmatrix.MutableRepMatrix",
    }
}

/// The `AttributeError` for a name that the class of `o` does not have.
fn check_attribute(o: &Obj, name: &str) {
    let m = matrix(o).expect("a matrix");
    if is_missing(m.cls, name) {
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute '{name}'", m.cls.name()),
        );
    }
    match o {
        Obj::Expr(e) => calls::check_attribute(e, name),
        _ => {
            let class = super::instance::ObjClass::of_path(class_path(m.cls));
            if !name.starts_with("__") && class.lookup(name).is_none() {
                raise(
                    ErrorKind::AttributeError,
                    format!("'{}' object has no attribute '{name}'", m.cls.name()),
                );
            }
        }
    }
}

/// A number of rows or columns: see [`Mat::integer_size`].
fn size(m: &Mat, n: usize) -> Obj {
    if m.integer_size {
        Obj::Expr(Expr::integer(n as i64))
    } else {
        int(n)
    }
}

fn value_attribute(m: &Mat, name: &str) -> Option<Obj> {
    Some(match name {
        "_rep" => domainmatrix::wrap(m.rep.to_dm()),
        "T" => wrap(m.transpose()),
        "H" => wrap(m.adjoint()),
        "C" => wrap(m.conjugate()),
        "I" if !m.cls.is_mutable() => wrap(m.eval_inverse()),
        "I" => raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'I'", m.cls.name()),
        ),
        "rows" => size(m, m.rows()),
        "cols" => size(m, m.cols()),
        "shape" => Obj::tuple(vec![size(m, m.rows()), size(m, m.cols())]),
        "_op_priority" => Obj::Float(op_priority(m.cls)),
        "_class_priority" => Obj::Int(m.cls.priority().into()),
        "is_square" => Obj::Bool(m.is_square()),
        "is_Matrix" => Obj::Bool(true),
        "is_MatrixExpr" => {
            // DenseMatrix says False; the sparse classes do not, and
            // MatrixExpr says True
            match m.cls {
                MatClass::Sparse | MatClass::Rep => return None,
                MatClass::ImmutableSparse => Obj::Bool(true),
                _ => Obj::Bool(false),
            }
        }
        "is_zero" if m.cls.is_mutable() => Obj::Bool(false),
        "is_lower" => Obj::Bool(m.is_lower()),
        "is_upper" => Obj::Bool(m.is_upper()),
        "is_lower_hessenberg" => Obj::Bool(m.is_lower_hessenberg()),
        "is_upper_hessenberg" => Obj::Bool(m.is_upper_hessenberg()),
        "is_zero_matrix" => fuzzy(m.is_zero_matrix()),
        "is_Identity" => Obj::Bool(m.is_identity()),
        "is_hermitian" => fuzzy(m.is_hermitian()),
        "is_echelon" => Obj::Bool(m.is_echelon()),
        "is_weakly_diagonally_dominant" => fuzzy(m.is_diagonally_dominant(false)),
        "is_strongly_diagonally_dominant" => fuzzy(m.is_diagonally_dominant(true)),
        "free_symbols" => Obj::set(m.free_symbols().into_iter().map(Obj::Expr).collect()),
        "args" if !m.cls.is_mutable() => {
            Obj::tuple(m.to_expr().args().iter().cloned().map(Obj::Expr).collect())
        }
        "RL" if m.cls.is_sparse() => row_list(m),
        "CL" if m.cls.is_sparse() => col_list(m),
        "one" => Obj::Expr(s::one()),
        "zero" => Obj::Expr(s::zero()),
        _ => return super::mateig::attribute(m, name),
    })
}

fn triples(v: Vec<(usize, usize, Expr)>) -> Obj {
    Obj::list(
        v.into_iter()
            .map(|(i, j, e)| Obj::tuple(vec![int(i), int(j), Obj::Expr(e)]))
            .collect(),
    )
}

fn row_list(m: &Mat) -> Obj {
    triples(m.row_list())
}

fn col_list(m: &Mat) -> Obj {
    let mut v = m.row_list();
    v.in_order_by_key(|(i, j, _)| (*j, *i));
    triples(v)
}

// ---------------------------------------------------------------------------
// methods

/// `lambda x: x.name(*args)` on every entry.
const ELEMENTWISE: [&str; 14] = [
    "subs",
    "xreplace",
    "expand",
    "evalf",
    "n",
    "doit",
    "replace",
    "simplify",
    "limit",
    "integrate",
    "refine",
    "rewrite",
    "round",
    "together",
];

static METHODS: [&str; 121] = [
    "LDLdecomposition",
    "LDLsolve",
    "LUdecomposition",
    "LUdecompositionFF",
    "LUdecomposition_Simple",
    "LUsolve",
    "QRdecomposition",
    "QRsolve",
    "add",
    "adjoint",
    "adjugate",
    "applyfunc",
    "as_explicit",
    "as_immutable",
    "as_mutable",
    "as_real_imag",
    "atoms",
    "berkowitz",
    "berkowitz_det",
    "berkowitz_minors",
    "cholesky",
    "cholesky_solve",
    "cofactor",
    "cofactorMatrix",
    "cofactor_matrix",
    "col",
    "col_del",
    "col_insert",
    "col_join",
    "col_list",
    "col_swap",
    "columnspace",
    "conjugate",
    "connected_components",
    "copy",
    "copyin_list",
    "copyin_matrix",
    "cramer_solve",
    "cross",
    "det",
    "det_LU_decomposition",
    "det_bareis",
    "diag",
    "diagonal",
    "diagonal_solve",
    "diff",
    "dot",
    "echelon_form",
    "elementary_col_op",
    "elementary_row_op",
    "equals",
    "extract",
    "eye",
    "fill",
    "flat",
    "from_dok",
    "gauss_jordan_solve",
    "get_diag_blocks",
    "has",
    "hat",
    "hstack",
    "inv",
    "inverse",
    "inverse_ADJ",
    "inverse_BLOCK",
    "inverse_CH",
    "inverse_GE",
    "inverse_LDL",
    "inverse_LU",
    "inverse_QR",
    "irregular",
    "key2ij",
    "is_anti_symmetric",
    "is_diagonal",
    "is_symbolic",
    "is_symmetric",
    "jacobian",
    "jordan_block",
    "jordan_cell",
    "liupc",
    "lower_triangular",
    "lower_triangular_solve",
    "minor",
    "minorEntry",
    "minorMatrix",
    "minor_submatrix",
    "multiply",
    "multiply_elementwise",
    "nnz",
    "norm",
    "normalized",
    "nullspace",
    "ones",
    "orthogonalize",
    "per",
    "permute",
    "permuteBkwd",
    "permuteFwd",
    "permute_cols",
    "permute_rows",
    "pinv",
    "pinv_solve",
    "pow",
    "project",
    "rank",
    "rank_decomposition",
    "reshape",
    "rot90",
    "row",
    "row_add",
    "row_del",
    "row_insert",
    "row_join",
    "row_list",
    "row_mult",
    "row_structure_symbolic_cholesky",
    "row_swap",
    "rowspace",
    "rref",
    "rref_rhs",
    "scalar_multiply",
];

/// More methods (the array above got long).
const MORE: [&str; 25] = [
    "print_nonzero",
    "solve",
    "solve_least_squares",
    "strongly_connected_components",
    "todod",
    "todok",
    "tolist",
    "trace",
    "transpose",
    "upper_hessenberg_decomposition",
    "upper_triangular",
    "upper_triangular_solve",
    "values",
    "vec",
    "vech",
    "vee",
    "vstack",
    "wilkinson",
    "zeros",
    "iter_values",
    "iter_items",
    "rmultiply",
    "row_op",
    "col_op",
    "zip_row_op",
];

/// `M.name(...)` or `cls.name(...)`.
pub(super) fn method(o: &Obj, name: &str, args: Vec<Obj>, kwargs: Vec<(String, Obj)>) -> Obj {
    let args = Args {
        name: name.to_string(),
        pos: args,
        kw: kwargs,
    };
    if let Obj::Entry(e) = o {
        // (a base class: what the arguments are says the rest)
        let cls = matrix_class(e.target)
            .or_else(|| args.pos.first().and_then(matrix).map(|m| m.cls))
            .unwrap_or(MatClass::Dense);
        return class_method(cls, name, args).unwrap_or_else(|mut args| {
            // `Matrix.solve(A, b)` is `A.solve(b)`
            if !args.pos.first().is_some_and(is_matrix) {
                not_ported(format!("{}.{name}", cls.name()));
            }
            let m = args.pos.remove(0);
            method(&m, name, args.pos, args.kw)
        });
    }
    let m = matrix(o).expect("a matrix");
    if is_missing(m.cls, name) {
        check_attribute(o, name);
    }
    let mut args = match class_method(m.cls, name, args) {
        Ok(v) => return v,
        Err(args) => args,
    };
    if name == "to_DM" {
        let domain = given(args.take("domain")).or_else(|| args.pos.pop());
        return domainmatrix::to_dm_call(&m, domain, args);
    }
    if ELEMENTWISE.contains(&name) {
        return elementwise(o, &m, name, args);
    }
    if more::has_method(name) {
        return more::method(o, &m, name, args);
    }
    if name == "print_nonzero" || !METHODS.contains(&name) && !MORE.contains(&name) {
        if super::mateig::is_method(name) {
            return super::mateig::method(&m, name, args);
        }
        match name {
            "print_nonzero" => {
                let [symb] = args.bind(["symb"], 0);
                let mark = symb.map_or("X".to_string(), |s| super::pyrun::text(&s, "str"));
                let cell = |i, j| match eval::py_eq(
                    &Obj::Expr(m.get(i, j).clone()),
                    &Obj::Int(0.into()),
                ) {
                    true => " ",
                    false => mark.as_str(),
                };
                let rows: Vec<String> = (0..m.rows())
                    .map(|i| {
                        format!(
                            "[{}]",
                            (0..m.cols()).map(|j| cell(i, j)).collect::<String>()
                        )
                    })
                    .collect();
                super::pyrun::print(&(rows.join("\n") + "\n"));
                return Obj::None;
            }
            "dual" => {
                let _: [Option<Obj>; 0] = args.bind([], 0);
                return wrap(super::matrix_tools::dual(&m));
            }
            _ => {}
        }
        check_attribute(o, name);
        not_ported(format!("the method {name} of a matrix"));
    }
    call_method(o, &m, name, args)
}

fn elementwise(o: &Obj, m: &Mat, name: &str, args: Args) -> Obj {
    if name == "simplify" && !args.pos.is_empty() {
        type_error("MatrixBase.simplify() takes 1 positional argument");
    }
    if name == "round" {
        // Expr.round of the matrix itself
        type_error("Cannot round symbolic expression");
    }
    if name == "simplify" && m.cls == MatClass::Dense {
        // in place, on the nonzero entries
        let Obj::Matrix(rc) = o else {
            unreachable!("mutable")
        };
        let mut args = args;
        let opts = super::routes_simp::simplify_options(&mut args);
        let [] = args.bind([], 0);
        for ((i, j), e) in m.todok() {
            rc.borrow_mut()
                .set(i, j, crate::simplify::simplify_with(&e, &opts));
        }
        return Obj::None;
    }
    if name == "replace" {
        let mut given = args.kw.iter().filter(|(k, _)| k == "map").map(|(_, v)| v);
        if given.next().or(args.pos.get(2)).is_some_and(Obj::truthy) {
            return replace_with_map(m, &args);
        }
    } else if args.pos.len() > 2 {
        not_ported(format!(
            "the method {name} of a matrix with these arguments"
        ));
    }
    let mut args = args;
    if let ("subs", [o @ (Obj::Iter(_) | Obj::PyRange(..))]) = (name, args.pos.as_slice()) {
        // (the entries would share a generator)
        args.pos = vec![Obj::list(super::dispatch::iterate(o))];
    }
    if let ("xreplace", [Obj::Dict(rule)]) = (name, args.pos.as_slice()) {
        // the ints of Python equal the Integers, and the new matrix
        // sympifies its entries
        let item = |o: &Obj| match o {
            Obj::Int(_) => Obj::Expr(sympify_expr(o)),
            o => o.clone(),
        };
        let rule = rule
            .borrow()
            .iter()
            .map(|(k, v)| (item(k), item(v)))
            .collect();
        args.pos = vec![Obj::Dict(Rc::new(RefCell::new(rule)))];
    }
    wrap(m.applyfunc(&mut |e| {
        let args = Args {
            name: name.to_string(),
            pos: args.pos.clone(),
            kw: args.kw.clone(),
        };
        let v = calls::call_method(&Obj::Expr(e.clone()), name, args);
        match v {
            Obj::Expr(e) => e,
            o => sympify_expr(&o),
        }
    }))
}

/// `M.replace(F, G, map=True)`: the matrix and all replacements.
fn replace_with_map(m: &Mat, args: &Args) -> Obj {
    let mut all: Vec<(Obj, Obj)> = Vec::new();
    let new = m.applyfunc(&mut |e| {
        let args = Args {
            name: "replace".to_string(),
            pos: args.pos.clone(),
            kw: args.kw.clone(),
        };
        let v = calls::call_method(&Obj::Expr(e.clone()), "replace", args);
        let Obj::Tuple(t) = &v else {
            unreachable!("replace(map=True) gives a pair")
        };
        let Obj::Dict(d) = &t[1] else {
            unreachable!("replace(map=True) gives a dict")
        };
        for (k, v) in d.borrow().iter() {
            match all.iter_mut().find(|(old, _)| py_eq(old, k)) {
                Some((_, old)) => *old = v.clone(),
                None => all.push((k.clone(), v.clone())),
            }
        }
        sympify_expr(&t[0])
    });
    Obj::tuple(vec![
        wrap(new),
        Obj::Dict(Rc::new(RefCell::new(all.into()))),
    ])
}

/// `_normalize_op_args` and the operation.
fn elementary_op(m: &Mat, by_row: bool, mut args: Args) -> Obj {
    let names = if by_row {
        ["op", "row", "k", "row1", "row2"]
    } else {
        ["op", "col", "k", "col1", "col2"]
    };
    let [op, n, k, n1, n2] = args.bind(names, 0);
    let op = method_name(op, "n->kn");
    let bad = |what: &str| -> ! { raise(ErrorKind::ValueError, what) };
    let size = if by_row { m.rows() } else { m.cols() };
    let place = |o: &Obj| -> usize {
        match index(o).and_then(|i| i.as_i64()) {
            Some(i) if (0..size as i64).contains(&i) => i as usize,
            Some(_) => bad("This matrix does not have that row or column"),
            None => not_ported("an elementary operation on this row"),
        }
    };
    let (n, k, n1, n2) = (given(n), given(k), given(n1), given(n2));
    wrap(match op.as_str() {
        "n->kn" => match (n.or(n1), k) {
            (Some(n), Some(k)) => m.op_scale(by_row, place(&n), &sympify_expr(&k)),
            _ => bad("you must provide the row and `k`"),
        },
        "n<->m" => {
            let distinct = |v: Vec<Option<Obj>>| {
                let mut out: Vec<Obj> = Vec::new();
                for o in v.into_iter().flatten() {
                    if !out.iter().any(|x| py_eq(x, &o)) {
                        out.push(o);
                    }
                }
                out
            };
            let mut v = distinct(vec![n.clone(), k, n1.clone(), n2.clone()]);
            if v.len() > 2 {
                v = distinct(vec![n, n1, n2]);
            }
            let [a, b] = v.as_slice() else {
                bad("you must provide two rows or columns")
            };
            m.op_swap(by_row, place(a), place(b))
        }
        "n->n+km" => {
            let a = n.or(n1.clone());
            let b = n2.or(n1);
            let (Some(a), Some(b), Some(k)) = (a, b, k) else {
                bad("you must provide the rows and `k`")
            };
            if py_eq(&a, &b) {
                bad("the rows must be different");
            }
            m.op_add(by_row, place(&a), &sympify_expr(&k), place(&b))
        }
        _ => bad("Unknown operation"),
    })
}

/// `self.permute(perm, orientation, direction)`.
fn permute(m: &Mat, perm: &Obj, by_row: bool, forward: bool) -> Obj {
    let array = match perm {
        Obj::Expr(e) => e.permutation(),
        _ => None,
    };
    let ints = |a: &[usize]| a.iter().map(|&i| Obj::Int((i as i64).into())).collect();
    let Some(perm) = array.map(ints).or_else(|| sequence(perm)) else {
        raise(ErrorKind::ValueError, "perm must be a list");
    };
    let size = if by_row { m.rows() } else { m.cols() };
    let mut cycles: Option<Vec<Vec<usize>>> = None;
    let at = |o: &Obj| match index(o).and_then(|i| i.as_usize()) {
        Some(i) if i <= size => i,
        _ => raise(ErrorKind::IndexError, "`swap` indices out of range."),
    };
    if perm.first().is_some_and(|p| sequence(p).is_some()) {
        cycles = Some(
            perm.iter()
                .map(|c| {
                    sequence(c)
                        .unwrap_or_else(|| not_ported("permute with this list"))
                        .iter()
                        .map(at)
                        .collect()
                })
                .collect(),
        );
    }
    let mapping: Vec<usize> = if let Some(mut cycles) = cycles {
        let repeats = |c: &Vec<usize>| c.iter().enumerate().any(|(i, x)| c[..i].contains(x));
        if cycles.iter().any(repeats) {
            raise(
                ErrorKind::ValueError,
                "All elements must be unique in a cycle.",
            );
        }
        if forward {
            cycles.reverse();
        }
        (0..size)
            .map(|i| {
                cycles
                    .iter()
                    .fold(i, |i, c| match c.iter().position(|x| *x == i) {
                        Some(at) => c[(at + 1) % c.len()],
                        None => i,
                    })
            })
            .collect()
    } else {
        let mut v: Vec<usize> = perm.iter().map(at).collect();
        let mut sorted = v.clone();
        sorted.sort_unstable();
        if sorted.iter().enumerate().any(|(i, x)| i != *x) {
            raise(
                ErrorKind::ValueError,
                "Integers 0 through n must be present.",
            );
        }
        v.extend(v.len()..size);
        v.truncate(size);
        v
    };
    if mapping.iter().any(|i| *i >= size) {
        raise(ErrorKind::IndexError, "Index out of range");
    }
    let (rows, cols) = m.shape();
    wrap(if by_row {
        m.like(rows, cols, |i, j| m.get(mapping[i], j))
    } else {
        m.like(rows, cols, |i, j| m.get(i, mapping[j]))
    })
}

fn call_method(o: &Obj, m: &Mat, name: &str, mut args: Args) -> Obj {
    fn none(args: &mut Args) {
        args.bind::<0>([], 0);
    }
    // f(other) for a matrix
    let other = |args: &mut Args, key: &str| {
        let [b] = args.bind([key], 1);
        mat_arg(&required(b), name)
    };
    let pair = |(a, b): (Mat, Mat)| Obj::tuple(vec![wrap(a), wrap(b)]);
    let mutable = || match o {
        Obj::Matrix(rc) => rc,
        _ => raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute '{name}'", m.cls.name()),
        ),
    };
    // simplify=, iszerofunc=
    let plain = |v: Option<Obj>| match given(v) {
        None | Some(Obj::Bool(_)) => {}
        Some(_) => not_ported(format!("{name} with a function")),
    };
    let expr = Obj::Expr;
    let solver = |args: &mut Args, f: &dyn Fn(&Mat) -> Mat| {
        let [b] = args.bind(["rhs"], 1);
        wrap(f(&mat_arg(&required(b), name)))
    };
    match name {
        // ----- shapes and parts
        "tolist" => {
            none(&mut args);
            Obj::list(
                m.tolist()
                    .into_iter()
                    .map(|r| Obj::list(r.into_iter().map(expr).collect()))
                    .collect(),
            )
        }
        "flat" => {
            none(&mut args);
            Obj::list(m.flat().into_iter().map(expr).collect())
        }
        "values" | "iter_values" => {
            none(&mut args);
            Obj::list(m.values().into_iter().map(expr).collect())
        }
        "todok" | "iter_items" => {
            none(&mut args);
            let items = m
                .todok()
                .into_iter()
                .map(|((i, j), e)| (Obj::tuple(vec![int(i), int(j)]), expr(e)));
            if name == "todok" {
                Obj::Dict(Rc::new(RefCell::new(items.collect())))
            } else {
                Obj::list(items.map(|(k, v)| Obj::tuple(vec![k, v])).collect())
            }
        }
        "todod" => {
            none(&mut args);
            let mut rows: Vec<(Obj, Obj)> = Vec::new();
            for (i, r) in m.tolist().into_iter().enumerate() {
                let r: Vec<(Obj, Obj)> = r
                    .into_iter()
                    .enumerate()
                    .filter(|(_, e)| sdm::nonzero(e))
                    .map(|(j, e)| (int(j), expr(e)))
                    .collect();
                if !r.is_empty() {
                    rows.push((int(i), Obj::Dict(Rc::new(RefCell::new(r.into())))));
                }
            }
            Obj::Dict(Rc::new(RefCell::new(rows.into())))
        }
        "copy" => {
            none(&mut args);
            wrap(m.clone())
        }
        "key2ij" => {
            let [key] = args.bind(["key"], 1);
            let key = required(key);
            let (rows, cols) = m.shape();
            match (sequence(&key), &key) {
                (Some(k), _) => {
                    let Ok([i, j]) = <[Obj; 2]>::try_from(k) else {
                        type_error("key must be a sequence of length 2");
                    };
                    let at = |o: Obj, n: usize| match o {
                        Obj::Slice(_) => o,
                        o => int(a2idx(&o, n)),
                    };
                    Obj::list(vec![at(i, rows), at(j, cols)])
                }
                (None, Obj::Slice(sl)) => {
                    let (a, b, _) = slice_indices(sl, rows * cols);
                    Obj::tuple([a, b].map(|i| Obj::Int(Int::from(i))).to_vec())
                }
                _ => {
                    let n = a2idx(&key, rows * cols);
                    Obj::tuple(vec![int(n / cols), int(n % cols)])
                }
            }
        }
        "as_immutable" => {
            none(&mut args);
            wrap(m.as_immutable())
        }
        "as_mutable" => {
            none(&mut args);
            wrap(m.as_mutable())
        }
        "as_explicit" => {
            none(&mut args);
            if m.cls.is_mutable() {
                mutable();
                raise(ErrorKind::AttributeError, "as_explicit");
            }
            // MatrixExpr.as_explicit: an ImmutableDenseMatrix
            wrap(m.convert(MatClass::ImmutableDense))
        }
        "transpose" => {
            none(&mut args);
            wrap(m.transpose())
        }
        "adjoint" => {
            none(&mut args);
            wrap(m.adjoint())
        }
        "conjugate" => {
            none(&mut args);
            wrap(m.conjugate())
        }
        "reshape" => {
            let [r, c] = args.bind(["rows", "cols"], 2);
            // (the size of the result keeps the Integer)
            let integer_size = matches!(c, Some(Obj::Expr(_)));
            let (r, c) = (whole(&required(r)), whole(&required(c)));
            if r * c != m.len() as i64 {
                raise(
                    ErrorKind::ValueError,
                    format!("Invalid reshape parameters {r} {c}"),
                );
            }
            if r < 0 || c < 0 {
                not_ported("reshape to a negative size");
            }
            let mut made = m.reshape(r as usize, c as usize);
            made.integer_size = integer_size;
            wrap(made)
        }
        "row" | "col" => {
            let [i] = args.bind([if name == "row" { "i" } else { "j" }], 1);
            let all = Obj::Slice(Rc::new((Obj::None, Obj::None, Obj::None)));
            let i = required(i);
            let key = if name == "row" {
                vec![i, all]
            } else {
                vec![all, i]
            };
            subscript(o, &Obj::tuple(key))
        }
        "extract" => {
            let [r, c] = args.bind(["rowsList", "colsList"], 2);
            let [r, c] = [r, c].map(|v| {
                sequence(&required(v))
                    .unwrap_or_else(|| type_error("rowsList and colsList must be iterable"))
            });
            wrap(m.extract(&places(&r, m.rows()), &places(&c, m.cols())))
        }
        "row_join" | "col_join" => {
            let b = other(&mut args, "other");
            wrap(if name == "row_join" {
                m.row_join(&b)
            } else {
                m.col_join(&b)
            })
        }
        "row_del" | "col_del" => {
            let [i] = args.bind([&name[..3]], 1);
            let i = required(i);
            if matches!((&i, o), (Obj::Bool(_), Obj::Expr(_))) {
                type_error("'<' not supported between instances of 'Zero' and 'bool'");
            }
            let i = whole(&i);
            let new = if name == "row_del" {
                m.row_del(i)
            } else {
                m.col_del(i)
            };
            match o {
                Obj::Matrix(rc) => {
                    *rc.borrow_mut() = new;
                    Obj::None
                }
                _ => wrap(new),
            }
        }
        "row_insert" | "col_insert" => {
            let [pos, b] = args.bind(["pos", "other"], 2);
            let b = mat_arg(&required(b), name);
            if m.is_empty() {
                return wrap(m.new_from(&b));
            }
            let pos = as_int(&required(pos));
            wrap(if name == "row_insert" {
                m.row_insert(pos, &b)
            } else {
                m.col_insert(pos, &b)
            })
        }
        "diagonal" => {
            let [k] = args.bind(["k"], 0);
            wrap(m.diagonal(k.map_or(0, |k| as_int(&k))))
        }
        "get_diag_blocks" => {
            none(&mut args);
            mats(m.get_diag_blocks())
        }
        "upper_triangular" | "lower_triangular" => {
            let [k] = args.bind(["k"], 0);
            let k = k.map_or(0, |k| whole(&k));
            wrap(if name == "upper_triangular" {
                m.upper_triangular(k)
            } else {
                m.lower_triangular(k)
            })
        }
        "rot90" => {
            let [k] = args.bind(["k"], 0);
            match k {
                // (no remainder modulo 4 is one of 0, 1, 2 and 3)
                Some(Obj::Expr(e))
                    if !e.is_number() && !e.is_a(crate::generated::Tag::MatrixExpr) =>
                {
                    Obj::None
                }
                Some(Obj::Matrix(_)) => Obj::None,
                k => wrap(m.rot90(k.map_or(1, |k| whole(&k)))),
            }
        }
        "vec" => {
            none(&mut args);
            wrap(m.vec())
        }
        "vech" => {
            let [diagonal, check] = args.bind(["diagonal", "check_symmetry"], 0);
            if !m.is_square() {
                raise(ErrorKind::NonSquareMatrixError, "");
            }
            if check.is_none_or(|v| v.truthy()) && !m.is_symmetric(true) {
                raise(ErrorKind::ValueError, "The matrix is not symmetric.");
            }
            wrap(m.vech(diagonal.is_none_or(|v| v.truthy())))
        }
        "hat" => {
            none(&mut args);
            wrap(m.hat())
        }
        "vee" => {
            none(&mut args);
            wrap(m.vee())
        }
        "permute" | "permute_rows" | "permute_cols" | "permuteFwd" | "permuteBkwd" => {
            let text = |o: Option<Obj>, default: &str| match o {
                None => default.to_string(),
                Some(Obj::Str(t)) => t.to_string(),
                Some(_) => type_error("an invalid kwarg"),
            };
            let (perm, orientation, direction) = match name {
                "permute" => {
                    let [p, o, d] = args.bind(["perm", "orientation", "direction"], 1);
                    (p, text(o, "rows"), text(d, "forward"))
                }
                "permute_rows" | "permute_cols" => {
                    let [p, d] = args.bind(["swaps", "direction"], 1);
                    (p, name[8..].to_string(), text(d, "forward"))
                }
                _ => {
                    let [p] = args.bind(["perm"], 1);
                    let d = if name == "permuteFwd" {
                        "forward"
                    } else {
                        "backward"
                    };
                    (p, "rows".to_string(), d.to_string())
                }
            };
            let forward = match direction.as_str() {
                "forward" | "forwards" => true,
                "backward" | "backwards" => false,
                _ => type_error("direction is an invalid kwarg."),
            };
            let by_row = match orientation.as_str() {
                "rows" => true,
                "cols" | "columns" => false,
                _ => type_error("orientation is an invalid kwarg."),
            };
            permute(m, &required(perm), by_row, forward)
        }
        "elementary_row_op" => elementary_op(m, true, args),
        "elementary_col_op" => elementary_op(m, false, args),
        // ----- in place
        "row_swap" | "col_swap" => {
            let [i, j] = args.bind(["i", "j"], 2);
            let n = if name == "row_swap" {
                m.rows()
            } else {
                m.cols()
            };
            if m.rows() == 0 || m.cols() == 0 {
                return Obj::None;
            }
            let (i, j) = (a2idx(&required(i), n), a2idx(&required(j), n));
            let mut m = mutable().borrow_mut();
            if name == "row_swap" {
                m.row_swap(i, j);
            } else {
                m.col_swap(i, j);
            }
            Obj::None
        }
        "row_op" | "col_op" => {
            let [i, f] = args.bind(["i", "f"], 2);
            let by_row = name == "row_op";
            let (lines, n) = match by_row {
                true => (m.rows(), m.cols()),
                false => (m.cols(), m.rows()),
            };
            let (i, f) = (required(i), required(f));
            if matches!(&i, Obj::Expr(e) if !e.is_number()) && !f.callable() {
                // (self[i, j] is a MatrixElement)
                type_error(format!("'{}' object is not callable", type_name(&f)));
            }
            if n == 0 {
                return Obj::None; // (no entry is asked for)
            }
            let i = a2idx(&i, lines);
            for k in 0..n {
                let (r, c) = if by_row { (i, k) } else { (k, i) };
                let old = Obj::Expr(mutable().borrow().get(r, c));
                let v = eval::call(&f, vec![old, Obj::Int(k.into())], vec![]);
                set_entry(o, r, c, &v);
            }
            Obj::None
        }
        "zip_row_op" => {
            let [i, k, f] = args.bind(["i", "k", "f"], 3);
            let n = m.rows();
            if m.cols() == 0 {
                return Obj::None;
            }
            let (i, k) = (a2idx(&required(i), n), a2idx(&required(k), n));
            let f = required(f);
            for j in 0..m.cols() {
                let at = |i| Obj::Expr(mutable().borrow().get(i, j));
                let v = eval::call(&f, vec![at(i), at(k)], vec![]);
                set_entry(o, i, j, &v);
            }
            Obj::None
        }
        "row_mult" => {
            let [i, factor] = args.bind(["i", "factor"], 2);
            if m.cols() == 0 {
                return Obj::None;
            }
            let (i, k) = (
                a2idx(&required(i), m.rows()),
                sympify_strict(&required(factor)),
            );
            let mut m = mutable().borrow_mut();
            for j in 0..m.cols() {
                let e = ops::mul(&m.get(i, j), &k);
                m.set(i, j, e);
            }
            Obj::None
        }
        "row_add" => {
            let [a, b, k] = args.bind(["s", "t", "k"], 3);
            if m.cols() == 0 {
                return Obj::None;
            }
            let (a, b) = (a2idx(&required(a), m.rows()), a2idx(&required(b), m.rows()));
            let k = sympify_strict(&required(k));
            let mut m = mutable().borrow_mut();
            for j in 0..m.cols() {
                let e = ops::add(&m.get(b, j), &ops::mul(&k, &m.get(a, j)));
                m.set(b, j, e);
            }
            Obj::None
        }
        "copyin_list" | "copyin_matrix" => {
            let [key, value] = args.bind(["key", "value"], 2);
            mutable();
            let (key, value) = (required(key), required(value));
            if name == "copyin_list" && sequence(&value).is_none() {
                type_error("`value` must be an ordered iterable");
            }
            let keys = sequence(&key).unwrap_or_default();
            if !keys.iter().any(|k| matches!(k, Obj::Slice(_))) {
                let [i, j] = keys.as_slice() else {
                    not_ported("copyin_matrix with such a key");
                };
                let one = |k: &Obj, n: usize| {
                    let i = a2idx(k, n) as i64;
                    (i, i + 1)
                };
                let (r, c) = (one(i, m.rows()), one(j, m.cols()));
                let m = match name {
                    "copyin_list" => new(MatClass::Dense, Args::new(vec![value], vec![])),
                    _ => value,
                };
                copyin(mutable(), r, c, &m);
                return Obj::None;
            }
            set_item(o, &key, &value);
            Obj::None
        }
        "fill" => {
            let [value] = args.bind(["value"], 1);
            let value = sympify_strict(&required(value));
            let mut m = mutable().borrow_mut();
            let (r, c) = m.shape();
            let new = Mat::from_fn(m.cls, r, c, |_, _| value.clone());
            *m = new;
            m.rep.convert_to(crate::matrices::Dom::EXRAW);
            Obj::None
        }
        // ----- questions
        "is_diagonal" => {
            none(&mut args);
            fuzzy(m.is_diagonal())
        }
        "is_symmetric" | "is_anti_symmetric" => {
            let [simplify] = args.bind(["simplify"], 0);
            let simplify = match simplify {
                None => true,
                Some(f @ (Obj::Entry(_) | Obj::Lambda(_))) => {
                    let f = more::simplify_function(Some(f));
                    return if name == "is_symmetric" {
                        Obj::Bool(m.is_symmetric_with(&f))
                    } else {
                        fuzzy(m.is_anti_symmetric_with(&f))
                    };
                }
                Some(v) => v.truthy(),
            };
            if name == "is_symmetric" {
                Obj::Bool(m.is_symmetric(simplify))
            } else {
                fuzzy(m.is_anti_symmetric(simplify))
            }
        }
        "is_symbolic" => {
            none(&mut args);
            Obj::Bool(m.has(&[crate::basic::Pattern::Tag(crate::generated::Tag::Symbol)]))
        }
        "has" => {
            args.no_more_keywords();
            if args.pos.iter().any(|d| matches!(d, Obj::Str(_))) {
                not_ported("Matrix.has of a str (SymPy takes it for no symbol)");
            }
            let p: Vec<_> = args.pos.iter().map(super::routes::pattern).collect();
            Obj::Bool(m.has(&p))
        }
        "atoms" => {
            args.no_more_keywords();
            let p: Vec<_> = args
                .pos
                .iter()
                .map(|o| match o {
                    Obj::Entry(e) if e.kind == NsKind::Type => super::routes::pattern(o),
                    Obj::Expr(e) => crate::basic::Pattern::Class(e.cls()),
                    _ => not_ported("atoms with this type"),
                })
                .collect();
            Obj::set(m.atoms(&p).into_iter().map(expr).collect())
        }
        "nnz" => {
            none(&mut args);
            if !m.cls.is_sparse() {
                raise(ErrorKind::AttributeError, "nnz");
            }
            int(m.rep.nnz())
        }
        "row_list" | "col_list" => {
            none(&mut args);
            if !m.cls.is_sparse() {
                raise(ErrorKind::AttributeError, name);
            }
            if name == "row_list" {
                row_list(m)
            } else {
                col_list(m)
            }
        }
        "equals" => {
            let [b, failing] = args.bind(["other", "failing_expression"], 1);
            plain(failing);
            let b = required(b);
            let (rows, cols) = m.shape();
            let int = |i: usize| Expr::integer(i as i64);
            let get: Box<dyn Fn(usize, usize) -> Expr> = match (matrix(&b), &b) {
                (Some(b), _) if b.shape() == m.shape() => Box::new(move |i, j| b.get(i, j)),
                (None, Obj::Expr(b))
                    if operators::is_symbolic(b) && mex::shape(b) == (int(rows), int(cols)) =>
                {
                    Box::new(move |i, j| mex::getitem(b, &int(i), &int(j)))
                }
                _ => return Obj::Bool(false),
            };
            let mut rv = Some(true);
            for (n, x) in m.flat().iter().enumerate() {
                let ans = simp::equals(x, &get(n / cols, n % cols));
                if ans == Some(false) {
                    return Obj::Bool(false);
                }
                if ans.is_none() {
                    rv = None;
                }
            }
            fuzzy(rv)
        }
        "norm" => {
            let [ord] = args.bind(["ord"], 0);
            let e;
            let ord = match given(ord) {
                None => Ord::None,
                Some(Obj::Str(t)) => return expr(m.norm(Ord::Str(&t))),
                Some(o) => {
                    // (`list(self.values()) or [0]`: a power of two Python ints)
                    let vector = m.rows() == 1 || m.cols() == 1;
                    if let Obj::Int(n) = &o
                        && *n < Int::from(0)
                        && vector
                        && m.values().is_empty()
                    {
                        raise(
                            ErrorKind::ZeroDivisionError,
                            "0.0 cannot be raised to a negative power",
                        );
                    }
                    e = sympify_expr(&o);
                    Ord::Expr(&e)
                }
            };
            expr(m.norm(ord))
        }
        "normalized" => {
            let [z] = args.bind(["iszerofunc"], 0);
            wrap(m.normalized(&more::iszero(z)))
        }
        "connected_components" => {
            none(&mut args);
            nested(m.connected_components())
        }
        "strongly_connected_components" => {
            none(&mut args);
            nested(m.strongly_connected_components())
        }
        "liupc" => {
            none(&mut args);
            let (r, parent) = m.liupc();
            Obj::tuple(vec![nested(r), Obj::list(ints(&parent))])
        }
        "row_structure_symbolic_cholesky" => {
            none(&mut args);
            nested(m.row_structure_symbolic_cholesky())
        }
        // ----- arithmetic
        "add" => {
            let [b] = args.bind(["b"], 1);
            binop(Kind::Add, o, &required(b))
        }
        "multiply" | "rmultiply" => {
            let [b, dps] = args.bind(["other", "dotprodsimp"], 1);
            let b = required(b);
            // (a scalar that no entry can be multiplied by)
            if matches!(&b, Obj::Expr(e) if e.is_a(Tag::Boolean)) {
                return super::protocol::not_implemented();
            }
            let r = if name == "multiply" {
                multiply(m, &b)
            } else if let Some(b) = matrix(&b) {
                m.rmatmul(&b)
            } else {
                m.scalar_rmul(&sympify_expr(&b))
            };
            wrap(
                if given(dps).is_some_and(|v| v.truthy())
                    && is_matrix(&b)
                    && !simp::intermediate(false)
                {
                    let flat = r.flat().iter().map(simp::dotprodsimp).collect();
                    Mat::new(r.cls, r.rows(), r.cols(), flat)
                } else {
                    r
                },
            )
        }
        "scalar_multiply" => {
            let [k] = args.bind(["scalar"], 1);
            binop(Kind::Mult, &required(k), o)
        }
        "multiply_elementwise" => wrap(m.multiply_elementwise(&other(&mut args, "other"))),
        "pow" => {
            let [e, method] = args.bind(["exp", "method"], 1);
            let method = given(method).map(|x| method_name(Some(x), ""));
            result(m.pow_or_expr(&sympify_expr(&required(e)), method.as_deref()))
        }
        "dot" => {
            let [b, hermitian, convention] =
                args.bind(["b", "hermitian", "conjugate_convention"], 1);
            let b = required(b);
            let b = match matrix(&b) {
                Some(b) => b,
                None => {
                    let Some(v) = sequence(&b) else {
                        type_error("`b` must be an ordered iterable or Matrix");
                    };
                    if v.len() != m.cols() && v.len() != m.rows() {
                        raise(
                            ErrorKind::ShapeError,
                            "Dimensions incorrect for dot product",
                        );
                    }
                    // (which forgets hermitian and conjugate_convention)
                    return expr(m.dot(&new_from(MatClass::Dense, &[b], true), None));
                }
            };
            let convention = given(convention).map(|c| method_name(Some(c), ""));
            let hermitian = match given(hermitian) {
                None => convention.is_some(),
                Some(v) => v.truthy(),
            };
            let left = if !hermitian {
                None
            } else {
                match convention.as_deref().unwrap_or("maths") {
                    "maths" | "left" | "math" => Some(true),
                    "physics" | "right" => Some(false),
                    _ => {
                        m.dot(&b, None); // the shapes are looked at first
                        raise(
                            ErrorKind::ValueError,
                            "Unknown conjugate_convention was entered.",
                        )
                    }
                }
            };
            expr(m.dot(&b, left))
        }
        "cross" => {
            let [b] = args.bind(["b"], 1);
            let b = required(b);
            if !is_matrix(&b) && !matches!(&b, Obj::Expr(e) if operators::is_symbolic(e)) {
                type_error("b must be a Matrix");
            }
            wrap(m.cross(&mat_arg(&b, name)))
        }
        "project" => {
            let [v] = args.bind(["v"], 1);
            let v = required(v);
            let b = mat_arg(&v, name);
            let k = ops::div(&m.dot(&b, None), &b.dot(&b, None));
            wrap(b.scalar_mul(&k))
        }
        "applyfunc" => {
            let [f] = args.bind(["f"], 1);
            let f = required(f);
            if !f.callable() {
                type_error("`f` must be callable.");
            }
            wrap(m.applyfunc(&mut |e| {
                sympify_expr(&eval::call(&f, vec![Obj::Expr(e.clone())], vec![]))
            }))
        }
        "as_real_imag" => {
            args.bind(["deep"], 0);
            args.bind::<0>([], 0);
            let part = |c| m.applyfunc(&mut |e| crate::functions::call(c, vec![e.clone()]));
            pair((part(C::Re), part(C::Im)))
        }
        "diff" if m.cls == MatClass::Rep => {
            super::eval::convert(o);
            unreachable!("it is no expression")
        }
        "diff" => {
            let evaluate = args.take("evaluate").is_none_or(|v| v.truthy());
            let is_list = |o: &Obj| matches!(o, Obj::List(_));
            if !evaluate || !args.kw.is_empty() || args.pos.iter().any(is_list) {
                return array_derivative(m, args, evaluate);
            }
            let mut vars: Vec<Expr> = args.pos.iter().map(sympify_expr).collect();
            if vars.is_empty() {
                // by its only free symbol
                vars = m.free_symbols();
                if vars.len() != 1 {
                    not_ported("diff of a matrix without variables");
                }
            }
            let simple = |e: &Expr| {
                e.is_Symbol()
                    || e.is_Integer()
                    || e.is_a(crate::generated::Tag::AppliedUndef)
                    || e.is_cls(C::Derivative)
                    || e.is_cls(C::Tuple) && e.args().len() == 2 && e.arg(0).is_Symbol()
            };
            if vars.iter().any(|v| v.as_mat().is_some()) {
                let d = crate::derivative::construct(
                    C::ArrayDerivative,
                    &m.to_expr(),
                    &vars,
                    crate::derivative::EVALUATED,
                );
                if !m.cls.is_mutable() {
                    return Obj::Expr(d);
                }
                return eval::call(&eval::getattr(&Obj::Expr(d), "as_mutable"), vec![], vec![]);
            }
            if !vars.iter().all(simple) {
                return array_derivative(m, args, evaluate);
            }
            wrap(m.applyfunc(&mut |e| crate::derivative::diff(e, &vars)))
        }
        "jacobian" => {
            let [x] = args.bind(["X"], 1);
            let x = required(x);
            let x = match matrix(&x) {
                Some(x) => x,
                None => new_from(m.cls, &[x], true),
            };
            wrap(m.jacobian(&x))
        }
        // ----- determinants
        "det" => {
            let [method, z] = args.bind(["method", "iszerofunc"], 0);
            let method = method_name(method, "bareiss");
            let z = given(z);
            if let Some(o) = &z
                && !matches!(o, Obj::Lambda(_))
                && !matches!(o, Obj::Entry(e) if e.kind == NsKind::Callable)
            {
                crate::matrices::determinant::det_method(&method.to_lowercase());
                raise(ErrorKind::ValueError, "Zero testing method unrecognized");
            }
            let z = more::given_zero_function(z);
            expr(m.det_with(&method, z.as_deref()))
        }
        "berkowitz_det" => {
            none(&mut args);
            expr(m.det("berkowitz"))
        }
        "det_LU_decomposition" => {
            none(&mut args);
            expr(m.det("lu"))
        }
        "det_bareis" => {
            none(&mut args);
            expr(m.det("bareiss"))
        }
        "adjugate" | "cofactor_matrix" | "cofactorMatrix" => {
            let [method] = args.bind(["method"], 0);
            let method = method_name(method, "berkowitz");
            wrap(if name == "adjugate" {
                m.adjugate(&method)
            } else {
                m.cofactor_matrix(&method)
            })
        }
        "cofactor" | "minor" | "minorEntry" => {
            let [i, j, method] = args.bind(["i", "j", "method"], 2);
            let method = method_name(method, "berkowitz");
            if !m.is_square() || name == "cofactor" && m.rows() < 1 {
                raise(ErrorKind::NonSquareMatrixError, "");
            }
            let (i, j) = (whole(&required(i)), whole(&required(j)));
            expr(if name == "cofactor" {
                m.cofactor(i, j, &method)
            } else {
                m.minor(i, j, &method)
            })
        }
        "minor_submatrix" | "minorMatrix" => {
            let [i, j] = args.bind(["i", "j"], 2);
            wrap(m.minor_submatrix(whole(&required(i)), whole(&required(j))))
        }
        "per" => {
            none(&mut args);
            expr(m.per())
        }
        "berkowitz" => {
            none(&mut args);
            Obj::tuple(
                m.berkowitz()
                    .into_iter()
                    .enumerate()
                    .map(|(i, v)| {
                        if i == 0 {
                            Obj::tuple(vec![int(1)])
                        } else {
                            Obj::tuple(v.into_iter().map(expr).collect())
                        }
                    })
                    .collect(),
            )
        }
        "berkowitz_minors" => {
            none(&mut args);
            let mut sign = s::one();
            let mut out = Vec::new();
            for p in m.berkowitz() {
                out.push(expr(ops::mul(&sign, p.last().expect("a coefficient"))));
                sign = ops::neg(&sign);
            }
            Obj::tuple(out)
        }
        "trace" => {
            none(&mut args);
            if m.is_empty() && m.is_square() {
                return int(0); // sum() of nothing
            }
            expr(m.trace())
        }
        // ----- row reduction
        "rref" => {
            let [z, simplify, pivots, last] =
                args.bind(["iszerofunc", "simplify", "pivots", "normalize_last"], 0);
            let last = last.is_none_or(|v| v.truthy());
            let (r, p) = m.rref(&more::iszero(z), &more::simplify_function(simplify), last);
            if pivots.is_none_or(|v| v.truthy()) {
                Obj::tuple(vec![wrap(r), Obj::tuple(ints(&p))])
            } else {
                wrap(r)
            }
        }
        "rref_rhs" => {
            let b = other(&mut args, "rhs");
            let n = m.rows();
            let eye = special::eye(m.cls, n, n);
            let all = Mat::hstack(m.cls, &[m.clone(), eye, b.clone()]);
            let (r, _) = all.rref(reductions::ISZERO, reductions::SIMPLIFY, true);
            if b.cols() == 0 {
                not_ported("rref_rhs without columns");
            }
            let (rows, cols) = r.shape();
            pair((
                r.block(0..rows, 0..m.cols()),
                r.block(0..rows, cols - b.cols()..cols),
            ))
        }
        "echelon_form" => {
            let [z, simplify, pivots] = args.bind(["iszerofunc", "simplify", "with_pivots"], 0);
            let (r, p) = m.echelon_form(&more::iszero(z), &more::simplify_function(simplify));
            if pivots.is_some_and(|v| v.truthy()) {
                Obj::tuple(vec![wrap(r), Obj::tuple(ints(&p))])
            } else {
                wrap(r)
            }
        }
        "rank" => {
            let [z, simplify] = args.bind(["iszerofunc", "simplify"], 0);
            let rank = if z.is_none() {
                m.rank_of_numbers()
            } else {
                None
            };
            int(rank
                .unwrap_or_else(|| m.rank(&more::iszero(z), &more::simplify_function(simplify))))
        }
        "columnspace" | "rowspace" => {
            let [simplify] = args.bind(["simplify"], 0);
            let f = more::simplify_function(simplify);
            mats(if name == "rowspace" {
                m.rowspace(&f)
            } else {
                m.columnspace(&f)
            })
        }
        "nullspace" => {
            let [simplify, z] = args.bind(["simplify", "iszerofunc"], 0);
            mats(m.nullspace(&more::iszero(z), &more::simplify_function(simplify)))
        }
        "rank_decomposition" => {
            let [z, simplify] = args.bind(["iszerofunc", "simplify"], 0);
            pair(m.rank_decomposition_with(&more::iszero(z), &more::simplify_function(simplify)))
        }
        // ----- inverses
        "cholesky"
        | "LDLdecomposition"
        | "lower_triangular_solve"
        | "upper_triangular_solve"
        | "cholesky_solve"
        | "LDLsolve"
        | "inverse_CH"
        | "inverse_LDL"
            if m.cls == MatClass::Rep =>
        {
            only_dense_or_sparse()
        }
        "QRdecomposition" | "QRsolve" | "inverse_QR" if m.cls == MatClass::Rep => {
            not_ported(format!("{name} of a MutableRepMatrix"))
        }
        "inv" => {
            let [method, z, blocks] = args.bind(["method", "iszerofunc", "try_block_diag"], 0);
            let method = given(method).map(|x| method_name(Some(x), ""));
            if m.cls == MatClass::Rep && matches!(method.as_deref(), Some("CH" | "LDL")) {
                only_dense_or_sparse();
            }
            let blocks = blocks.is_some_and(|v| v.truthy());
            wrap(match more::zero_function(z) {
                None => m.inv(method.as_deref(), blocks),
                Some(z) => m.inv_with(method.as_deref(), blocks, &z),
            })
        }
        "inverse" => {
            none(&mut args);
            if m.cls.is_mutable() {
                raise(ErrorKind::AttributeError, "inverse");
            }
            // MatrixExpr.inverse
            if !m.is_square() {
                raise(
                    ErrorKind::NonSquareMatrixError,
                    "Inverse of non-square matrix",
                );
            }
            wrap(m.eval_inverse())
        }
        "inverse_ADJ" | "inverse_BLOCK" | "inverse_CH" | "inverse_GE" | "inverse_LDL"
        | "inverse_LU" | "inverse_QR" => {
            let [z] = args.bind(["iszerofunc"], 0);
            let inverse = m.inv_with(Some(&name[8..]), false, &more::iszero(z));
            wrap(match name {
                // (what `QRsolve` gives, which `inv` converts)
                "inverse_QR" => inverse.as_immutable(),
                _ => inverse,
            })
        }
        "pinv" => {
            let [method] = args.bind(["method"], 0);
            wrap(m.pinv(&method_name(method, "RD")))
        }
        // ----- decompositions
        "LUdecomposition" | "LUdecomposition_Simple" => {
            let [z, simpfunc, rankcheck] = args.bind(["iszerofunc", "simpfunc", "rankcheck"], 0);
            let z = more::iszero(z);
            let f = more::optional_function(simpfunc);
            let check = rankcheck.is_some_and(|v| v.truthy());
            if name == "LUdecomposition" {
                let (l, u, p) = m.lu(&z, f.as_deref(), check);
                Obj::tuple(vec![wrap(l), wrap(u), swaps(p)])
            } else {
                let (lu, p) = m.lu_simple(&z, f.as_deref(), check);
                Obj::tuple(vec![wrap(lu), swaps(p)])
            }
        }
        "LUdecompositionFF" => {
            none(&mut args);
            Obj::tuple(m.lu_ff().into_iter().map(wrap).collect())
        }
        "QRdecomposition" => {
            none(&mut args);
            pair(m.qr(true))
        }
        "upper_hessenberg_decomposition" => {
            none(&mut args);
            pair(m.upper_hessenberg_decomposition())
        }
        "cholesky" | "LDLdecomposition" => {
            let [hermitian] = args.bind(["hermitian"], 0);
            let hermitian = hermitian.is_none_or(|v| v.truthy());
            if name == "cholesky" {
                wrap(m.cholesky(hermitian))
            } else {
                pair(m.ldl(hermitian))
            }
        }
        // ----- solvers
        "diagonal_solve" => solver(&mut args, &|b| m.diagonal_solve(b)),
        "lower_triangular_solve" => solver(&mut args, &|b| m.triangular_solve(b, true)),
        "upper_triangular_solve" => solver(&mut args, &|b| m.triangular_solve(b, false)),
        "cholesky_solve" => solver(&mut args, &|b| m.cholesky_solve(b)),
        "LDLsolve" => solver(&mut args, &|b| m.ldl_solve(b)),
        "LUsolve" => {
            let [b, z] = args.bind(["rhs", "iszerofunc"], 1);
            wrap(m.lu_solve_with(&mat_arg(&required(b), name), &more::iszero(z)))
        }
        "QRsolve" => wrap(m.qr_solve(&other(&mut args, "b"))),
        "gauss_jordan_solve" => {
            let [b, freevar] = args.bind(["B", "freevar"], 1);
            let (x, tau, free) = m.gauss_jordan_solve(&mat_arg(&required(b), name));
            let mut out = vec![wrap(x), wrap(tau)];
            if freevar.is_some_and(|v| v.truthy()) {
                out.push(Obj::list(ints(&free)));
            }
            Obj::tuple(out)
        }
        "pinv_solve" => {
            let [b, arbitrary] = args.bind(["B", "arbitrary_matrix"], 1);
            let b = mat_arg(&required(b), name);
            let a = match given(arbitrary) {
                Some(a) => mat_arg(&a, name),
                None => m.arbitrary_matrix(&b),
            };
            wrap(m.pinv_solve(&b, &a))
        }
        "cramer_solve" => {
            let [b, method] = args.bind(["rhs", "det_method"], 1);
            let b = mat_arg(&required(b), name);
            if let Some(f) = &method
                && f.callable()
            {
                let det = |m: Mat| sympify_expr(&eval::call(f, vec![wrap(m)], vec![]));
                return wrap(m.cramer_solve_with(&b, &det));
            }
            wrap(m.cramer_solve(&b, &method_name(method, "laplace")))
        }
        "solve" | "solve_least_squares" => {
            let [b, method] = args.bind(["rhs", "method"], 1);
            let b = mat_arg(&required(b), name);
            let method = method.map(|x| method_name(Some(x), ""));
            if name == "solve" {
                if m.cls.is_sparse() && !m.is_square() || method.is_some() || !m.cls.is_sparse() {
                    return wrap(m.solve(&b, method.as_deref()));
                }
                wrap(m.solve(&b, None))
            } else {
                wrap(m.solve_least_squares(&b, method.as_deref()))
            }
        }
        "jordan_cell" => {
            let [value, n] = args.bind(["eigenval", "n"], 2);
            args.kw = vec![
                ("size".to_string(), required(n)),
                ("eigenvalue".to_string(), required(value)),
            ];
            class_method(m.cls, "jordan_block", args)
                .unwrap_or_else(|_| unreachable!("a class method"))
        }
        _ => not_ported(format!("the method {name} of a matrix")),
    }
}

/// `m.multiply(b)`.
fn multiply(m: &Mat, b: &Obj) -> Mat {
    match b {
        b if is_matrix(b) => m.matmul(&matrix(b).expect("a matrix")),
        Obj::Expr(e) if operators::is_symbolic(e) => {
            not_ported("multiply with a matrix expression")
        }
        b => m.scalar_mul(&sympify_strict(b)),
    }
}

/// `M[i, j] = v`.
fn set_entry(m: &Obj, i: usize, j: usize, v: &Obj) {
    let at = Obj::tuple(vec![Obj::Int(i.into()), Obj::Int(j.into())]);
    set_item(m, &at, v);
}
