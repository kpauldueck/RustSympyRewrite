//! `sympy.tensor.array`: N-dimensional arrays and what one does with them.
//!
//! SymPy has four classes, dense or sparse and immutable or mutable. The
//! immutable ones are `Basic`: here they are [`Expr`] nodes with SymPy's
//! args, so they hash, compare and go into other expressions like any
//! other:
//!
//! - `ImmutableDenseNDimArray` (`Array`): `Tuple(items...)`, `Tuple(shape...)`
//! - `ImmutableSparseNDimArray`: `Dict({position: item})`, `Tuple(shape...)`,
//!   a position being that in the flat list of the items
//!
//! The mutable ones are Python objects, not SymPy's. They are the plain
//! Rust value [`NDimArray`], which can hold any of the four: it is what the
//! functions here work on, and `Obj::Array` shares one between Python
//! variables. Its items are Python objects, since `MutableDenseNDimArray([1])`
//! holds the `int` 1.
//!
//! From Rust, for the immutable arrays:
//!
//! ```
//! use rsympy_core::symbol::symbol;
//! use rsympy_core::tensor::array::{
//!     dense, derive_by_array, flat, getitem, shape, tensorcontraction, tensorproduct,
//! };
//! let (x, y) = (symbol("x"), symbol("y"));
//! let a = dense(vec![x.clone(), y.clone()], &[2]);
//! let p = tensorproduct(&[a.clone(), a.clone()]);
//! assert_eq!(p.to_string(), "[[x**2, x*y], [x*y, y**2]]");
//! assert_eq!(shape(&p), [2, 2]);
//! assert_eq!(getitem(&p, &[0, 1]).to_string(), "x*y");
//! assert_eq!(flat(&p).len(), 4);
//! assert_eq!(tensorcontraction(&p, &[&[0, 1]]).to_string(), "x**2 + y**2");
//! assert_eq!(derive_by_array(&p, &a).to_string(),
//!     "[[[2*x, y], [y, 0]], [[0, x], [x, 2*y]]]");
//! ```
//!
//! | module | SymPy |
//! |---|---|
//! | here | `ndim_array`, `dense_ndim_array`, `sparse_ndim_array` |
//! | [`arrayop`] | `arrayop`: products, contractions, derivatives by arrays |
//! | [`comprehension`] | `array_comprehension` |
//! | [`derivatives`] | `array_derivatives`: `ArrayDerivative` |
//! | [`expressions`] | `expressions`: arrays that are not written out |

pub mod arrayop;
pub mod comprehension;
pub mod derivatives;
pub mod expressions;
pub(crate) mod routes;

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;

use rsympy_num::Int;

use crate::construct::raw;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::parsing::ast::Kind;
use crate::parsing::dispatch::iterate;
use crate::parsing::eval::{
    self, index, py_eq, sympify_expr, sympify_strict, type_error, type_name,
};
use crate::parsing::pyobj::Obj;
use crate::relational;

/// One of the four classes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Class {
    pub sparse: bool,
    pub mutable: bool,
}

impl Class {
    pub const DENSE: Class = Class {
        sparse: false,
        mutable: false,
    };
    pub const SPARSE: Class = Class {
        sparse: true,
        mutable: false,
    };
    pub const MUTABLE_DENSE: Class = Class {
        sparse: false,
        mutable: true,
    };
    pub const MUTABLE_SPARSE: Class = Class {
        sparse: true,
        mutable: true,
    };

    /// `cls.__name__`.
    pub fn name(self) -> &'static str {
        match (self.sparse, self.mutable) {
            (false, false) => "ImmutableDenseNDimArray",
            (true, false) => "ImmutableSparseNDimArray",
            (false, true) => "MutableDenseNDimArray",
            (true, true) => "MutableSparseNDimArray",
        }
    }

    /// The class as an object, by its `module.qualname`.
    pub fn path(self) -> &'static str {
        match (self.sparse, self.mutable) {
            (false, false) => "sympy.tensor.array.dense_ndim_array.ImmutableDenseNDimArray",
            (true, false) => "sympy.tensor.array.sparse_ndim_array.ImmutableSparseNDimArray",
            (false, true) => "sympy.tensor.array.dense_ndim_array.MutableDenseNDimArray",
            (true, true) => "sympy.tensor.array.sparse_ndim_array.MutableSparseNDimArray",
        }
    }

    /// The SymPy class a call of `path` makes: `NDimArray(...)` and
    /// `DenseNDimArray(...)` make an `ImmutableDenseNDimArray`.
    pub fn made_by(path: &str) -> Option<Class> {
        Some(match path.strip_prefix("sympy.tensor.array.")? {
            "ndim_array.NDimArray"
            | "ndim_array.ImmutableNDimArray"
            | "mutable_ndim_array.MutableNDimArray"
            | "dense_ndim_array.DenseNDimArray"
            | "dense_ndim_array.ImmutableDenseNDimArray" => Class::DENSE,
            "sparse_ndim_array.SparseNDimArray" | "sparse_ndim_array.ImmutableSparseNDimArray" => {
                Class::SPARSE
            }
            "dense_ndim_array.MutableDenseNDimArray" => Class::MUTABLE_DENSE,
            "sparse_ndim_array.MutableSparseNDimArray" => Class::MUTABLE_SPARSE,
            _ => return None,
        })
    }

    /// `isinstance(array, path)` for an array of this class.
    pub fn is_a(self, path: &str) -> bool {
        let class = |of: &str, sparse: Option<bool>, mutable: Option<bool>| {
            path == of
                && sparse.is_none_or(|s| s == self.sparse)
                && mutable.is_none_or(|m| m == self.mutable)
        };
        path == self.path()
            || class("sympy.tensor.array.ndim_array.NDimArray", None, None)
            || class(
                "sympy.tensor.array.ndim_array.ImmutableNDimArray",
                None,
                Some(false),
            )
            || class(
                "sympy.tensor.array.mutable_ndim_array.MutableNDimArray",
                None,
                Some(true),
            )
            || class(
                "sympy.tensor.array.dense_ndim_array.DenseNDimArray",
                Some(false),
                None,
            )
            || class(
                "sympy.tensor.array.sparse_ndim_array.SparseNDimArray",
                Some(true),
                None,
            )
            || class("sympy.core.basic.Basic", None, Some(false))
            || path == "sympy.core._print_helpers.Printable"
    }
}

#[derive(Clone, Debug)]
pub(crate) enum Items {
    /// `_array`.
    Dense(Vec<Obj>),
    /// `_sparse_array`, by position in the flat list.
    Sparse(BTreeMap<i64, Obj>),
}

/// An array of any of the four classes (see the module).
#[derive(Clone, Debug)]
pub struct NDimArray {
    class: Class,
    items: Items,
    /// The lengths, each an `int` or an Integer.
    shape: Vec<Obj>,
    /// `_loop_size`.
    len: i64,
}

fn int(i: i64) -> Obj {
    Obj::Int(Int::from(i))
}

fn zero() -> Obj {
    Obj::Expr(s::zero())
}

/// `len(shape)` lengths as numbers.
fn dims(shape: &[Obj]) -> Vec<i64> {
    shape
        .iter()
        .map(|d| {
            index(d)
                .and_then(|i| i.as_i64())
                .unwrap_or_else(|| not_ported("an array of this shape"))
        })
        .inspect(|&d| {
            // (SymPy makes something of them, mostly empty lists)
            if d < 0 {
                not_ported("an array with a negative length")
            }
        })
        .collect()
}

fn product(dims: &[i64]) -> i64 {
    dims.iter()
        .try_fold(1i64, |a, b| a.checked_mul(*b))
        .unwrap_or_else(|| not_ported("an array of this size"))
}

/// Every choice of one item from each list, the last changing fastest
/// (`itertools.product(*lists)`).
pub(crate) fn choices(lists: &[Vec<i64>]) -> Vec<Vec<i64>> {
    lists.iter().fold(vec![vec![]], |acc, list| {
        acc.iter()
            .flat_map(|head| {
                list.iter().map(move |i| {
                    let mut v = head.clone();
                    v.push(*i);
                    v
                })
            })
            .collect()
    })
}

/// `isinstance(o, (Iterable, MatrixBase, NDimArray))`.
pub(crate) fn is_iterable(o: &Obj) -> bool {
    match o {
        Obj::Tuple(_)
        | Obj::List(_)
        | Obj::Dict(_)
        | Obj::Set(_)
        | Obj::Str(_)
        | Obj::Bytes(_)
        | Obj::PyRange(..)
        | Obj::Array(_) => true,
        Obj::Expr(e) => super::is_iterable(e),
        Obj::Entry(e) if !eval::is_opaque(e) => not_ported(format!("iterating {}", e.target)),
        _ => false,
    }
}

/// `is_sequence(o, set)`, what `flatten` looks into.
fn is_nested(o: &Obj) -> bool {
    match o {
        Obj::Tuple(_) | Obj::List(_) | Obj::Set(_) | Obj::PyRange(..) | Obj::Array(_) => true,
        Obj::Matrix(_) => true,
        // (`_iterable = False`, but for the explicit ones)
        Obj::Expr(e) if e.is_a(Tag::MatrixExpr) => e.as_mat().is_some(),
        Obj::Expr(e) if crate::parsing::has_attribute(e, "__getitem__") => {
            if e.is_a(Tag::NDimArray) || super::is_iterable(e) {
                return true;
            }
            if e.is_cls(C::IndexedBase) {
                return false;
            }
            not_ported(format!("a {} as an item of an array", e.class_name()))
        }
        _ => false,
    }
}

/// `flatten(iterable)`.
fn flatten(items: Vec<Obj>) -> Vec<Obj> {
    let mut out = Vec::with_capacity(items.len());
    for el in items {
        if !is_nested(&el) {
            out.push(el);
            continue;
        }
        out.extend(match (&el, NDimArray::of(&el)) {
            (_, Some(a)) => flatten(a.rows()),
            // el = el.args
            (Obj::Expr(e), _) => flatten(e.args().iter().cloned().map(Obj::Expr).collect()),
            (Obj::Set(s), _) => flatten(s.to_vec()),
            _ => flatten(iterate(&el)),
        });
    }
    out
}

/// `_scan_iterable_shape`: the items of nested sequences and the lengths of
/// these.
fn scan(o: &Obj) -> (Vec<Obj>, Vec<i64>) {
    if !is_iterable(o) {
        return (vec![o.clone()], vec![]);
    }
    if matches!(o, Obj::Str(s) if !s.is_empty()) {
        raise(
            ErrorKind::RecursionError,
            "maximum recursion depth exceeded",
        );
    }
    let items = match o {
        Obj::Set(s) if s.len() > 1 => not_ported("an array of the items of a set"),
        Obj::Set(s) => s.to_vec(),
        _ => iterate(o),
    };
    if items.is_empty() {
        return (vec![], vec![0]);
    }
    let mut out = Vec::new();
    let mut shape: Option<Vec<i64>> = None;
    let mut unequal = false;
    let n = items.len() as i64;
    for i in &items {
        let (elems, sh) = scan(i);
        unequal |= shape.as_ref().is_some_and(|s| *s != sh);
        shape.get_or_insert(sh);
        out.extend(elems);
    }
    if unequal {
        raise(
            ErrorKind::ValueError,
            "could not determine shape unambiguously",
        );
    }
    let mut all = vec![n];
    all.extend(shape.expect("not empty"));
    (out, all)
}

/// The `flat_list` a constructor gets.
enum Flat {
    /// `len(flat_list)` (`None` if it has none) and `flatten(flat_list)`.
    Items(Option<i64>, Vec<Obj>),
    Dict(BTreeMap<i64, Obj>),
}

/// The keys of a dict of items as positions in the flat list.
fn positions(d: &[(Obj, Obj)], shape: &[Obj]) -> BTreeMap<i64, Obj> {
    let dims = || dims(shape);
    let mut out = BTreeMap::new();
    let mut tuples = Vec::new();
    for (k, v) in d {
        let parts: Vec<Obj> = match k {
            Obj::Tuple(t) => t.to_vec(),
            k => {
                let Some(i) = index(k).and_then(|i| i.as_i64()) else {
                    not_ported(format!("{} as a position in an array", type_name(k)));
                };
                out.insert(i, v.clone());
                continue;
            }
        };
        tuples.push((parts, v));
    }
    // iterable[new_key] = iterable[k]; del iterable[k]
    for (parts, v) in tuples {
        let dims = dims();
        let mut key = 0i64;
        for (i, idx) in parts.iter().enumerate() {
            let Some(d) = dims.get(i) else {
                raise(ErrorKind::IndexError, "tuple index out of range");
            };
            let Some(idx) = index(idx).and_then(|i| i.as_i64()) else {
                not_ported("this position in an array");
            };
            key = key * d + idx;
        }
        out.insert(key, v.clone());
    }
    out
}

impl NDimArray {
    /// `cls(iterable, shape)`.
    pub fn new(class: Class, iterable: Option<&Obj>, shape: Option<&Obj>) -> NDimArray {
        let iterable = iterable.filter(|o| !matches!(o, Obj::None));
        let shape = shape.filter(|o| !matches!(o, Obj::None));
        let entries;
        let iterable = match iterable.and_then(crate::parsing::matobj::matrix) {
            Some(m) => {
                let items: Vec<Obj> = m.flat().into_iter().map(Obj::Expr).collect();
                if shape.is_none() {
                    let shape = [m.rows(), m.cols()].map(|n| int(n as i64)).to_vec();
                    return NDimArray::build(
                        class,
                        Flat::Items(Some(m.len() as i64), items),
                        shape,
                    );
                }
                entries = Obj::list(items);
                Some(&entries)
            }
            None => iterable,
        };
        // _handle_ndarray_creation_inputs
        let source = iterable.and_then(NDimArray::of);
        let shape: Vec<Obj> = match shape {
            Some(o) if matches!(o, Obj::Int(_) | Obj::Bool(_)) => vec![o.clone()],
            Some(Obj::Expr(e)) if e.is_Integer() => vec![Obj::Expr(e.clone())],
            Some(o) => iterate(o),
            None => match (iterable, &source) {
                (None, _) => vec![],
                (_, Some(a)) => {
                    if let Items::Sparse(d) = &a.items {
                        return NDimArray::build(class, Flat::Dict(d.clone()), a.shape.clone());
                    }
                    a.shape.clone()
                }
                (Some(o), None) if is_iterable(o) => {
                    let (items, shape) = scan(o);
                    let n = items.len() as i64;
                    return NDimArray::build(
                        class,
                        Flat::Items(Some(n), flatten(items)),
                        shape.into_iter().map(int).collect(),
                    );
                }
                (Some(o), None) => {
                    if let Obj::Entry(_) | Obj::Method(_) | Obj::Lambda(_) = o {
                        not_ported(format!("an array of a {}", type_name(o)));
                    }
                    return NDimArray::build(
                        class,
                        Flat::Items(Some(1), flatten(vec![o.clone()])),
                        vec![],
                    );
                }
            },
        };
        let bad = |d: &Obj| match d {
            Obj::Int(_) | Obj::Bool(_) => false,
            Obj::Expr(e) => !e.is_Integer(),
            _ => true,
        };
        let check = || {
            if shape.iter().any(bad) {
                type_error("Shape should contain integers only.");
            }
        };
        let flat = match (iterable, source) {
            (None, _) => Flat::Items(Some(0), vec![]),
            (Some(Obj::Dict(d)), _) => {
                let map = positions(&d.borrow(), &shape);
                // the tuples in the caller's dict are replaced
                let mut d = d.borrow_mut();
                if d.iter().any(|(k, _)| matches!(k, Obj::Tuple(_))) {
                    *d = map.iter().map(|(k, v)| (int(*k), v.clone())).collect();
                }
                Flat::Dict(map)
            }
            (Some(Obj::Expr(e)), _) if e.is_cls(C::Dict) => {
                let items: Vec<(Obj, Obj)> = crate::containers::dict_items(e)
                    .into_iter()
                    .map(|(k, v)| (Obj::Expr(k), Obj::Expr(v)))
                    .collect();
                if items
                    .iter()
                    .any(|(k, _)| matches!(k, Obj::Expr(k) if k.is_cls(C::Tuple)))
                {
                    raise(ErrorKind::NotImplementedError, "SymPy Dicts are Immutable");
                }
                Flat::Dict(positions(&items, &shape))
            }
            (Some(_), Some(a)) => {
                check();
                Flat::Items(Some(a.len), flatten(a.rows()))
            }
            (Some(o), None) => {
                check();
                if !is_iterable(o) {
                    type_error(format!("'{}' object is not iterable", type_name(o)));
                }
                let items = iterate(o);
                Flat::Items(Some(items.len() as i64), flatten(items))
            }
        };
        check();
        NDimArray::build(class, flat, shape)
    }

    /// `cls(iterator, shape)`, the items an iterator gives: some of the
    /// classes ask for its `len()`.
    fn from_iterator(class: Class, items: Vec<Obj>, shape: Vec<Obj>) -> NDimArray {
        NDimArray::build(class, Flat::Items(None, flatten(items)), shape)
    }

    /// `cls(list, shape)`.
    pub(crate) fn from_list(class: Class, items: Vec<Obj>, shape: Vec<Obj>) -> NDimArray {
        let n = items.len() as i64;
        NDimArray::build(class, Flat::Items(Some(n), flatten(items)), shape)
    }

    /// `cls(dict, shape)`.
    pub(crate) fn from_dict(class: Class, items: BTreeMap<i64, Obj>, shape: Vec<Obj>) -> NDimArray {
        NDimArray::build(class, Flat::Dict(items), shape)
    }

    /// The constructors, after `_handle_ndarray_creation_inputs`.
    fn build(class: Class, flat: Flat, shape: Vec<Obj>) -> NDimArray {
        let flat_len = || match &flat {
            Flat::Items(Some(n), _) => *n,
            Flat::Items(None, _) => type_error("object of type 'map' has no len()"),
            Flat::Dict(d) => d.len() as i64,
        };
        let sizes = dims(&shape);
        let mut shape = shape;
        if !class.mutable {
            shape = shape.iter().map(|d| Obj::Expr(sympify_strict(d))).collect();
            // _check_special_bounds
            if sizes.is_empty() && flat_len() != 1 {
                raise(
                    ErrorKind::ValueError,
                    "arrays without shape need one scalar value",
                );
            }
            if sizes == [0] && flat_len() > 0 {
                raise(
                    ErrorKind::ValueError,
                    "if array shape is (0,) there cannot be elements",
                );
            }
        }
        let mut len = product(&sizes);
        if class.sparse && sizes.is_empty() {
            len = flat_len();
        }
        let items = match (class.sparse, flat) {
            (false, flat) => {
                let items = match flat {
                    Flat::Items(_, items) => items,
                    // flatten(dict): its keys
                    Flat::Dict(d) if d.len() < 2 => d.into_keys().map(int).collect(),
                    Flat::Dict(_) => not_ported("a dense array of the positions in a sparse one"),
                };
                if class.mutable && sizes.is_empty() {
                    len = items.len() as i64;
                }
                Items::Dense(if class.mutable {
                    items
                } else {
                    items.iter().map(|o| Obj::Expr(sympify_expr(o))).collect()
                })
            }
            (true, Flat::Dict(d)) => Items::Sparse(if class.mutable {
                d
            } else {
                d.into_iter()
                    .map(|(k, v)| (k, Obj::Expr(sympify_expr(&v))))
                    .collect()
            }),
            (true, Flat::Items(_, items)) => Items::Sparse(
                (0..)
                    .zip(items)
                    .filter(|(_, el)| !py_eq(el, &int(0)))
                    .map(|(i, el)| (i, Obj::Expr(sympify_strict(&el))))
                    .collect(),
            ),
        };
        NDimArray {
            class,
            items,
            shape,
            len,
        }
    }

    /// The array `o` is, if it is one.
    pub fn of(o: &Obj) -> Option<NDimArray> {
        match o {
            Obj::Array(a) => Some(a.borrow().clone()),
            Obj::Expr(e) => NDimArray::of_expr(e),
            _ => None,
        }
    }

    /// The array the node `e` is, if it is one.
    pub fn of_expr(e: &Expr) -> Option<NDimArray> {
        let (class, items) = match e.cls() {
            C::ImmutableDenseNDimArray => (
                Class::DENSE,
                Items::Dense(e.arg(0).args().iter().cloned().map(Obj::Expr).collect()),
            ),
            C::ImmutableSparseNDimArray => {
                let item = |i: &Expr| {
                    let k = i.arg(0).as_int().and_then(|k| k.as_i64());
                    (k.expect("a position"), Obj::Expr(i.arg(1).clone()))
                };
                (
                    Class::SPARSE,
                    Items::Sparse(e.arg(0).args().iter().map(item).collect()),
                )
            }
            _ => return None,
        };
        let shape: Vec<Obj> = e.arg(1).args().iter().cloned().map(Obj::Expr).collect();
        Some(NDimArray {
            class,
            items,
            len: product(&dims(&shape)),
            shape,
        })
    }

    /// The array as a SymPy object (`as_immutable()`): the node of an
    /// immutable one.
    pub fn to_expr(&self) -> Expr {
        if self.class.mutable {
            let class = Class {
                mutable: false,
                ..self.class
            };
            return self.to_class(class).to_expr();
        }
        let expr = |o: &Obj| sympify_expr(o);
        let shape = raw(C::Tuple, self.shape.iter().map(expr).collect());
        match &self.items {
            Items::Dense(v) => {
                let items = raw(C::Tuple, v.iter().map(expr).collect());
                raw(C::ImmutableDenseNDimArray, vec![items, shape])
            }
            Items::Sparse(d) => {
                if self.shape.is_empty() && self.len == 0 {
                    // (its len() is not in the args)
                    not_ported("a sparse array of one zero, made of another");
                }
                let items = d
                    .iter()
                    .map(|(k, v)| raw(C::Tuple, vec![Expr::integer(*k), expr(v)]))
                    .collect();
                let items = crate::containers::dict(items);
                raw(C::ImmutableSparseNDimArray, vec![items, shape])
            }
        }
    }

    /// `cls(self)`.
    pub fn to_class(&self, class: Class) -> NDimArray {
        let flat = match &self.items {
            Items::Sparse(d) => Flat::Dict(d.clone()),
            Items::Dense(_) => Flat::Items(Some(self.len), flatten(self.rows())),
        };
        NDimArray::build(class, flat, self.shape.clone())
    }

    /// The array as the Python object it is.
    pub fn into_obj(self) -> Obj {
        if self.class.mutable {
            Obj::Array(Rc::new(RefCell::new(self)))
        } else {
            Obj::Expr(self.to_expr())
        }
    }

    pub fn class(&self) -> Class {
        self.class
    }

    /// `self.shape`'s lengths, each an `int` or an Integer.
    pub fn shape(&self) -> &[Obj] {
        &self.shape
    }

    pub fn dims(&self) -> Vec<i64> {
        dims(&self.shape)
    }

    pub fn rank(&self) -> usize {
        self.shape.len()
    }

    /// `len(self)`: how many items the shape has room for.
    pub fn len(&self) -> i64 {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// `_sparse_array` of a sparse array.
    pub fn sparse_items(&self) -> Option<&BTreeMap<i64, Obj>> {
        match &self.items {
            Items::Sparse(d) => Some(d),
            Items::Dense(_) => None,
        }
    }

    /// `list(Flatten(self))`. (The items a sparse array does not have are
    /// the `int` 0.)
    pub fn flat(&self) -> Vec<Obj> {
        match &self.items {
            Items::Dense(v) if v.len() as i64 >= self.len => v[..self.len as usize].to_vec(),
            Items::Dense(_) => raise(ErrorKind::IndexError, "list index out of range"),
            Items::Sparse(d) => (0..self.len)
                .map(|i| d.get(&i).cloned().unwrap_or_else(|| int(0)))
                .collect(),
        }
    }

    /// `[self[self._get_tuple_index(i)] for i in range(len(self))]`; the
    /// item of an array without axes.
    pub fn values(&self) -> Vec<Obj> {
        if self.shape.is_empty() {
            return vec![self.getitem(&Obj::tuple(vec![]))];
        }
        match &self.items {
            Items::Dense(_) => self.flat(),
            Items::Sparse(d) => (0..self.len)
                .map(|i| d.get(&i).cloned().unwrap_or_else(zero))
                .collect(),
        }
    }

    /// The item at a position of the flat list.
    fn item(&self, i: i64) -> Obj {
        match &self.items {
            Items::Dense(v) => {
                let i = if i < 0 { i + v.len() as i64 } else { i };
                usize::try_from(i)
                    .ok()
                    .and_then(|i| v.get(i))
                    .cloned()
                    .unwrap_or_else(|| raise(ErrorKind::IndexError, "list index out of range"))
            }
            Items::Sparse(d) => d.get(&i).cloned().unwrap_or_else(zero),
        }
    }

    /// `_parse_index(index)` of one number.
    fn check_position(&self, i: i64) -> i64 {
        if i >= self.len {
            raise(ErrorKind::ValueError, "Only a tuple index is accepted");
        }
        i
    }

    /// `_parse_index(index)` of a tuple.
    fn position(&self, index: &[i64]) -> i64 {
        if self.len == 0 {
            raise(ErrorKind::ValueError, "Index not valid with an empty array");
        }
        if index.len() != self.rank() {
            raise(ErrorKind::ValueError, "Wrong number of array axes");
        }
        let mut real = 0;
        for (i, d) in index.iter().zip(self.dims()) {
            if *i >= d || *i < -d {
                raise(
                    ErrorKind::ValueError,
                    format!("Index {} out of border", tuple_text(index)),
                );
            }
            if *i < 0 {
                real += 1;
            }
            real = real * d + i;
        }
        real
    }

    /// `self[i, j, ...]` for as many numbers as the array has axes.
    pub fn at(&self, index: &[i64]) -> Obj {
        self.item(self.position(index))
    }

    /// `_get_tuple_index(i)`.
    pub fn tuple_index(&self, i: i64) -> Vec<Obj> {
        let mut i = i;
        let mut symbolic = false;
        let mut out: Vec<Obj> = Vec::with_capacity(self.rank());
        for (sh, d) in self.shape.iter().zip(self.dims()).rev() {
            if d == 0 {
                raise(
                    ErrorKind::ZeroDivisionError,
                    "integer division or modulo by zero",
                );
            }
            symbolic |= matches!(sh, Obj::Expr(_));
            let r = int(i.rem_euclid(d));
            out.push(if symbolic {
                Obj::Expr(sympify_strict(&r))
            } else {
                r
            });
            i = i.div_euclid(d);
        }
        out.reverse();
        out
    }

    /// `_get_tuple_index(i)`, as numbers.
    pub(crate) fn split(&self, i: i64) -> Vec<i64> {
        dims(&self.tuple_index(i))
    }

    /// `_check_symbolic_index(index)`: the Indexed of an index with
    /// symbols.
    fn symbolic(&self, idx: &[Obj]) -> Option<Expr> {
        let is_symbolic = |o: &Obj| match o {
            Obj::Expr(e) => e.is_a(Tag::Expr) && !e.is_number(),
            _ => false,
        };
        if !idx.iter().any(is_symbolic) {
            return None;
        }
        let true_ = |r: Expr| r.is_cls(C::BooleanTrue);
        for (i, d) in idx.iter().zip(&self.shape) {
            let below = eval::compare_op(Kind::Lt, i, &int(0));
            if match below {
                Obj::Expr(e) => true_(e),
                o => o.truthy(),
            } {
                raise(ErrorKind::ValueError, "index out of range");
            }
            let i = sympify_strict(i);
            if true_(relational::ge(&i, &sympify_strict(d))) {
                raise(ErrorKind::ValueError, "index out of range");
            }
        }
        let idx: Vec<Expr> = idx.iter().map(sympify_expr).collect();
        Some(super::indexed::indexed(&self.to_expr(), &idx))
    }

    /// The positions an index with slices takes on each axis, and the shape
    /// it leaves.
    fn slices(&self, idx: &[Obj]) -> (Vec<Vec<i64>>, Vec<i64>) {
        let mut factors = Vec::new();
        let mut shape = Vec::new();
        for (i, d) in idx.iter().zip(self.dims()) {
            let Obj::Slice(sl) = i else {
                factors.push(vec![position_of(i)]);
                continue;
            };
            let (start, stop, step) = slice_indices(sl, d);
            // [start + i*step for i in range((stop-start)//step)]
            let n = (stop - start).div_euclid(step);
            let n = if step < 0 && (stop - start).rem_euclid(step) != 0 {
                n - 1
            } else {
                n
            };
            let list: Vec<i64> = (0..n.max(0)).map(|i| start + i * step).collect();
            shape.push(list.len() as i64);
            factors.push(list);
        }
        (factors, shape)
    }

    /// `self[idx]`.
    pub fn getitem(&self, idx: &Obj) -> Obj {
        let (parts, is_tuple) = match idx {
            Obj::Tuple(t) => (t.to_vec(), true),
            Obj::List(l) => (l.borrow().clone(), false),
            Obj::Expr(e) if e.is_cls(C::Tuple) => {
                (e.args().iter().cloned().map(Obj::Expr).collect(), false)
            }
            i => (vec![i.clone()], true),
        };
        if is_tuple {
            if let Some(e) = self.symbolic(&parts) {
                return Obj::Expr(e);
            }
            if !matches!(
                idx,
                Obj::Tuple(_) | Obj::Int(_) | Obj::Bool(_) | Obj::Slice(_)
            ) && !matches!(idx, Obj::Expr(e) if e.is_Integer())
            {
                // (len(index))
                type_error(format!("object of type '{}' has no len()", type_name(idx)));
            }
        }
        let mut parts = parts;
        let whole = Obj::Slice(Rc::new((Obj::None, Obj::None, Obj::None)));
        let extended = parts.len() < self.rank();
        while parts.len() < self.rank() {
            parts.push(whole.clone());
        }
        if parts.len() > self.rank() {
            raise(
                ErrorKind::ValueError,
                "Dimension of index greater than rank of array",
            );
        }
        if parts.iter().any(|p| matches!(p, Obj::Slice(_))) {
            if !is_tuple && !extended {
                type_error("'>=' not supported between instances of 'slice' and 'int'");
            }
            let (factors, shape) = self.slices(&parts);
            let items = choices(&factors).iter().map(|i| self.at(i)).collect();
            return NDimArray::from_list(self.class, items, shape.into_iter().map(int).collect())
                .into_obj();
        }
        let parts: Vec<i64> = parts.iter().map(position_of).collect();
        self.at(&parts)
    }

    /// `self[idx] = value`.
    pub fn setitem(&mut self, idx: &Obj, value: &Obj) {
        if !self.class.mutable {
            type_error("immutable N-dim array");
        }
        if let Obj::Tuple(t) = idx
            && t.iter().any(|i| matches!(i, Obj::Slice(_)))
        {
            let value = NDimArray::of(value)
                .unwrap_or_else(|| NDimArray::new(self.class, Some(value), None));
            let (factors, _) = self.slices(t);
            let offsets: Vec<Option<i64>> = t
                .iter()
                .zip(&factors)
                .map(|(i, f)| {
                    matches!(i, Obj::Slice(_)).then(|| {
                        f.iter().copied().min().unwrap_or_else(|| {
                            raise(ErrorKind::ValueError, "min() arg is an empty sequence")
                        })
                    })
                })
                .collect();
            for i in choices(&factors) {
                let other: Vec<Obj> = i
                    .iter()
                    .zip(&offsets)
                    .filter_map(|(i, j)| j.map(|j| int(i - j)))
                    .collect();
                let v = value.getitem(&Obj::list(other));
                let at = self.position(&i);
                match &mut self.items {
                    Items::Dense(_) => self.put(at, v),
                    Items::Sparse(d) => {
                        if py_eq(&v, &int(0)) {
                            d.remove(&at);
                        } else {
                            d.insert(at, v);
                        }
                    }
                }
            }
            return;
        }
        let at = match idx {
            Obj::Tuple(t) => self.position(&t.iter().map(position_of).collect::<Vec<_>>()),
            Obj::List(t) => self.position(&t.borrow().iter().map(position_of).collect::<Vec<_>>()),
            i => match index(i).and_then(|i| i.as_i64()) {
                Some(i) => self.check_position(i),
                None => not_ported(format!("a {} as the index of an array", type_name(i))),
            },
        };
        if let Items::Sparse(d) = &mut self.items {
            let v = Obj::Expr(sympify_strict(value));
            if py_eq(&v, &int(0)) && d.contains_key(&at) {
                d.remove(&at);
            } else {
                d.insert(at, v);
            }
            return;
        }
        if is_iterable(value) {
            raise(ErrorKind::NotImplementedError, "");
        }
        self.put(at, Obj::Expr(sympify_strict(value)));
    }

    /// `self._array[at] = v`.
    fn put(&mut self, at: i64, v: Obj) {
        let Items::Dense(items) = &mut self.items else {
            unreachable!("a dense array");
        };
        let at = if at < 0 { at + items.len() as i64 } else { at };
        match usize::try_from(at).ok().and_then(|i| items.get_mut(i)) {
            Some(slot) => *slot = v,
            None => raise(ErrorKind::IndexError, "list assignment index out of range"),
        }
    }

    /// `list(self)`: the arrays along the first axis, or the only item.
    pub fn rows(&self) -> Vec<Obj> {
        match self.dims().first() {
            Some(n) => (0..*n).map(|i| self.getitem(&int(i))).collect(),
            None => vec![self.getitem(&Obj::tuple(vec![]))],
        }
    }

    /// `type(self)(items, self.shape)`.
    fn with_items(&self, items: Vec<Obj>) -> NDimArray {
        NDimArray::from_list(self.class, items, self.shape.clone())
    }

    /// `type(self)({k: f(v)}, self.shape)` for a sparse array.
    fn map_sparse(&self, d: &BTreeMap<i64, Obj>, f: impl Fn(&Obj) -> Obj) -> NDimArray {
        let d = d.iter().map(|(k, v)| (*k, f(v))).collect();
        NDimArray::from_dict(self.class, d, self.shape.clone())
    }

    /// `self.applyfunc(f)`.
    pub fn applyfunc(&self, f: &mut dyn FnMut(&Obj) -> Obj) -> NDimArray {
        if let Items::Sparse(d) = &self.items
            && py_eq(&f(&zero()), &int(0))
        {
            let d = d
                .iter()
                .map(|(k, v)| (*k, f(v)))
                .filter(|(_, v)| !py_eq(v, &int(0)))
                .collect();
            return NDimArray::from_dict(self.class, d, self.shape.clone());
        }
        NDimArray::from_iterator(
            self.class,
            self.flat().iter().map(f).collect(),
            self.shape.clone(),
        )
    }

    /// `self + other` and `self - other`.
    pub(crate) fn add(&self, op: Kind, other: &NDimArray) -> NDimArray {
        if self.dims() != other.dims() {
            raise(ErrorKind::ValueError, "array shape mismatch");
        }
        let flat = self.flat();
        let items = flat
            .iter()
            .zip(other.flat())
            .map(|(a, b)| eval::binop(op, a, &b));
        self.with_items(items.collect())
    }

    /// `self*other`, `other*self` (`left`) and `self/other`.
    pub(crate) fn scale(&self, op: Kind, other: &Obj, left: bool) -> NDimArray {
        if is_iterable(other) {
            raise(
                ErrorKind::ValueError,
                "scalar expected, use tensorproduct(...) for tensorial product",
            );
        }
        let other = Obj::Expr(sympify_expr(other));
        if let (Items::Sparse(d), Obj::Expr(o)) = (&self.items, &other) {
            if op == Kind::Mult {
                if o.is_zero() == Some(true) {
                    return NDimArray::from_dict(self.class, BTreeMap::new(), self.shape.clone());
                }
                return self.map_sparse(d, |v| eval::binop(op, &other, v));
            }
            if !py_eq(&other, &int(0)) {
                return self.map_sparse(d, |v| eval::binop(op, v, &other));
            }
        }
        let f = |i: &Obj| {
            if left {
                eval::binop(op, &other, i)
            } else {
                eval::binop(op, i, &other)
            }
        };
        self.with_items(self.flat().iter().map(f).collect())
    }

    /// `-self`.
    pub(crate) fn neg(&self) -> NDimArray {
        let f = |v: &Obj| eval::unary(Kind::USub, v);
        match &self.items {
            Items::Sparse(d) => self.map_sparse(d, f),
            Items::Dense(_) => self.with_items(self.flat().iter().map(f).collect()),
        }
    }

    /// `self == other`.
    pub(crate) fn equals(&self, other: &NDimArray) -> bool {
        if self.dims() != other.dims() {
            return false;
        }
        if let (Items::Sparse(a), Items::Sparse(b)) = (&self.items, &other.items) {
            return a.len() == b.len()
                && a.iter()
                    .zip(b)
                    .all(|((i, x), (j, y))| i == j && py_eq(x, y));
        }
        // list(self) == list(other), whose rows compare like this again
        // (two arrays without items are equal without a look at them)
        if self.len == 0 {
            return self.dims()[0] == 0
                || self
                    .rows()
                    .iter()
                    .zip(other.rows())
                    .all(|(a, b)| py_eq(a, &b));
        }
        self.values()
            .iter()
            .zip(other.values())
            .all(|(a, b)| py_eq(a, &b))
    }

    /// `cls.zeros(*shape)`.
    pub fn zeros(class: Class, shape: Vec<Obj>) -> NDimArray {
        if class.sparse {
            return NDimArray::new(
                class,
                Some(&Obj::Dict(Rc::default())),
                Some(&Obj::tuple(shape)),
            );
        }
        if shape.iter().any(|d| index(d).is_none()) {
            type_error("Shape should contain integers only.");
        }
        let n = product(&dims(&shape)).max(0);
        crate::parsing::eval::room_for(n as usize);
        let items = Obj::tuple(vec![Obj::list(vec![int(0); n as usize])]);
        NDimArray::new(class, Some(&items), Some(&Obj::tuple(shape)))
    }

    /// `self.reshape(*shape)`.
    pub fn reshape(&self, shape: Vec<Obj>) -> NDimArray {
        if shape.is_empty() {
            type_error("reduce() of empty iterable with no initial value");
        }
        if shape.iter().any(|d| index(d).is_none()) {
            not_ported("reshape to this shape");
        }
        let new = dims(&shape);
        let size = product(&new);
        if size != self.len {
            if self.class.sparse {
                // "Invalid reshape parameters " + newshape
                type_error("can only concatenate str (not \"tuple\") to str");
            }
            raise(
                ErrorKind::ValueError,
                format!(
                    "Expecting reshape size to {} but got prod({}) = {size}",
                    self.len,
                    tuple_text(&new)
                ),
            );
        }
        match &self.items {
            Items::Sparse(d) => NDimArray::from_dict(self.class, d.clone(), shape),
            Items::Dense(v) => NDimArray::from_list(self.class, v.clone(), shape),
        }
    }

    /// `self.tolist()`.
    pub fn tolist(&self) -> Obj {
        fn f(items: &[Obj], shape: &[i64]) -> Obj {
            let [n, rest @ ..] = shape else {
                unreachable!("an axis");
            };
            if rest.is_empty() {
                return Obj::list(items.to_vec());
            }
            if *n == 0 {
                raise(
                    ErrorKind::ZeroDivisionError,
                    "integer division or modulo by zero",
                );
            }
            let size = items.len() / *n as usize;
            Obj::list(
                (0..*n as usize)
                    .map(|i| f(&items[i * size..(i + 1) * size], rest))
                    .collect(),
            )
        }
        if self.shape.is_empty() {
            raise(ErrorKind::IndexError, "tuple index out of range");
        }
        f(&self.values(), &self.dims())
    }

    /// `_sympystr`, each item printed by `print`.
    pub(crate) fn text(&self, print: &dyn Fn(&Obj) -> String) -> String {
        fn f(items: &[String], shape: &[i64]) -> String {
            let [n, rest @ ..] = shape else {
                unreachable!("an axis");
            };
            if rest.is_empty() {
                return format!("[{}]", items.join(", "));
            }
            let size = items.len() / *n as usize;
            let rows: Vec<String> = (0..*n as usize)
                .map(|i| f(&items[i * size..(i + 1) * size], rest))
                .collect();
            format!("[{}]", rows.join(", "))
        }
        if self.shape.is_empty() {
            return print(&self.getitem(&Obj::tuple(vec![])));
        }
        let dims = self.dims();
        if dims.contains(&0) {
            return format!("{}([], {})", self.class.name(), tuple_text(&dims));
        }
        let items: Vec<String> = self.values().iter().map(print).collect();
        f(&items, &dims)
    }

    /// `self.free_symbols` of a mutable array.
    pub fn free_symbols(&self) -> Vec<Expr> {
        let mut out: Vec<Expr> = Vec::new();
        let mut add = |o: &Obj| {
            let Obj::Expr(e) = o else {
                raise(
                    ErrorKind::AttributeError,
                    format!("'{}' object has no attribute 'free_symbols'", type_name(o)),
                );
            };
            for x in e.free_symbols() {
                if !out.contains(&x) {
                    out.push(x);
                }
            }
        };
        match &self.items {
            Items::Dense(v) => v.iter().for_each(&mut add),
            Items::Sparse(d) => d.values().for_each(&mut add),
        }
        out
    }
}

/// Python's text for a tuple of numbers.
pub(crate) fn tuple_text(v: &[i64]) -> String {
    let parts: Vec<String> = v.iter().map(i64::to_string).collect();
    match parts.as_slice() {
        [one] => format!("({one},)"),
        many => format!("({})", many.join(", ")),
    }
}

/// A number in an index.
fn position_of(o: &Obj) -> i64 {
    match index(o) {
        Some(i) => i
            .as_i64()
            .unwrap_or_else(|| raise(ErrorKind::ValueError, format!("Index {i} out of border"))),
        None => not_ported(format!("a {} in the index of an array", type_name(o))),
    }
}

/// The positions `sl` takes from a sequence of `n` items.
pub(crate) fn slice_positions(
    sl: &(Obj, Obj, Obj),
    n: usize,
) -> impl Iterator<Item = usize> + use<> {
    let (mut i, stop, step) = slice_indices(sl, n as i64);
    std::iter::from_fn(move || {
        let more = if step > 0 { i < stop } else { i > stop };
        let at = i;
        i = i.saturating_add(step);
        more.then_some(at as usize)
    })
}

/// `slice(...).indices(n)`.
fn slice_indices(sl: &(Obj, Obj, Obj), n: i64) -> (i64, i64, i64) {
    let part = |o: &Obj| match o {
        Obj::None => None,
        o => Some(match index(o) {
            Some(i) => i.as_i64().unwrap_or(if i.is_negative() {
                i64::MIN / 4
            } else {
                i64::MAX / 4
            }),
            None => {
                type_error("slice indices must be integers or None or have an __index__ method")
            }
        }),
    };
    let step = part(&sl.2).unwrap_or(1);
    if step == 0 {
        raise(ErrorKind::ValueError, "slice step cannot be zero");
    }
    let (lower, upper) = if step < 0 { (-1, n - 1) } else { (0, n) };
    let bound = |o: Option<i64>, default: i64| match o {
        None => default,
        Some(i) if i < 0 => (i + n).max(lower),
        Some(i) => i.min(upper),
    };
    let (first, last) = if step < 0 {
        (upper, lower)
    } else {
        (lower, upper)
    };
    (bound(part(&sl.0), first), bound(part(&sl.1), last), step)
}

// ---------------------------------------------------------------------------
// the immutable arrays as expressions

/// `isinstance(e, NDimArray)`.
pub fn is_array(e: &Expr) -> bool {
    e.is_a(Tag::NDimArray)
}

fn array(e: &Expr) -> NDimArray {
    NDimArray::of_expr(e).unwrap_or_else(|| not_ported(format!("a {} as array", e.class_name())))
}

fn lengths(shape: &[i64]) -> Vec<Obj> {
    shape.iter().map(|i| int(*i)).collect()
}

/// `ImmutableDenseNDimArray(items, shape)`.
pub fn dense(items: Vec<Expr>, shape: &[i64]) -> Expr {
    let items = items.into_iter().map(Obj::Expr).collect();
    NDimArray::from_list(Class::DENSE, items, lengths(shape)).to_expr()
}

/// `ImmutableSparseNDimArray({position: item}, shape)`, the positions being
/// those in the flat list.
pub fn sparse(items: impl IntoIterator<Item = (i64, Expr)>, shape: &[i64]) -> Expr {
    let items = items.into_iter().map(|(k, v)| (k, Obj::Expr(v))).collect();
    NDimArray::from_dict(Class::SPARSE, items, lengths(shape)).to_expr()
}

/// `a.shape`.
pub fn shape(a: &Expr) -> Vec<i64> {
    array(a).dims()
}

/// `a.tolist()`, for a printer.
pub(crate) fn nested_list(a: &Expr) -> crate::printing::Obj {
    crate::printing::obj_from_py(&array(a).tolist())
}

/// `sorted(a._sparse_array.items())`, each position as the numbers of its
/// axes.
pub(crate) fn sparse_items(a: &Expr) -> Vec<(Vec<i64>, Expr)> {
    let a = array(a);
    let Items::Sparse(d) = &a.items else {
        raise(ErrorKind::AttributeError, "no attribute '_sparse_array'");
    };
    let axis = |i: &Obj| sympify_expr(i).as_int().and_then(|i| i.as_i64());
    let axis =
        |i: &Obj| axis(i).unwrap_or_else(|| not_ported("an array of symbolic shape as code"));
    d.iter()
        .map(|(k, v)| {
            (
                a.tuple_index(*k).iter().map(axis).collect(),
                sympify_expr(v),
            )
        })
        .collect()
}

/// The items one after another, zeros included.
pub fn flat(a: &Expr) -> Vec<Expr> {
    array(a).values().iter().map(sympify_expr).collect()
}

/// `a[i, j, ...]`: an item, or an array for fewer numbers than axes.
pub fn getitem(a: &Expr, index: &[i64]) -> Expr {
    sympify_expr(&array(a).getitem(&Obj::tuple(lengths(index))))
}

/// `a.applyfunc(f)`.
pub fn applyfunc(a: &Expr, mut f: impl FnMut(&Expr) -> Expr) -> Expr {
    array(a)
        .applyfunc(&mut |o| Obj::Expr(f(&sympify_expr(o))))
        .to_expr()
}

/// `a + b`.
pub fn add(a: &Expr, b: &Expr) -> Expr {
    array(a).add(Kind::Add, &array(b)).to_expr()
}

/// `k*a`.
pub fn scale(k: &Expr, a: &Expr) -> Expr {
    array(a)
        .scale(Kind::Mult, &Obj::Expr(k.clone()), true)
        .to_expr()
}

fn results(o: Obj) -> Expr {
    sympify_expr(&o)
}

/// `tensorproduct(*args)`.
pub fn tensorproduct(args: &[Expr]) -> Expr {
    let args: Vec<Obj> = args.iter().cloned().map(Obj::Expr).collect();
    results(arrayop::tensorproduct(&args))
}

/// `tensorcontraction(a, *axes)`.
pub fn tensorcontraction(a: &Expr, axes: &[&[i64]]) -> Expr {
    let axes: Vec<Vec<i64>> = axes.iter().map(|v| v.to_vec()).collect();
    results(arrayop::tensorcontraction(&Obj::Expr(a.clone()), &axes))
}

/// `tensordiagonal(a, *axes)`.
pub fn tensordiagonal(a: &Expr, axes: &[&[i64]]) -> Expr {
    let axes: Vec<Vec<i64>> = axes.iter().map(|v| v.to_vec()).collect();
    results(arrayop::tensordiagonal(&Obj::Expr(a.clone()), &axes))
}

/// `derive_by_array(e, dx)`.
pub fn derive_by_array(e: &Expr, dx: &Expr) -> Expr {
    results(arrayop::derive_by_array(
        &Obj::Expr(e.clone()),
        &Obj::Expr(dx.clone()),
    ))
}

/// `permutedims(a, perm)`.
pub fn permutedims(a: &Expr, perm: &[usize]) -> Expr {
    results(arrayop::permutedims(&Obj::Expr(a.clone()), perm))
}

/// `cls(*args)` of a node's class.
pub(crate) fn rebuild(cls: C, args: &[Expr]) -> Expr {
    let class = match cls {
        C::ImmutableDenseNDimArray => Class::DENSE,
        _ => Class::SPARSE,
    };
    let args: Vec<Obj> = args.iter().cloned().map(Obj::Expr).collect();
    match args.as_slice() {
        [a] => NDimArray::new(class, Some(a), None),
        [a, shape] => NDimArray::new(class, Some(a), Some(shape)),
        _ => type_error(format!(
            "{}.__new__() takes from 2 to 3 arguments",
            class.name()
        )),
    }
    .to_expr()
}
