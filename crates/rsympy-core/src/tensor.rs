//! `sympy.tensor.indexed`, `sympy.tensor.index_methods` and
//! `sympy.tensor.functions`.
//!
//! [`array`] has `sympy.tensor.array`, N-dimensional arrays; [`functions`]
//! what `TensorProduct` and `shape` do with those.

pub mod array;
pub mod functions;

use crate::basic::Pattern;
use crate::construct::raw;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::{Data, Expr};
use crate::facts::{Fact, Kb};
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::ops;
use crate::parsing::has_attribute;
use crate::parsing::pyobj::Obj;

pub use array::is_array;

/// `isinstance(e, collections.abc.Iterable)`: whether the class has an
/// `__iter__`.
pub(crate) fn is_iterable(e: &Expr) -> bool {
    has_attribute(e, "__iter__")
}

/// `e[i]`, or `e[i, j, ...]` for several indices, for an object that is
/// not an `IndexedBase`.
pub(crate) fn item(e: &Expr, indices: &[Expr]) -> Expr {
    match (e.cls(), indices) {
        (C::Dict, [key]) => crate::containers::dict_item(e, key),
        (C::Range, [i]) if i.is_Integer() => {
            crate::sets::range::item(e, i.as_int().expect("an Integer"))
        }
        (C::Tuple, [i]) if i.is_Integer() => match i.as_int().and_then(|i| i.as_i64()) {
            Some(i) => crate::containers::tuple_item(e, i),
            None => raise(ErrorKind::IndexError, "tuple index out of range"),
        },
        (C::Tuple, _) => raise(
            ErrorKind::TypeError,
            "tuple indices must be integers or slices",
        ),
        _ if is_array(e) => {
            let item = array::NDimArray::of_expr(e)
                .expect("an array")
                .getitem(&Obj::tuple(
                    indices.iter().cloned().map(Obj::Expr).collect(),
                ));
            crate::parsing::eval::sympify_expr(&item)
        }
        (_, [i, j]) if crate::matrices::expressions::is_matrix(e) => {
            crate::matrices::expressions::getitem(e, i, j)
        }
        _ => not_ported(format!("indexing a {}", e.class_name())),
    }
}

/// `e.shape`, as a Tuple.
pub(crate) fn shape_of(e: &Expr) -> Expr {
    if !has_attribute(e, "shape") {
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'shape'", e.class_name()),
        );
    }
    if is_array(e) {
        return e.arg(1).clone();
    }
    if crate::matrices::expressions::is_matrix(e) {
        let (rows, cols) = crate::matrices::expressions::shape(e);
        return crate::containers::tuple(vec![rows, cols]);
    }
    not_ported(format!("the shape of a {}", e.class_name()))
}

fn index_error(message: impl Into<String>) -> ! {
    raise(ErrorKind::IndexException, message.into())
}

fn type_error(message: &str) -> ! {
    raise(ErrorKind::TypeError, message)
}

// ---------------------------------------------------------------------------
// IndexedBase

/// `IndexedBase(label, shape, **assumptions)`; the shape is a `Tuple`.
pub fn indexed_base(label: &Expr, shape: Option<Expr>, assumptions: &[(Fact, bool)]) -> Expr {
    let iterable = |e: &Expr| {
        matches!(e.cls(), C::Tuple | C::Dict)
            || e.is_a(Tag::Set) && crate::sets::is_iterable(e) == Some(true)
    };
    if label.as_mat().is_some() || iterable(label) {
        return label.clone();
    }
    let args: Vec<Expr> = std::iter::once(label.clone()).chain(shape).collect();
    if !label.is_a(Tag::Symbol) {
        // (they are not used, but for a Symbol)
        if !assumptions.is_empty() {
            let mut facts: Vec<_> = assumptions.iter().map(|(f, v)| (*f, Some(*v))).collect();
            if !facts.iter().any(|(f, _)| *f == Fact::Commutative) {
                facts.push((Fact::Commutative, Some(true)));
            }
            return Expr::make_with_kb(C::IndexedBase, Data::None, args, Kb::deduced(&facts));
        }
        return raw(C::IndexedBase, args);
    }
    // label._merge(assumptions)
    let mut facts = label.assumptions_kb().items(false);
    for (f, v) in assumptions {
        match facts.iter().find(|(g, _)| g == f) {
            Some((_, old)) if *old != Some(*v) => raise(
                ErrorKind::ValueError,
                format!("mismatch between assumptions for {label}"),
            ),
            Some(_) => {}
            None => facts.push((*f, Some(*v))),
        }
    }
    Expr::make_with_kb(C::IndexedBase, Data::None, args, Kb::deduced(&facts))
}

/// `IndexedBase.shape`.
pub fn base_shape(base: &Expr) -> Option<&Expr> {
    base.args().get(1)
}

/// `base[indices]`: `indices` as given in a sequence, or the one index.
pub fn getitem(base: &Expr, indices: Vec<Expr>) -> Expr {
    if let Some(shape) = base_shape(base)
        && !shape.args().is_empty()
        && shape.args().len() != indices.len()
    {
        index_error("Rank mismatch.");
    }
    indexed(base, indices)
}

// ---------------------------------------------------------------------------
// Indexed

/// `Indexed(base, *indices)`.
pub fn indexed(base: &Expr, indices: Vec<Expr>) -> Expr {
    if indices.is_empty() {
        index_error("Indexed needs at least one index.");
    }
    let base = match base.cls() {
        C::IndexedBase => base.clone(),
        _ if base.is_a(Tag::Symbol) => indexed_base(base, None, &[]),
        C::Tuple if indices.iter().all(|i| i.is_a(Tag::Expr) && i.is_number()) => {
            let [i] = indices.as_slice() else {
                type_error("tuple indices must be integers or slices, not tuple");
            };
            let Some(i) = i.is_Integer().then(|| i.p().as_i64()).flatten() else {
                not_ported("an index that is not an Integer");
            };
            let n = base.args().len() as i64;
            let i = if i < 0 { i + n } else { i };
            if !(0..n).contains(&i) {
                raise(ErrorKind::IndexError, "tuple index out of range");
            }
            return base.arg(i as usize).clone();
        }
        C::Range if indices.iter().all(|i| i.is_a(Tag::Expr) && i.is_number()) => {
            return match indices.as_slice() {
                [i] if i.is_Integer() => crate::sets::range::item(base, &i.p()),
                _ => not_ported("such an index of a Range"),
            };
        }
        C::Tuple | C::Range => base.clone(),
        _ if is_array(base) => {
            if indices.iter().all(|i| i.is_a(Tag::Expr) && i.is_number()) {
                return item(base, &indices);
            }
            base.clone()
        }
        _ if (base.is_a(Tag::Expr) || base.is_a(Tag::Boolean))
            && !matches!(base.cls(), C::TensorProduct | C::Subs) =>
        {
            type_error(
                "The base can only be replaced with a string, Symbol, IndexedBase or an object \
                 with a method for getting items (i.e. an object with a `__getitem__` method).",
            )
        }
        _ => not_ported(format!("Indexed with a {} as base", base.class_name())),
    };
    let mut args = vec![base];
    args.extend(indices);
    raw(C::Indexed, args)
}

/// `Indexed.ranges`.
pub fn ranges(e: &Expr) -> Vec<Option<(Option<Expr>, Option<Expr>)>> {
    e.args()[1..]
        .iter()
        .map(|i| i.is_cls(C::Idx).then(|| idx_bounds(i)))
        .collect()
}

/// `Indexed.shape`.
pub fn shape(e: &Expr) -> Expr {
    if e.arg(0).is_cls(C::IndexedBase)
        && let Some(shape) = base_shape(e.arg(0))
        && !shape.args().is_empty()
    {
        return shape.clone();
    }
    let sizes = e.args()[1..].iter().map(|i| {
        let (Some(lower), Some(upper)) = idx_bounds(i) else {
            index_error(format!("Range is not defined for all indices in: {e}"));
        };
        ops::add(&ops::sub(&upper, &lower), &s::one())
    });
    raw(C::Tuple, sizes.collect())
}

// ---------------------------------------------------------------------------
// Idx

/// `Idx(label, range)`; the range is what `sympify` made of it.
pub fn idx(label: &Expr, range: Option<&Expr>) -> Expr {
    if label.is_a(Tag::Number) {
        if label.is_integer() != Some(true) {
            type_error("Index is not an integer number.");
        }
        return label.clone();
    }
    if label.is_integer() != Some(true) {
        type_error("Idx object requires an integer label.");
    }
    let mut args = vec![label.clone()];
    match range {
        None => {}
        Some(range) if range.is_cls(C::Tuple) => {
            let bounds = range.args();
            if bounds.len() != 2 {
                raise(
                    ErrorKind::ValueError,
                    format!(
                        "Idx range tuple must have length 2, but got {}",
                        bounds.len()
                    ),
                );
            }
            for bound in bounds {
                if bound.is_integer() == Some(false)
                    && !matches!(bound.cls(), C::Infinity | C::NegativeInfinity)
                {
                    type_error("Idx object requires integer bounds.");
                }
            }
            args.push(range.clone());
        }
        Some(range) if range.is_a(Tag::Expr) => {
            if !range.is_cls(C::Infinity) && range.is_integer() == Some(false) {
                type_error("Idx object requires an integer dimension.");
            }
            args.push(raw(C::Tuple, vec![s::zero(), ops::sub(range, &s::one())]));
        }
        Some(range) if range.is_a(Tag::Set) || range.is_cls(C::Dict) => {
            not_ported(format!("Idx with a {} as range", range.class_name()))
        }
        Some(range) if range.truthy() => {
            type_error("The range must be an ordered iterable or integer SymPy expression.")
        }
        Some(_) => {}
    }
    raw(C::Idx, args)
}

/// The bounds `(lower, upper)` of an Idx, `None` where it has none.
pub fn idx_bounds(i: &Expr) -> (Option<Expr>, Option<Expr>) {
    match i.args().get(1) {
        Some(r) if i.is_cls(C::Idx) && r.args().len() == 2 => {
            (Some(r.arg(0).clone()), Some(r.arg(1).clone()))
        }
        _ => (None, None),
    }
}

/// `_eval_is_ge(lhs, rhs)` for two of which one at least is an `Idx` (the
/// other is a Number, if it is none).
pub(crate) fn eval_is_ge(lhs: &Expr, rhs: &Expr) -> Option<bool> {
    let is_true = |e: Expr| e.is_cls(C::BooleanTrue);
    if !lhs.is_cls(C::Idx) {
        // other_upper = other_lower = lhs
        let (lower, upper) = idx_bounds(rhs);
        if upper.is_some_and(|u| is_true(ops::le(&u, lhs))) {
            return Some(true);
        }
        if lower.is_some_and(|l| is_true(ops::gt(&l, lhs))) {
            return Some(false);
        }
        return None;
    }
    let (other_lower, other_upper) = idx_bounds(rhs);
    let (lower, upper) = idx_bounds(lhs);
    if lower.is_some_and(|l| is_true(ops::ge(&l, other_upper.as_ref().unwrap_or(rhs)))) {
        return Some(true);
    }
    if upper.is_some_and(|u| is_true(ops::lt(&u, other_lower.as_ref().unwrap_or(rhs)))) {
        return Some(false);
    }
    None
}

// ---------------------------------------------------------------------------
// index_methods

/// `_remove_repeated(inds)`: those there once, and those there more often.
fn remove_repeated(inds: Vec<Expr>) -> (Vec<Expr>, Vec<Expr>) {
    let mut uniq: Vec<(Expr, bool)> = Vec::new();
    for i in inds {
        match uniq.iter_mut().find(|(x, _)| *x == i) {
            Some(e) => e.1 = false,
            None => uniq.push((i, true)),
        }
    }
    let (once, more): (Vec<_>, Vec<_>) = uniq.into_iter().partition(|(_, once)| *once);
    let items = |v: Vec<(Expr, bool)>| v.into_iter().map(|(e, _)| e).collect();
    (items(once), items(more))
}

fn union(a: &mut Vec<Expr>, b: Vec<Expr>) {
    for x in b {
        if !a.contains(&x) {
            a.push(x);
        }
    }
}

/// `expr.as_base_exp()` for a power or an `exp`, `None` for the others.
fn power(expr: &Expr) -> Option<(Expr, Expr)> {
    (expr.is_Pow() || expr.is_cls(C::Exp)).then(|| expr.as_base_exp())
}

fn unknown_type(expr: &Expr) -> ! {
    raise(
        ErrorKind::NotImplementedError,
        format!(
            "FIXME: No specialized handling of type {}",
            expr.class_name()
        ),
    )
}

fn has_indexed(expr: &Expr) -> bool {
    crate::basic::has(expr, &[Pattern::Class(C::Indexed)])
}

fn is_function(expr: &Expr) -> bool {
    expr.is_a(Tag::Function)
}

/// Whether two lists without repetitions have the same items.
pub fn same_set(a: &[Expr], b: &[Expr]) -> bool {
    a.len() == b.len() && a.iter().all(|x| b.contains(x))
}

/// `get_indices(expr)`: the outer indices of an expression. (The dict of
/// symmetries SymPy returns with it is always empty.)
pub fn get_indices(expr: &Expr) -> Vec<Expr> {
    if expr.is_cls(C::Indexed) {
        return remove_repeated(expr.args()[1..].to_vec()).0;
    }
    if expr.is_cls(C::Idx) {
        return vec![expr.clone()];
    }
    if expr.is_Atom() {
        return Vec::new();
    }
    if expr.is_Mul() {
        return mul_indices(expr).0;
    }
    if expr.is_Add() {
        let inds: Vec<Vec<Expr>> = expr.args().iter().map(get_indices).collect();
        let mut non_scalars = inds.into_iter().filter(|i| !i.is_empty());
        let Some(first) = non_scalars.next() else {
            return Vec::new();
        };
        if !non_scalars.all(|x| x.len() == first.len() && x.iter().all(|i| first.contains(i))) {
            raise(
                ErrorKind::IndexConformanceException,
                format!("Indices are not consistent: {expr}"),
            );
        }
        return first;
    }
    if let Some((base, exp)) = power(expr) {
        let mut inds = get_indices(&base);
        union(&mut inds, get_indices(&exp));
        return inds;
    }
    if expr.is_cls(C::Piecewise) {
        // FIXME:  No support for Piecewise yet
        return Vec::new();
    }
    if is_function(expr) {
        // Support ufunc like behaviour by returning indices from arguments.
        if expr.args().is_empty() {
            raise(
                ErrorKind::UnboundLocalError,
                "cannot access local variable 'sym' where it is not associated with a value",
            );
        }
        let mut inds = Vec::new();
        for arg in expr.args() {
            union(&mut inds, get_indices(arg));
        }
        return inds;
    }
    if !has_indexed(expr) {
        return Vec::new();
    }
    unknown_type(expr)
}

/// `_get_indices_Mul(expr, return_dummies=True)`: the outer indices and
/// those summed over.
fn mul_indices(expr: &Expr) -> (Vec<Expr>, Vec<Expr>) {
    remove_repeated(expr.args().iter().flat_map(get_indices).collect())
}

/// A key of [`Contractions`].
#[derive(Clone, PartialEq, Debug)]
pub enum Key {
    /// `None`: terms without contractions.
    None,
    /// The indices that are summed over.
    Indices(Vec<Expr>),
    /// A term with contractions inside.
    Term(Expr),
}

/// A value of [`Contractions`].
#[derive(Clone, PartialEq, Debug)]
pub enum Terms {
    Set(Vec<Expr>),
    Nested(Vec<Contractions>),
    Piecewise(Expr),
}

/// What `get_contraction_structure` returns: a dict.
pub type Contractions = Vec<(Key, Terms)>;

/// `get_contraction_structure(expr)`.
pub fn get_contraction_structure(expr: &Expr) -> Contractions {
    let key = |dummies: Vec<Expr>| match dummies.is_empty() {
        true => Key::None,
        false => Key::Indices(dummies),
    };
    let only = |key: Key| vec![(key, Terms::Set(vec![expr.clone()]))];
    let nested = |parts: &mut dyn Iterator<Item = &Expr>| {
        let found: Vec<Contractions> = parts
            .map(get_contraction_structure)
            .filter(|d| !matches!(d.as_slice(), [(Key::None, _)]))
            .collect();
        (!found.is_empty()).then(|| (Key::Term(expr.clone()), Terms::Nested(found)))
    };
    if expr.is_cls(C::Indexed) {
        return only(key(remove_repeated(expr.args()[1..].to_vec()).1));
    }
    if expr.is_Atom() {
        return only(Key::None);
    }
    if expr.is_Mul() {
        let mut result = only(key(mul_indices(expr).1));
        result.extend(nested(&mut expr.args().iter()));
        return result;
    }
    if let Some((b, e)) = power(expr) {
        let mut result = only(Key::None);
        result.extend(nested(&mut [&b, &e].into_iter()));
        return result;
    }
    if expr.is_Add() {
        let mut result: Contractions = Vec::new();
        for (key, terms) in expr.args().iter().flat_map(get_contraction_structure) {
            match result.iter_mut().find(|(k, _)| *k == key) {
                None => result.push((key, terms)),
                Some((_, old)) => match (old, terms) {
                    (Terms::Set(old), Terms::Set(new)) => union(old, new),
                    _ => type_error("unsupported operand type(s) for |="),
                },
            }
        }
        return result;
    }
    if expr.is_cls(C::Piecewise) {
        // FIXME:  No support for Piecewise yet
        return vec![(Key::None, Terms::Piecewise(expr.clone()))];
    }
    if is_function(expr) {
        // Collect non-trivial contraction structures in each argument.
        let mut result = only(Key::None);
        result.extend(nested(&mut expr.args().iter()));
        return result;
    }
    if !has_indexed(expr) {
        return only(Key::None);
    }
    unknown_type(expr)
}

// ---------------------------------------------------------------------------
// functions

/// `TensorProduct.__getitem__(index)`.
pub fn product_getitem(e: &Expr, indices: &[Expr]) -> Expr {
    let mut rest = indices.iter();
    let factors = e.args().iter().map(|arg| {
        if !crate::matrices::expressions::is_matrix(arg) {
            not_ported(format!(
                "indexing a TensorProduct of a {}",
                arg.class_name()
            ));
        }
        let [Some(i), Some(j)] = [rest.next(), rest.next()] else {
            not_ported("indexing a TensorProduct with too few indices");
        };
        crate::matrices::expressions::getitem(arg, i, j)
    });
    crate::mul::mul(factors.collect())
}

/// `TensorProduct(*args, evaluate=evaluate)`.
pub fn tensor_product(args: Vec<Expr>, evaluate: bool) -> Expr {
    if !evaluate {
        return raw(C::TensorProduct, args);
    }
    let (other, args): (Vec<Expr>, Vec<Expr>) = args
        .into_iter()
        .partition(crate::matrices::expressions::is_matrix_expr);
    let coeff = array_free_product(&args);
    if other.is_empty() {
        return coeff;
    }
    let one = coeff == s::one();
    let args = (!one).then_some(coeff).into_iter().chain(other);
    // flatten(obj)
    let args = args.flat_map(|a| match a.cls() {
        C::TensorProduct => a.args().to_vec(),
        _ => vec![a],
    });
    raw(C::TensorProduct, args.collect())
}

/// `scalar*tensorproduct(*arrays)`, without arrays.
fn array_free_product(args: &[Expr]) -> Expr {
    args.iter().fold(s::one(), |scalar, arg| {
        if arg.as_mat().is_some() || !arg.is_a(Tag::Expr) && !arg.is_a(Tag::Boolean) {
            not_ported(format!("TensorProduct of a {}", arg.class_name()));
        }
        ops::mul(&scalar, arg)
    })
}

/// `_hashable_content` of `Indexed` and `IndexedBase` after the args:
/// `sorted(self.assumptions0.items())`.
pub(crate) fn sorted_assumptions(e: &Expr) -> Vec<(&'static str, bool)> {
    let mut items: Vec<_> = e
        .assumptions_kb()
        .items(false)
        .into_iter()
        .filter_map(|(f, v)| Some((f.name(), v?)))
        .collect();
    items.sort();
    items
}
