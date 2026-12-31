//! `sympy.tensor.array.expressions`: arrays that are not written out.
//!
//! | here | SymPy |
//! |---|---|
//! | this module | `ArraySymbol`, `ArrayElement`, `ZeroArray`, `OneArray`, `Reshape`, `ArrayElementwiseApplyFunc`, `get_rank`, `get_shape`, `as_explicit` |
//! | [`classes`] | `ArrayTensorProduct`, `ArrayAdd`, `PermuteDims`, `ArrayDiagonal`, `ArrayContraction` |
//! | [`editor`] | `_EditArrayContraction` |
//! | [`indexed`] | `from_array_to_indexed`, `from_indexed_to_array` |
//! | [`from_matrix`] | `from_matrix_to_array` |
//! | [`to_matrix`] | `from_array_to_matrix` |
//! | [`derive`] | `arrayexpr_derivatives` |
//!
//! Every node has just the args SymPy's has: what the constructors store
//! beside them (`_shape`, `_subranks`, ...) is worked out when asked for. Axes
//! are `i64`, groups of axes lists of them.
//!
//! The functions with SymPy's class names in snake case (`tensor_product`,
//! `contraction`, ...) are `_array_tensor_product`, `_array_contraction`, ...:
//! they put the expression in canonical form. Those named `..._node` are the
//! constructors, which do not.

pub mod classes;
pub mod derive;
pub mod editor;
pub mod from_matrix;
pub mod indexed;
pub(crate) mod routes;
pub mod to_matrix;

use crate::construct::raw;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::{call, lambda};
use crate::generated::{ClassId as C, Tag};
use crate::matrices::expressions as mat;
use crate::numbers::s;
use crate::ops;
use crate::parsing::pyobj::Obj;
use crate::parsing::{eval, has_attribute};
use crate::symbol;

use super::{NDimArray, arrayop, is_array};

pub use classes::*;

/// Groups of axes.
pub type Groups = Vec<Vec<i64>>;

pub(super) fn tuple(v: Vec<Expr>) -> Expr {
    crate::containers::tuple(v)
}

pub(super) fn int(i: i64) -> Expr {
    Expr::integer(i)
}

pub(super) fn ints(v: &[i64]) -> Expr {
    tuple(v.iter().map(|i| int(*i)).collect())
}

pub(super) fn is_one(e: &Expr) -> bool {
    e.is_cls(C::One)
}

/// `isinstance(e, _ArrayExpr)`.
pub fn is_array_expr(e: &Expr) -> bool {
    matches!(e.cls(), C::ArraySymbol | C::ZeroArray | C::OneArray)
}

/// `isinstance(e, _CodegenArrayAbstract)`.
pub fn is_codegen(e: &Expr) -> bool {
    matches!(
        e.cls(),
        C::ArrayTensorProduct
            | C::ArrayAdd
            | C::PermuteDims
            | C::ArrayDiagonal
            | C::ArrayContraction
            | C::ArrayElementwiseApplyFunc
            | C::Reshape
    )
}

/// `isinstance(e, (ZeroArray, ZeroMatrix))`.
pub(super) fn is_zero(e: &Expr) -> bool {
    e.is_cls(C::ZeroArray) || mat::is_zero_matrix(e)
}

/// `isinstance(e, (_ArrayExpr, _CodegenArrayAbstract, MatrixSymbol))`.
pub(crate) fn is_symbolic(e: &Expr) -> bool {
    is_array_expr(e) || is_codegen(e) || e.is_cls(C::MatrixSymbol)
}

/// `v[i]` of a Python tuple.
pub(super) fn at<T: Clone>(v: &[T], i: i64) -> T {
    let k = if i < 0 { i + v.len() as i64 } else { i };
    match usize::try_from(k).ok().and_then(|k| v.get(k)) {
        Some(x) => x.clone(),
        None => raise(ErrorKind::IndexError, "tuple index out of range"),
    }
}

/// `[sum(v[:0]), sum(v[:1]), ...]`: `accumulate([0] + v)`.
pub(super) fn cumulative(v: &[i64]) -> Vec<i64> {
    let mut out = vec![0];
    for i in v {
        out.push(out[out.len() - 1] + i);
    }
    out
}

/// `sorted(v)` of a list that must not have a `None`.
pub(super) fn no_none(v: Vec<Option<i64>>) -> Vec<i64> {
    v.into_iter()
        .map(|i| {
            i.unwrap_or_else(|| {
                raise(
                    ErrorKind::TypeError,
                    "'<' not supported between instances of 'NoneType' and 'int'",
                )
            })
        })
        .collect()
}

/// The axes in a `Tuple` of Integers.
pub fn axes(e: &Expr) -> Vec<i64> {
    e.args()
        .iter()
        .map(|i| {
            i.as_int()
                .and_then(|i| i.as_i64())
                .unwrap_or_else(|| not_ported("an axis that is no integer"))
        })
        .collect()
}

pub(crate) fn attribute_error(e: &Expr, name: &str) -> ! {
    raise(
        ErrorKind::AttributeError,
        format!("'{}' object has no attribute '{name}'", e.class_name()),
    )
}

// ---------------------------------------------------------------------------
// ranks and shapes

/// `get_shape(e)`: `e.shape`, `()` for what has none, `None` for an
/// `IndexedBase` without a shape and what is made of it.
pub fn get_shape(e: &Expr) -> Option<Vec<Expr>> {
    let groups = || -> Groups { e.args()[1..].iter().map(axes).collect() };
    let free = |v: &[Expr], groups: &Groups| -> Vec<Expr> {
        let free = |i: &usize| !groups.iter().any(|g| g.contains(&(*i as i64)));
        (0..v.len()).filter(free).map(|i| v[i].clone()).collect()
    };
    match e.cls() {
        C::ArraySymbol => Some(e.arg(1).args().to_vec()),
        C::ZeroArray | C::OneArray => Some(e.args().to_vec()),
        C::ArrayTensorProduct => {
            let shapes: Option<Vec<_>> = e.args().iter().map(get_shape).collect();
            Some(shapes?.concat())
        }
        C::ArrayAdd => {
            let shapes: Option<Vec<_>> = e.args().iter().map(get_shape).collect();
            shapes?.into_iter().next()
        }
        C::PermuteDims => {
            let shape = get_shape(e.arg(0))?;
            let p = e.arg(1).permutation().expect("a Permutation");
            Some((0..shape.len()).map(|i| shape[p[i]].clone()).collect())
        }
        C::ArrayDiagonal => {
            let (shape, groups) = (get_shape(e.arg(0))?, groups());
            let mut out = free(&shape, &groups);
            out.extend(groups.iter().map(|g| at(&shape, g[0])));
            Some(out)
        }
        C::ArrayContraction => Some(free(&get_shape(e.arg(0))?, &groups())),
        C::ArrayElementwiseApplyFunc => shape(e.arg(1)),
        C::Reshape => Some(e.arg(1).args().to_vec()),
        C::IndexedBase => crate::tensor::indexed::base_shape(e).map(|t| t.args().to_vec()),
        C::Indexed => Some(crate::tensor::indexed::shape(e).args().to_vec()),
        C::ArrayDerivative | C::ArrayComprehension | C::TensorProduct => {
            Some(crate::tensor::functions::shape(e))
        }
        _ if mat::is_matrix(e) => {
            let (r, c) = mat::shape(e);
            Some(vec![r, c])
        }
        _ if is_array(e) => Some(e.arg(1).args().to_vec()),
        _ if has_attribute(e, "shape") => not_ported(format!("the shape of a {}", e.class_name())),
        _ => Some(vec![]),
    }
}

/// `e.shape`.
pub fn shape(e: &Expr) -> Option<Vec<Expr>> {
    if !has_attribute(e, "shape") {
        attribute_error(e, "shape");
    }
    get_shape(e)
}

/// A shape that something is asked of: `None` raises.
pub(super) fn known(shape: Option<Vec<Expr>>) -> Vec<Expr> {
    shape.unwrap_or_else(|| raise(ErrorKind::TypeError, "'NoneType' object is not iterable"))
}

/// `get_shape(e)` as a list.
pub(super) fn dims(e: &Expr) -> Vec<Expr> {
    known(get_shape(e))
}

/// `get_rank(e)`.
pub fn get_rank(e: &Expr) -> i64 {
    match e.cls() {
        C::MatrixElement => 2,
        C::Indexed => crate::tensor::indexed::rank(e) as i64,
        C::IndexedBase => get_shape(e).map_or(-1, |s| s.len() as i64),
        _ if mat::is_matrix(e) => 2,
        _ => match get_shape(e) {
            Some(s) => s.len() as i64,
            None => raise(
                ErrorKind::TypeError,
                "object of type 'NoneType' has no len()",
            ),
        },
    }
}

/// `e.subranks` of an array expression.
pub fn subranks(e: &Expr) -> Vec<i64> {
    match e.cls() {
        C::ArrayTensorProduct => e.args().iter().map(get_rank).collect(),
        C::ArrayAdd | C::PermuteDims => vec![get_rank(e.arg(0))],
        C::ArrayDiagonal | C::ArrayContraction => get_subranks(e.arg(0)),
        C::ArrayElementwiseApplyFunc => get_subranks(e.arg(1)),
        // (Reshape does not set it)
        _ if is_codegen(e) => attribute_error(e, "_subranks"),
        _ => attribute_error(e, "subranks"),
    }
}

/// `_get_subranks(e)`.
pub(super) fn get_subranks(e: &Expr) -> Vec<i64> {
    if is_codegen(e) {
        subranks(e)
    } else {
        vec![get_rank(e)]
    }
}

/// `_get_subrank(e)`.
pub(super) fn get_subrank(e: &Expr) -> i64 {
    get_subranks(e).iter().sum()
}

/// `_get_mapping_from_subranks(subranks)`: `(arg, axis of it)` for each axis.
pub(super) fn mapping(subranks: &[i64]) -> Vec<(usize, usize)> {
    subranks
        .iter()
        .enumerate()
        .flat_map(|(i, r)| (0..(*r).max(0) as usize).map(move |j| (i, j)))
        .collect()
}

/// `mapping[j]`.
pub(super) fn mapped(m: &[(usize, usize)], j: i64) -> (usize, usize) {
    match usize::try_from(j).ok().and_then(|j| m.get(j)) {
        Some(x) => *x,
        None => raise(ErrorKind::KeyError, j.to_string()),
    }
}

// ---------------------------------------------------------------------------
// the classes that are Exprs

/// `ArraySymbol(symbol, shape)`.
pub fn array_symbol(symbol: &Expr, shape: Vec<Expr>) -> Expr {
    raw(C::ArraySymbol, vec![symbol.clone(), tuple(shape)])
}

/// `ZeroArray(*shape)`.
pub fn zero_array(shape: Vec<Expr>) -> Expr {
    if shape.is_empty() {
        return s::zero();
    }
    raw(C::ZeroArray, shape)
}

/// `OneArray(*shape)`.
pub fn one_array(shape: Vec<Expr>) -> Expr {
    if shape.is_empty() {
        return s::one();
    }
    raw(C::OneArray, shape)
}

/// `ArrayElement(name, indices)`.
pub fn array_element(name: &Expr, indices: &[Expr]) -> Expr {
    check_shape(name, indices);
    raw(C::ArrayElement, vec![name.clone(), tuple(indices.to_vec())])
}

/// `ArrayElement._check_shape(name, indices)`.
fn check_shape(name: &Expr, indices: &[Expr]) {
    let holds = |e: Expr| e == s::true_();
    if has_attribute(name, "shape") {
        let Some(shape) = get_shape(name) else {
            raise(
                ErrorKind::TypeError,
                "object of type 'NoneType' has no len()",
            )
        };
        if indices.len() != shape.len() {
            raise(
                ErrorKind::IndexError,
                "number of indices does not match shape of the array",
            );
        }
        if indices
            .iter()
            .zip(&shape)
            .any(|(i, s)| holds(ops::ge(i, s)))
        {
            raise(ErrorKind::ValueError, "shape is out of bounds");
        }
    }
    if indices.iter().any(|i| holds(ops::lt(i, &s::zero()))) {
        raise(ErrorKind::ValueError, "shape contains negative values");
    }
}

/// `e[indices]` for an `_ArrayExpr`.
pub fn getitem(e: &Expr, indices: &[Expr]) -> Expr {
    check_shape(e, indices);
    match e.cls() {
        C::ZeroArray => s::zero(),
        C::OneArray => s::one(),
        _ => array_element(e, indices),
    }
}

/// `ArrayElement._eval_derivative(s)`.
pub(crate) fn element_derivative(e: &Expr, v: &Expr) -> Expr {
    if !v.is_cls(C::ArrayElement) {
        return s::zero();
    }
    if v == e {
        return s::one();
    }
    if v.arg(0) != e.arg(0) {
        return s::zero();
    }
    let pairs = e.arg(1).args().iter().zip(v.arg(1).args());
    crate::mul::mul(
        pairs
            .map(|(i, j)| call(C::KroneckerDelta, vec![i.clone(), j.clone()]))
            .collect(),
    )
}

/// `Reshape(e, shape)`.
pub fn reshape(e: &Expr, shape: Vec<Expr>) -> Expr {
    let total = crate::mul::mul(known(self::shape(e)));
    if crate::relational::equality(&total, &crate::mul::mul(shape.clone())) == s::false_() {
        raise(ErrorKind::ValueError, "shape mismatch");
    }
    raw(C::Reshape, vec![e.clone(), tuple(shape)])
}

/// `Lambda(d, f(d))` for a function `f`, given what it makes of a symbol.
pub(crate) fn lambda_of(f: impl FnOnce(&Expr) -> Expr) -> Expr {
    let d = symbol::dummy(Some("d"), &[]);
    lambda::lambda(&d, &f(&d))
}

/// `type(e)(d)` for an `e` that is a function of something.
pub(super) fn same_function(e: &Expr, d: &Expr) -> Expr {
    match e.undef_data() {
        Some(u) => crate::functions::call_undefined_with(u, vec![d.clone()], None),
        None => call(e.cls(), vec![d.clone()]),
    }
}

/// `ArrayElementwiseApplyFunc(function, element)`, the function a Lambda.
pub fn elementwise(function: &Expr, element: &Expr) -> Expr {
    raw(
        C::ArrayElementwiseApplyFunc,
        vec![function.clone(), element.clone()],
    )
}

/// `e._get_function_fdiff()`, as the Lambda the constructors make of it.
pub(crate) fn function_fdiff(function: &Expr) -> Expr {
    let d = symbol::dummy(Some("d"), &[]);
    let fdiff = lambda::call(function, std::slice::from_ref(&d)).diff(&d);
    if fdiff.is_a(Tag::Function) {
        lambda_of(|d| same_function(&fdiff, d))
    } else {
        lambda::lambda(&d, &fdiff)
    }
}

// ---------------------------------------------------------------------------
// writing out

/// `e.as_explicit()` for what has it, `e` for the others.
pub(super) fn explicit_or_same(e: &Expr) -> Obj {
    if has_attribute(e, "as_explicit") {
        as_explicit(e)
    } else {
        Obj::Expr(e.clone())
    }
}

fn numeric_shape(e: &Expr, message: &str) -> Vec<Obj> {
    let shape = dims(e);
    if !shape.iter().all(Expr::is_Integer) {
        raise(ErrorKind::ValueError, message);
    }
    shape.into_iter().map(Obj::Expr).collect()
}

/// `e.as_explicit()`: an array, or a number.
pub fn as_explicit(e: &Expr) -> Obj {
    use super::Class;
    const SYMBOLIC: &str = "Cannot return explicit form for symbolic shape.";
    let groups = || -> Groups { e.args()[1..].iter().map(axes).collect() };
    match e.cls() {
        C::ArraySymbol => {
            let shape = numeric_shape(e, "cannot express explicit array with symbolic shape");
            let lists: Vec<Vec<i64>> = shape
                .iter()
                .map(|n| (0..eval::index(n).and_then(|n| n.as_i64()).unwrap_or(0)).collect())
                .collect();
            let items: Vec<Obj> = super::choices(&lists)
                .into_iter()
                .map(|i| {
                    let i: Vec<Expr> = i.into_iter().map(int).collect();
                    Obj::Expr(getitem(e, &i))
                })
                .collect();
            NDimArray::new(Class::DENSE, Some(&Obj::list(items)), None)
                .reshape(shape)
                .into_obj()
        }
        C::ZeroArray => NDimArray::zeros(Class::DENSE, numeric_shape(e, SYMBOLIC)).into_obj(),
        C::OneArray => {
            let shape = numeric_shape(e, SYMBOLIC);
            let n = crate::mul::mul(e.args().to_vec());
            let n = n.as_int().and_then(|n| n.as_usize()).unwrap_or(0);
            let items = vec![Obj::Expr(s::one()); n];
            NDimArray::new(Class::DENSE, Some(&Obj::list(items)), None)
                .reshape(shape)
                .into_obj()
        }
        C::ArrayTensorProduct => {
            let args: Vec<Obj> = e.args().iter().map(explicit_or_same).collect();
            arrayop::tensorproduct(&args)
        }
        C::ArrayAdd => {
            let mut args = e.args().iter().map(explicit_or_same);
            let first = args.next().expect("an addend");
            args.fold(first, |a, b| {
                eval::binop(crate::parsing::ast::Kind::Add, &a, &b)
            })
        }
        C::PermuteDims => {
            let p = e.arg(1).permutation().expect("a Permutation");
            arrayop::permutedims(&explicit_or_same(e.arg(0)), p)
        }
        C::ArrayDiagonal => arrayop::tensordiagonal(&explicit_or_same(e.arg(0)), &groups()),
        C::ArrayContraction => arrayop::tensorcontraction(&explicit_or_same(e.arg(0)), &groups()),
        C::ArrayElementwiseApplyFunc => {
            let f = e.arg(0);
            let x = explicit_or_same(e.arg(1));
            let g = |x: &Expr| lambda::call(f, std::slice::from_ref(x));
            if let Some(m) = crate::parsing::matobj::matrix(&x) {
                return crate::parsing::matobj::wrap(m.applyfunc(&mut |x| g(x)));
            }
            match NDimArray::of(&x) {
                Some(a) => a
                    .applyfunc(&mut |x| Obj::Expr(g(&eval::sympify_expr(x))))
                    .into_obj(),
                None => not_ported("ArrayElementwiseApplyFunc.as_explicit of no array"),
            }
        }
        C::Reshape => {
            let shape: Vec<Obj> = e.arg(1).args().iter().cloned().map(Obj::Expr).collect();
            let x = explicit_or_same(e.arg(0));
            match (NDimArray::of(&x), crate::parsing::matobj::matrix(&x)) {
                (Some(a), _) => a.reshape(shape).into_obj(),
                (_, Some(_)) => NDimArray::new(Class::DENSE, Some(&x), None)
                    .reshape(shape)
                    .into_obj(),
                _ if x.as_expr().is_some_and(mat::is_matrix) => Obj::Expr(e.clone()),
                _ => raise(
                    ErrorKind::AttributeError,
                    format!(
                        "'{}' object has no attribute 'reshape'",
                        eval::type_name(&x)
                    ),
                ),
            }
        }
        _ if mat::is_matrix(e) => crate::parsing::matobj::wrap(mat::as_explicit(e)),
        _ => attribute_error(e, "as_explicit"),
    }
}

// ---------------------------------------------------------------------------
// doit, and rebuilding from args

/// `e.doit(**hints)` for a `_CodegenArrayAbstract`.
pub(crate) fn doit(e: &Expr, hints: &crate::functions::Hints) -> Expr {
    let deep = mat::is_deep(hints);
    if e.is_cls(C::Reshape) {
        let shape = e.arg(1).args().to_vec();
        let x = if deep {
            e.arg(0).doit(hints)
        } else {
            e.arg(0).clone()
        };
        if is_array(&x) {
            let shape: Vec<Obj> = shape.into_iter().map(Obj::Expr).collect();
            return NDimArray::of_expr(&x)
                .expect("an array")
                .reshape(shape)
                .to_expr();
        }
        if x.as_mat().is_some() {
            not_ported("Reshape.doit of an explicit matrix");
        }
        return reshape(&x, shape);
    }
    let e = if deep {
        rebuild(
            e.cls(),
            &e.args().iter().map(|a| a.doit(hints)).collect::<Vec<_>>(),
        )
    } else {
        e.clone()
    };
    canonicalize(&e)
}

/// `cls(*args)`.
pub(crate) fn rebuild(cls: C, args: &[Expr]) -> Expr {
    let missing = || -> ! {
        let name = crate::generated::CLASSES[cls as usize].name;
        raise(
            ErrorKind::TypeError,
            format!("{name}.__new__() got the wrong number of arguments"),
        )
    };
    let groups = |v: &[Expr]| -> Groups { v.iter().map(axes).collect() };
    match (cls, args) {
        (C::ZeroArray, _) => zero_array(args.to_vec()),
        (C::OneArray, _) => one_array(args.to_vec()),
        (C::ArrayTensorProduct, _) => tensor_product_node(args.to_vec()),
        (C::ArrayAdd, _) => array_add_node(args.to_vec()),
        (C::ArraySymbol, [n, shape]) if shape.is_cls(C::Tuple) => {
            array_symbol(n, shape.args().to_vec())
        }
        (C::ArrayElement, [n, i]) if i.is_cls(C::Tuple) => array_element(n, i.args()),
        (C::Reshape, [e, shape]) if shape.is_cls(C::Tuple) => reshape(e, shape.args().to_vec()),
        (C::PermuteDims, [e, p]) if p.permutation().is_some() => {
            permute_dims_node(e, p.permutation().expect("one"))
        }
        (C::ArrayElementwiseApplyFunc, [f, e]) if f.is_cls(C::Lambda) => elementwise(f, e),
        (C::ArrayDiagonal, [e, v @ ..]) => diagonal_node(e, &groups(v), false),
        (C::ArrayContraction, [e, v @ ..]) => contraction_node(e, &groups(v)),
        (
            C::ArraySymbol
            | C::ArrayElement
            | C::Reshape
            | C::PermuteDims
            | C::ArrayElementwiseApplyFunc,
            [_, _],
        ) => not_ported("an array expression with these args"),
        _ => missing(),
    }
}
