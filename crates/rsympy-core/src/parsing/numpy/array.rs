//! `numpy.ndarray` and `numpy.matrix` as objects: how Python values become
//! arrays and arrays become Python values, their attributes, methods,
//! operators and items.

use std::any::Any;
use std::cell::RefCell;
use std::rc::Rc;

use rsympy_num::Int;
use rsympy_numpy::{self as np, Along, DType, NdArray, Operand, Scalar};

use super::item::{self, Item};
use super::{Nd, dtype, functions, got, type_error};
use crate::error::{ErrorKind, not_ported, raise};
use crate::parsing::ast::Kind;
use crate::parsing::eval::{self, Args, type_name};
use crate::parsing::ext::PyObject;
use crate::parsing::pyobj::Obj;
use crate::parsing::{dispatch, matobj};
use crate::plotting::array as recorded;

/// An array. Those that share their numbers do so inside [`NdArray`].
pub(crate) struct Array {
    /// (`resize` changes the shape of the object)
    nd: RefCell<Nd>,
    /// `numpy.matrix`: two dimensions, and `*` is the product of matrices.
    pub matrix: bool,
}

pub(in crate::parsing) fn object(nd: Nd) -> Obj {
    Obj::Py(Rc::new(Array {
        nd: RefCell::new(nd),
        matrix: false,
    }))
}

/// `numpy.matrix`.
pub(super) fn matrix(nd: &Nd) -> Obj {
    let nd = match nd.ndim() {
        0 | 1 => got(nd.reshape(&[1, -1])),
        2 => nd.clone(),
        _ => raise(ErrorKind::ValueError, "matrix must be 2-dimensional"),
    };
    Obj::Py(Rc::new(Array {
        nd: RefCell::new(nd),
        matrix: true,
    }))
}

/// What a function gives: numbers for an array of no dimension.
pub(in crate::parsing) fn to_obj(nd: Nd) -> Obj {
    if nd.ndim() == 0 {
        return first(&nd);
    }
    object(nd)
}

/// Item 0 as an object of numpy's.
pub(super) fn first(nd: &Nd) -> Obj {
    match &*nd.items() {
        np::Buf::Object(v) => v[0].0.clone(),
        items => item::scalar(nd.dtype(), items.number(nd.dtype(), 0).expect("a number")),
    }
}

/// The items in order, as numpy's numbers or (`python`) as `tolist` has them.
pub(in crate::parsing) fn flat(nd: &Nd, python: bool) -> Vec<Obj> {
    let t = nd.dtype();
    let items = nd.items();
    // (an object with its number)
    rsympy_num::limit::before_items(nd.size(), if python { 32 } else { 160 }, String::new);
    (0..nd.size())
        .map(|i| match &*items {
            np::Buf::Object(v) => v[i].0.clone(),
            items => {
                let x = items.number(t, i).expect("a number");
                if python {
                    item::python(x)
                } else {
                    item::scalar(t, x)
                }
            }
        })
        .collect()
}

/// The array that an object is.
pub(crate) fn given(o: &Obj) -> Option<Nd> {
    match o {
        Obj::Py(p) => p.as_any().downcast_ref::<Array>().map(Array::nd),
        Obj::Inst(_) => Some(of_recorded(recorded::NdArray::read(o)?)),
        _ => None,
    }
}

pub(super) fn of_recorded(a: recorded::NdArray) -> Nd {
    match a.data {
        recorded::Data::B(v) => NdArray::bools(a.shape, v),
        recorded::Data::I(v) => NdArray::ints(a.shape, v),
        recorded::Data::F(v) => NdArray::floats(a.shape, v),
        recorded::Data::C(v) => NdArray::new(a.shape, np::COMPLEX128, np::Buf::Complex(v)),
    }
}

fn is_numpy_matrix(o: &Obj) -> bool {
    matches!(o, Obj::Py(p) if p.as_any().downcast_ref::<Array>().is_some_and(|a| a.matrix))
}

/// The items of what numpy takes for a sequence.
fn sequence(o: &Obj) -> Option<Vec<Obj>> {
    match o {
        Obj::List(v) => Some(v.borrow().clone()),
        Obj::Tuple(v) => Some(v.to_vec()),
        Obj::PyRange(..) | Obj::Array(_) => Some(dispatch::iterate(o)),
        // (Tuple and the N-dim arrays have `__len__` and `__getitem__`)
        Obj::Expr(e)
            if e.is_cls(crate::generated::ClassId::Tuple)
                || e.class_name().ends_with("NDimArray") =>
        {
            Some(dispatch::iterate(o))
        }
        o if matobj::is_matrix(o) => {
            let shape = dispatch::attribute(o, "shape");
            let [Obj::Int(rows), Obj::Int(cols)] = &*dispatch::iterate(&shape) else {
                return None;
            };
            let (rows, cols) = (rows.as_i64()?, cols.as_i64()?);
            let int = |i: i64| Obj::Int(Int::from(i));
            Some(
                (0..rows)
                    .map(|i| {
                        let row = (0..cols)
                            .map(|j| eval::subscript(o, &Obj::tuple(vec![int(i), int(j)])));
                        Obj::list(row.collect())
                    })
                    .collect(),
            )
        }
        o if let Some(a) = given(o) => (a.ndim() > 0).then(|| items_of(&a)),
        _ => None,
    }
}

/// `list(a)`.
fn items_of(a: &Nd) -> Vec<Obj> {
    match a.ndim() {
        0 => type_error("iteration over a 0-d array"),
        1 => flat(a, false),
        _ => got(a.rows()).into_iter().map(object).collect(),
    }
}

/// The numbers of a list or tuple of floats.
fn all_floats(o: &Obj) -> Option<Vec<f64>> {
    let all = |v: &[Obj]| -> Option<Vec<f64>> {
        item::any_float(v.first()?)?;
        v.iter().map(item::any_float).collect()
    };
    match o {
        Obj::List(v) => all(&v.borrow()),
        Obj::Tuple(v) => all(v),
        _ => None,
    }
}

/// `numpy.asarray(o, dtype)`.
pub(in crate::parsing) fn asarray(o: &Obj, to: Option<DType>) -> Nd {
    if let Some(a) = given(o) {
        return match to {
            Some(t) => got(a.as_type(t)),
            None => a,
        };
    }
    if matches!(to, None | Some(np::FLOAT64))
        && let Some(v) = all_floats(o)
    {
        return NdArray::floats(vec![v.len()], v);
    }
    if let Some((t, x)) = item::number(o)
        && to != Some(DType::Object)
    {
        let a = NdArray::scalar(t, x);
        return match to {
            // (Python's number has to fit)
            Some(to) if item::numpy_number(o).is_none() => {
                NdArray::scalar(to, got(to.cast(x, true)))
            }
            Some(to) => got(a.as_type(to)),
            None => a,
        };
    }
    // (`MatrixExpr.__array__` is that of `as_explicit()`)
    if let Obj::Expr(e) = o
        && !matobj::is_matrix(o)
        && e.is_instance("sympy.matrices.expressions.matexpr.MatrixExpr")
    {
        return asarray(&dispatch::method(o, "as_explicit", vec![], vec![]), to);
    }
    if let Obj::Inst(_) = o
        && super::has(o, "__array__")
    {
        return asarray(&dispatch::method(o, "__array__", vec![], vec![]), to);
    }
    // (an ndarray of SymPy objects)
    let to = to.or_else(|| matobj::is_matrix(o).then_some(DType::Object));
    let mut shape = vec![];
    let mut level = vec![o.clone()];
    loop {
        let parts: Vec<Option<Vec<Obj>>> = level.iter().map(sequence).collect();
        let lengths: Vec<Option<usize>> = parts.iter().map(|p| p.as_ref().map(Vec::len)).collect();
        match lengths.first() {
            None => break,
            Some(None) if lengths.iter().all(Option::is_none) => break,
            Some(Some(n)) if lengths.iter().all(|m| *m == Some(*n)) => {
                shape.push(*n);
                level = parts.into_iter().flatten().flatten().collect();
            }
            _ if to == Some(DType::Object) => break,
            _ => raise(
                ErrorKind::ValueError,
                format!(
                    "setting an array element with a sequence. The requested array has an inhomogeneous shape after {} dimensions. The detected shape was {} + inhomogeneous part.",
                    shape.len(),
                    shape_text(&shape)
                ),
            ),
        }
        if level.is_empty() {
            break;
        }
    }
    if level
        .iter()
        .any(|x| matches!(x, Obj::Str(_) | Obj::Bytes(_)))
        && to != Some(DType::Object)
    {
        not_ported("an array of strings");
    }
    // (`float(None)` is an error, but in an array it is a nan)
    let to_float = matches!(to, Some(DType::Float(_)));
    let number = |o: &Obj| match o {
        Obj::None if to_float => Some((np::FLOAT64, Scalar::Float(f64::NAN))),
        // (an array of no dimension)
        Obj::Py(_) => given(o)
            .filter(|a| a.ndim() == 0)
            .and_then(|a| item::number(&first(&a))),
        o => item::number(o),
    };
    let numbers: Option<Vec<(DType, Scalar)>> = level.iter().map(number).collect();
    match (numbers, to) {
        (Some(v), to) if to != Some(DType::Object) => {
            let t = to.unwrap_or_else(|| {
                let types = v.iter().map(|(t, _)| *t);
                types.reduce(DType::promote).unwrap_or(np::FLOAT64)
            });
            if t == DType::Object {
                return NdArray::objects(shape, item::objects(level));
            }
            let v = v
                .into_iter()
                .zip(&level)
                .map(|((_, x), o)| got(t.cast(x, item::numpy_number(o).is_none())))
                .collect();
            NdArray::new(shape, t, np::Buf::of(t, v))
        }
        (_, to) => {
            let a = NdArray::objects(shape, item::objects(level));
            match to {
                None | Some(DType::Object) => a,
                Some(t) => got(a.astype(t)),
            }
        }
    }
}

/// `(2, 3)`, `(2,)`.
pub(in crate::parsing) fn shape_text(shape: &[usize]) -> String {
    match shape {
        [n] => format!("({n},)"),
        v => {
            let all: Vec<String> = v.iter().map(usize::to_string).collect();
            format!("({})", all.join(", "))
        }
    }
}

/// An argument of a function that works item by item.
pub(super) fn operand(o: &Obj) -> Operand<Item> {
    if let Some(a) = given(o) {
        return Operand::array(a);
    }
    if item::numpy_number(o).is_none()
        && let Some((_, x)) = item::number(o)
    {
        return Operand::python(x);
    }
    Operand::array(asarray(o, None))
}

pub(super) fn is_array(o: &Obj) -> bool {
    given(o).is_some()
}

/// The function of numpy's for an operator.
fn function_of(op: Kind) -> Option<&'static str> {
    Some(match op {
        Kind::Add => "add",
        Kind::Sub => "subtract",
        Kind::Mult => "multiply",
        Kind::Div => "divide",
        Kind::FloorDiv => "floor_divide",
        Kind::Mod => "remainder",
        Kind::Pow => "power",
        Kind::MatMult => "matmul",
        Kind::BitAnd => "bitwise_and",
        Kind::BitOr => "bitwise_or",
        Kind::BitXor => "bitwise_xor",
        Kind::LShift => "left_shift",
        Kind::RShift => "right_shift",
        Kind::Eq => "equal",
        Kind::NotEq => "not_equal",
        Kind::Lt => "less",
        Kind::LtE => "less_equal",
        Kind::Gt => "greater",
        Kind::GtE => "greater_equal",
        _ => return None,
    })
}

/// `a op b` of what numpy makes arrays of.
pub(in crate::parsing) fn binop_as_arrays(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    let name = function_of(op)?;
    Some(to_obj(got(np::apply(name, &[operand(a), operand(b)]))))
}

/// `a op b` with an array or a number of numpy's, where numpy works it out.
pub(super) fn binop(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    let name = function_of(op)?;
    let (x, y) = (is_array(a), is_array(b));
    if !x && !y {
        // (mpmath takes the number for Python's)
        let mp = |o: &Obj| matches!(o, Obj::Inst(i) if i.path().starts_with("mpmath."));
        if mp(a) || mp(b) {
            let python =
                |o: &Obj| item::numpy_number(o).map_or_else(|| o.clone(), |(_, x)| item::python(x));
            let ours = item::numpy_number(a).or_else(|| item::numpy_number(b));
            let (a, b) = (python(a), python(b));
            return ours.map(|_| {
                if name.contains("equal") || matches!(name, "less" | "greater") {
                    eval::compare_op(op, &a, &b)
                } else {
                    eval::binop(op, &a, &b)
                }
            });
        }
        let list = |o: &Obj| matches!(o, Obj::List(_) | Obj::Tuple(_));
        let ours = |o: &Obj| item::numpy_number(o).is_some();
        if ours(a) && list(b) || list(a) && ours(b) {
            return binop_as_arrays(op, a, b);
        }
        // (`complex.__add__` takes a `float64`, which is a `float`)
        if let (Obj::Complex(..), Some(y)) = (a, item::float64(b)) {
            let b = Obj::Float(y);
            return match op {
                Kind::Add | Kind::Sub | Kind::Mult | Kind::Div | Kind::Pow => {
                    Some(eval::binop(op, a, &b))
                }
                Kind::Eq | Kind::NotEq => Some(eval::compare_op(op, a, &b)),
                _ => binop_as_arrays(op, a, &b),
            };
        }
        // two numbers; one of numpy's next to a SymPy object is Python's
        let numbers = item::number(a).is_some() && item::number(b).is_some();
        let ours = item::numpy_number(a).is_some() || item::numpy_number(b).is_some();
        if !(numbers && ours) {
            return None;
        }
        let name = if name == "matmul" { return None } else { name };
        return Some(to_obj(got(np::apply(name, &[operand(a), operand(b)]))));
    }
    let comparison = matches!(
        op,
        Kind::Eq | Kind::NotEq | Kind::Lt | Kind::LtE | Kind::Gt | Kind::GtE
    );
    // (`__array_priority__` of a matrix of SymPy's is higher)
    if matobj::is_matrix(b) || matobj::is_matrix(a) {
        if comparison {
            // _unify_with_other
            return None;
        }
        return matrix_binop(op, a, b);
    }
    let as_matrix = is_numpy_matrix(a) || is_numpy_matrix(b);
    if as_matrix {
        let (p, q) = (operand(a), operand(b));
        let product = p.array.ndim() > 0 && q.array.ndim() > 0;
        return Some(match op {
            Kind::Mult | Kind::MatMult if product => matrix(&got(np::dot(&p.array, &q.array))),
            Kind::Pow if is_numpy_matrix(a) => {
                let n = eval::index(b).and_then(|n| n.as_i64());
                let n = n.unwrap_or_else(|| type_error("exponent must be an integer"));
                matrix(&got(np::linalg::matrix_power(&p.array, n)))
            }
            _ => matrix(&got(np::apply(name, &[p, q]))),
        });
    }
    if op == Kind::MatMult {
        return Some(to_obj(got(np::matmul(
            &asarray(a, None),
            &asarray(b, None),
        ))));
    }
    let (p, q) = (operand(a), operand(b));
    // (`==` of shapes that do not go together is an error too)
    Some(to_obj(got(np::apply(name, &[p, q]))))
}

/// An array and a matrix of SymPy's: `_coerce_operand` makes a matrix of an
/// array of two dimensions; numpy takes the others item by item.
fn matrix_binop(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    let two = |o: &Obj| given(o).is_none_or(|a| a.ndim() == 2);
    if two(a) && two(b) {
        let as_matrix = |o: &Obj| match given(o) {
            None => o.clone(),
            Some(nd) => {
                let class = dispatch::object("sympy.matrices.immutable.ImmutableDenseMatrix", true);
                let other = if is_array(a) { b } else { a };
                let class = match other {
                    Obj::Matrix(_) => {
                        dispatch::object("sympy.matrices.dense.MutableDenseMatrix", true)
                    }
                    _ => class,
                };
                dispatch::call(&class, vec![object(nd)], vec![])
            }
        };
        if op == Kind::Sub {
            // M - a: self + (-a); a - M: (-self) + a
            let (left, right) = if is_array(a) {
                (eval::unary(Kind::USub, b), a.clone())
            } else {
                (a.clone(), eval::unary(Kind::USub, b))
            };
            return matrix_binop(Kind::Add, &left, &right);
        }
        return Some(eval::binop(op, &as_matrix(a), &as_matrix(b)));
    }
    if is_array(a) {
        type_error("unsupported operand type(s) for a matrix and an array");
    }
    let name = function_of(op)?;
    let left = Operand::array(asarray(a, None));
    Some(to_obj(got(if op == Kind::MatMult {
        np::matmul(&left.array, &asarray(b, None))
    } else {
        np::apply(name, &[left, operand(b)])
    })))
}

pub(super) fn unary(op: Kind, a: &Obj) -> Option<Obj> {
    if !is_array(a) && item::numpy_number(a).is_none() {
        return None;
    }
    let name = match op {
        Kind::USub => "negative",
        Kind::UAdd => "positive",
        Kind::Invert => "invert",
        _ => return None,
    };
    let r = got(np::apply(name, &[operand(a)]));
    Some(if is_numpy_matrix(a) {
        matrix(&r)
    } else {
        to_obj(r)
    })
}

fn small(o: &Obj) -> isize {
    match functions::integer(o).and_then(|i| i.as_i64()) {
        Some(i) => i as isize,
        None => type_error(format!(
            "'{}' object cannot be interpreted as an integer",
            type_name(o)
        )),
    }
}

/// The parts of `a[idx]`.
fn index(idx: &Obj) -> Vec<np::Index<Item>> {
    let one = |o: &Obj| match o {
        Obj::Slice(s) => {
            let part = |o: &Obj| (!matches!(o, Obj::None)).then(|| small(o));
            np::Index::Slice(part(&s.0), part(&s.1), part(&s.2))
        }
        Obj::Ellipsis => np::Index::Ellipsis,
        Obj::None => np::Index::New,
        Obj::Bool(_) => np::Index::Array(asarray(o, None)),
        Obj::List(v) if v.borrow().is_empty() => np::Index::Array(np::zeros(&[0], np::INT64)),
        o if functions::integer(o).is_some() => np::Index::Int(small(o)),
        Obj::List(_) | Obj::Tuple(_) | Obj::PyRange(..) => np::Index::Array(asarray(o, None)),
        o if is_array(o) => np::Index::Array(asarray(o, None)),
        o if item::numpy_number(o).is_some_and(|(t, _)| t == DType::Bool) => {
            np::Index::Array(asarray(o, None))
        }
        _ => raise(
            ErrorKind::IndexError,
            "only integers, slices (`:`), ellipsis (`...`), numpy.newaxis (`None`) and integer or boolean arrays are valid indices",
        ),
    };
    match idx {
        Obj::Tuple(t) => t.iter().map(one).collect(),
        o => vec![one(o)],
    }
}

pub(super) fn subscript(a: &Array, idx: &Obj) -> Obj {
    let parts = index(idx);
    match got(a.nd().get(&parts)) {
        np::Got::Item(r) => first(&r),
        np::Got::Array(r) if a.matrix => {
            // matrix.__getitem__: a column stays one
            let column = r.ndim() == 1
                && matches!(
                    (parts.first(), parts.get(1)),
                    (Some(_), Some(np::Index::Int(_)))
                );
            matrix(&if column { got(r.reshape(&[-1, 1])) } else { r })
        }
        np::Got::Array(r) => object(r),
    }
}

fn axis_of(o: Option<Obj>) -> Option<Vec<isize>> {
    match o {
        None | Some(Obj::None) => None,
        Some(Obj::Tuple(v)) => Some(v.iter().map(small).collect()),
        Some(o) => Some(vec![small(&o)]),
    }
}

pub(super) fn one_axis(o: Option<Obj>) -> Option<isize> {
    o.filter(|o| !matches!(o, Obj::None)).map(|o| small(&o))
}

/// A shape as an argument has it: an integer or a sequence of them.
pub(super) fn shape(o: &Obj) -> Vec<isize> {
    match functions::integer(o) {
        Some(_) => vec![small(o)],
        None => match sequence(o) {
            Some(v) => v.iter().map(small).collect(),
            None => type_error(format!(
                "expected a sequence of integers or a single integer, got '{}'",
                eval::type_name(o)
            )),
        },
    }
}

pub(super) fn sizes(o: &Obj) -> Vec<usize> {
    let one = |n: isize| {
        usize::try_from(n)
            .unwrap_or_else(|_| raise(ErrorKind::ValueError, "negative dimensions are not allowed"))
    };
    let sizes: Vec<usize> = shape(o).into_iter().map(one).collect();
    // (numpy leaves out the lengths that are 0 here)
    let all = sizes.iter().filter(|n| **n > 0);
    if all.fold(8usize, |p, n| p.saturating_mul(*n)) > isize::MAX as usize {
        raise(
            ErrorKind::ValueError,
            "array is too big; `arr.size * arr.dtype.itemsize` is larger than the maximum possible size.",
        );
    }
    sizes
}

pub(super) fn shape_obj(shape: &[usize]) -> Obj {
    Obj::tuple(shape.iter().map(|n| Obj::Int((*n).into())).collect())
}

/// `numpy.name(a, axis=..., keepdims=...)` for the functions that go along a
/// dimension.
pub(super) fn reduction(name: &str, a: &Nd, mut args: Args) -> Option<Obj> {
    let along = |args: &mut Args| {
        let given = args.take("axis").or_else(|| {
            let some = !args.pos.is_empty();
            some.then(|| args.pos.remove(0))
        });
        Along {
            axis: axis_of(given),
            keepdims: args.take("keepdims").is_some_and(|k| k.truthy()),
        }
    };
    let r = match name {
        "sum" | "prod" | "mean" | "std" | "var" => {
            let how = along(&mut args);
            let t = args.take("dtype").and_then(|t| dtype::of(&t));
            let a = &t.map_or_else(|| a.clone(), |t| got(a.as_type(t)));
            let ddof = args.take("ddof").map_or(0.0, |d| functions::float(&d));
            args.no_more_keywords();
            got(match name {
                "sum" => np::sum(a, &how),
                "prod" => np::prod(a, &how),
                "mean" => np::mean(a, &how),
                "std" => np::std(a, &how, ddof),
                _ => np::var(a, &how, ddof),
            })
        }
        "all" | "any" | "max" | "min" | "amax" | "amin" => {
            let how = along(&mut args);
            args.no_more_keywords();
            got(match name {
                "all" => np::all(a, &how),
                "any" => np::any(a, &how),
                "max" | "amax" => np::max_or_min(a, &how, true),
                _ => np::max_or_min(a, &how, false),
            })
        }
        "argmax" | "argmin" => {
            let how = along(&mut args);
            args.no_more_keywords();
            got(np::arg_max_or_min(a, &how, name == "argmax"))
        }
        "cumsum" => {
            let [axis] = args.bind(["axis"], 0);
            got(np::cumsum(a, one_axis(axis)))
        }
        _ => return None,
    };
    Some(to_obj(r))
}

const METHODS: [&str; 42] = [
    "all",
    "any",
    "argmax",
    "argmin",
    "argsort",
    "astype",
    "conj",
    "conjugate",
    "copy",
    "cumsum",
    "diagonal",
    "dot",
    "fill",
    "flatten",
    "item",
    "max",
    "mean",
    "min",
    "nonzero",
    "prod",
    "ravel",
    "repeat",
    "reshape",
    "resize",
    "round",
    "sort",
    "squeeze",
    "std",
    "sum",
    "swapaxes",
    "take",
    "tolist",
    "trace",
    "transpose",
    "var",
    "view",
    "__array__",
    "__iter__",
    "__len__",
    "__getitem__",
    "__float__",
    "__int__",
];

pub(super) const ATTRIBUTES: [&str; 13] = [
    "shape",
    "ndim",
    "size",
    "dtype",
    "T",
    "real",
    "imag",
    "flat",
    "strides",
    "itemsize",
    "nbytes",
    "__class__",
    "__array_priority__",
];

pub(super) fn is_method(name: &str) -> bool {
    // (`__iter__()` is an iterator, which the interpreter makes)
    !name.starts_with("__") && METHODS.contains(&name)
}

pub(super) fn has(name: &str, is_matrix: bool) -> bool {
    METHODS.contains(&name)
        || ATTRIBUTES.contains(&name)
        || is_matrix && matches!(name, "getA" | "getA1")
}

/// An attribute of an array or a number of numpy's.
pub(super) fn attribute(nd: &Nd, is_matrix: bool, name: &str) -> Option<Obj> {
    let again = |r: Nd| if is_matrix { matrix(&r) } else { to_obj(r) };
    let int = |n: usize| Obj::Int(n.into());
    Some(match name {
        "shape" => shape_obj(nd.shape()),
        "ndim" => int(nd.ndim()),
        "size" => int(nd.size()),
        "dtype" => dtype::object(nd.dtype()),
        "T" => again(nd.t()),
        "real" => again(got(np::real(nd))),
        "imag" => again(got(np::imag(nd))),
        "flat" => object(nd.ravel()),
        "itemsize" => int(nd.dtype().itemsize()),
        "nbytes" => int(nd.dtype().itemsize() * nd.size()),
        "strides" => Obj::tuple(
            nd.strides()
                .iter()
                .map(|s| Obj::Int(Int::from(*s as i64)))
                .collect(),
        ),
        "__array_priority__" => Obj::Float(if is_matrix { 10.0 } else { 0.0 }),
        _ => return None,
    })
}

/// `a.name(*args)`; also of numbers.
pub(super) fn method(nd: &Nd, is_matrix: bool, name: &str, mut args: Args) -> Obj {
    let again = |r: Nd| if is_matrix { matrix(&r) } else { to_obj(r) };
    match name {
        "getA" if is_matrix => object(nd.clone()),
        "getA1" if is_matrix => object(nd.ravel()),
        "tolist" => tolist(nd),
        "item" => {
            if args.pos.is_empty() {
                if nd.size() != 1 {
                    raise(
                        ErrorKind::ValueError,
                        "can only convert an array of size 1 to a Python scalar",
                    );
                }
                return flat(nd, true).remove(0);
            }
            let idx = if args.pos.len() == 1 {
                let i = small(&args.pos[0]);
                return flat(nd, true)
                    .get(if i < 0 { i + nd.size() as isize } else { i } as usize)
                    .cloned()
                    .unwrap_or_else(|| raise(ErrorKind::IndexError, "index out of bounds"));
            } else {
                Obj::tuple(args.pos)
            };
            match got(nd.get(&index(&idx))) {
                np::Got::Item(r) => flat(&r, true).remove(0),
                np::Got::Array(_) => type_error("incorrect number of indices for array"),
            }
        }
        "copy" | "view" | "__array__" if args.pos.is_empty() => {
            let r = if name == "copy" {
                nd.copy()
            } else {
                nd.clone()
            };
            if is_matrix && name != "__array__" {
                matrix(&r)
            } else {
                object(r)
            }
        }
        "astype" => {
            let [t, _copy] = args.bind(["dtype", "copy"], 1);
            let t = dtype::of(&t.expect("required")).unwrap_or(np::FLOAT64);
            again(got(nd.astype(t)))
        }
        "flatten" | "ravel" => {
            let [order] = args.bind(["order"], 0);
            let flat = got(reshaped(nd, &[-1], order));
            object(if name == "flatten" { flat.copy() } else { flat })
        }
        "reshape" => {
            let order = args.take("order");
            args.no_more_keywords();
            let to = match &args.pos[..] {
                [one] => shape(one),
                many => many.iter().map(small).collect(),
            };
            let r = got(reshaped(nd, &to, order));
            if is_matrix { matrix(&r) } else { object(r) }
        }
        "transpose" => {
            let axes = match &args.pos[..] {
                [] | [Obj::None] => return again(nd.t()),
                [one] => shape(one),
                many => many.iter().map(small).collect(),
            };
            again(got(nd.transpose(&axes)))
        }
        "swapaxes" => {
            let [i, j] = args
                .bind(["axis1", "axis2"], 2)
                .map(|o| small(&o.expect("required")));
            object(got(nd.swapaxes(i, j)))
        }
        "squeeze" => {
            let [axis] = args.bind(["axis"], 0);
            object(got(nd.squeeze(axis_of(axis).as_deref())))
        }
        "dot" => {
            let [b] = args.bind(["b"], 1);
            to_obj(got(np::dot(nd, &asarray(&b.expect("required"), None))))
        }
        "conj" | "conjugate" => again(got(np::apply("conjugate", &[Operand::array(nd.clone())]))),
        "fill" => {
            let [x] = args.bind(["value"], 1);
            let x = asarray(&x.expect("required"), None);
            got(nd.set(&[np::Index::Ellipsis], &x));
            Obj::None
        }
        "nonzero" => Obj::tuple(np::nonzero(nd).into_iter().map(object).collect()),
        "sort" => {
            args.no_more_keywords();
            got(nd.set(&[np::Index::Ellipsis], &got(np::sort(nd))));
            Obj::None
        }
        "argsort" => object(got(np::argsort(nd))),
        "diagonal" | "trace" => {
            let [k, i, j] = args.bind(["offset", "axis1", "axis2"], 0);
            let axis = |o: Option<Obj>, usual| match o {
                None => usual,
                Some(o) => got(nd.axis(small(&o))) as isize,
            };
            let (i, j) = (axis(i, 0), axis(j, 1));
            let mut order = vec![i, j];
            order.extend((0..nd.ndim() as isize).filter(|n| *n != i && *n != j));
            let turned = match nd.ndim() {
                0 | 1 => nd.clone(),
                _ => got(nd.transpose(&order)),
            };
            let d = got(turned.diagonal(k.map_or(0, |k| small(&k))));
            if name == "trace" {
                to_obj(got(np::sum(&d, &Along::default())))
            } else {
                object(d)
            }
        }
        "round" | "repeat" | "take" => {
            args.pos.insert(0, object(nd.clone()));
            super::call_named(name, args)
        }
        "__len__" => Obj::Int(length(nd).into()),
        "__iter__" => Obj::list(items_of(nd)),
        "__float__" => Obj::Float(to_python(nd, np::FLOAT64).float()),
        "__int__" => item::python(to_python(nd, np::INT64)),
        "is_integer" if nd.ndim() == 0 => {
            let x = nd.number(0).map(Scalar::float);
            Obj::Bool(x.is_some_and(|x| x.is_finite() && x.fract() == 0.0))
        }
        "as_integer_ratio" if nd.ndim() == 0 => {
            dispatch::method(&flat(nd, true).remove(0), name, vec![], vec![])
        }
        _ => match reduction(name, nd, args) {
            Some(o) => o,
            None if name.starts_with('_') || METHODS.contains(&name) => {
                not_ported(format!("ndarray.{name}"))
            }
            None => raise(
                ErrorKind::AttributeError,
                format!("'numpy.ndarray' object has no attribute '{name}'"),
            ),
        },
    }
}

fn length(nd: &Nd) -> usize {
    match nd.shape().first() {
        Some(n) => *n,
        None => type_error("len() of unsized object"),
    }
}

/// `float(a)`, `int(a)`, `complex(a)`.
pub(super) fn to_python(nd: &Nd, t: DType) -> Scalar {
    if nd.ndim() > 0 {
        type_error("only 0-dimensional arrays can be converted to Python scalars");
    }
    let o = first(nd);
    match item::number(&o) {
        // (numpy only warns that the imaginary part is lost)
        Some((_, Scalar::Complex(z)))
            if t != np::COMPLEX128 && item::numpy_number(&o).is_some() =>
        {
            got(t.cast(Scalar::Float(z.0), true))
        }
        _ => got(np::Object::to_scalar(&Item(o), t)),
    }
}

/// `nd.reshape(to, order=order)`.
pub(super) fn reshaped(nd: &Nd, to: &[isize], order: Option<Obj>) -> np::Result<Nd> {
    match order {
        None | Some(Obj::None) => nd.reshape(to),
        // (here every array is in C's order, but for views)
        Some(Obj::Str(s)) if matches!(&*s, "C" | "A" | "K") => nd.reshape(to),
        // the first index changes fastest
        Some(Obj::Str(s)) if &*s == "F" => {
            let back: Vec<isize> = to.iter().rev().copied().collect();
            Ok(nd.t().reshape(&back)?.t())
        }
        _ => raise(
            ErrorKind::ValueError,
            "order must be one of 'C', 'F', 'A', or 'K'",
        ),
    }
}

/// `a op= b` for an array: its numbers change, so all its views do.
pub(in crate::parsing) fn in_place(op: Kind, a: &Obj, b: &Obj) -> Obj {
    let r = eval::binop(op, a, b);
    let (Some(old), Some(new)) = (given(a), given(&r)) else {
        return r;
    };
    let rank = |t: DType| "buifcO".find(t.kind()).unwrap_or(0);
    if rank(new.dtype()) > rank(old.dtype()).max(2)
        || old.dtype() == DType::Bool && rank(new.dtype()) > 0
    {
        let message = format!(
            "Cannot cast ufunc '{}' output from dtype('{}') to dtype('{}') with casting rule 'same_kind'",
            function_of(op).unwrap_or("matmul"),
            new.dtype().name(),
            old.dtype().name()
        );
        let class = super::member("numpy._written", "UFuncTypeError").expect("it is in the source");
        crate::parsing::pyrun::raise_made(&dispatch::call(
            &class,
            vec![Obj::str(&message)],
            vec![],
        ));
    }
    if old.shape() != new.shape() {
        raise(
            ErrorKind::ValueError,
            format!(
                "non-broadcastable output operand with shape {} doesn't match the broadcast shape {}",
                shape_text(old.shape()),
                shape_text(new.shape())
            ),
        );
    }
    let new = got(new.astype(old.dtype()));
    got(old.set(&[np::Index::Ellipsis], &new));
    a.clone()
}

fn tolist(nd: &Nd) -> Obj {
    match nd.ndim() {
        0 => flat(nd, true).remove(0),
        1 => Obj::list(flat(nd, true)),
        _ => Obj::list(got(nd.rows()).iter().map(tolist).collect()),
    }
}

impl Array {
    /// The length, if it has a dimension.
    pub(super) fn first_length(&self) -> Option<usize> {
        self.nd.borrow().shape().first().copied()
    }

    /// Item `i` of an array of `float64` with one dimension.
    pub(super) fn float_at(&self, i: i64) -> Option<f64> {
        if self.matrix {
            return None;
        }
        self.nd.borrow().float_at(i)
    }

    /// The array, which shares its numbers.
    pub(super) fn nd(&self) -> Nd {
        self.nd.borrow().clone()
    }

    pub(super) fn str(&self) -> String {
        self.nd().str()
    }
}

impl PyObject for Array {
    fn class(&self) -> &'static str {
        if self.matrix {
            "numpy.matrix"
        } else {
            "numpy.ndarray"
        }
    }

    fn as_any(&self) -> &dyn Any {
        self
    }

    fn text(&self) -> String {
        self.nd().repr(if self.matrix { "matrix" } else { "array" })
    }

    fn repr(&self) -> Option<String> {
        Some(self.text())
    }

    fn eq(&self, other: &Obj) -> bool {
        // (inside of a list: `bool(a == b)`)
        let same = matches!(other, Obj::Py(p) if p.as_any().downcast_ref::<Array>()
            .is_some_and(|o| std::ptr::eq(o, self)));
        if same {
            return true;
        }
        let me = Obj::Py(Rc::new(Array {
            nd: RefCell::new(self.nd()),
            matrix: self.matrix,
        }));
        match binop(Kind::Eq, &me, other) {
            Some(r) => r.truthy(),
            None => false,
        }
    }

    fn same(&self, other: &Obj) -> Option<bool> {
        Some(match other {
            Obj::Py(p) => p
                .as_any()
                .downcast_ref::<Array>()
                .is_some_and(|o| std::ptr::eq(o, self)),
            _ => false,
        })
    }

    fn truthy(&self) -> bool {
        got(self.nd().truthy())
    }

    fn attribute(&self, name: &str) -> Option<Obj> {
        if self.matrix {
            match name {
                "I" => return Some(matrix(&got(np::linalg::inv(&self.nd())))),
                "H" => {
                    let t = Operand::array(self.nd().t());
                    return Some(matrix(&got(np::apply("conjugate", &[t]))));
                }
                "A" => return Some(object(self.nd())),
                "A1" => return Some(object(self.nd().ravel())),
                _ => {}
            }
        }
        if name == "__class__" {
            return Some(dispatch::object(self.class(), true));
        }
        if !has(name, self.matrix) {
            let class = if self.matrix {
                "matrix"
            } else {
                "numpy.ndarray"
            };
            raise(
                ErrorKind::AttributeError,
                format!("'{class}' object has no attribute '{name}'"),
            );
        }
        let found = attribute(&self.nd(), self.matrix, name)?;
        Some(match name {
            // (an array of no dimension stays one)
            "T" | "real" | "imag" if !self.matrix => object(asarray(&found, None)),
            _ => found,
        })
    }

    fn method(&self, name: &str, args: Args) -> Obj {
        if name == "astype" && !self.matrix && self.nd().ndim() == 0 {
            return object(asarray(&method(&self.nd(), false, name, args), None));
        }
        if name == "resize" {
            let to = match &args.pos[..] {
                [one] => sizes(one),
                many => sizes(&Obj::tuple(many.to_vec())),
            };
            let resized = self.nd().padded(&to);
            self.nd.replace(resized);
            return Obj::None;
        }
        method(&self.nd(), self.matrix, name, args)
    }

    fn subscript(&self, idx: &Obj) -> Obj {
        subscript(self, idx)
    }

    fn contains(&self, x: &Obj) -> Option<bool> {
        let r = got(np::apply("equal", &[Operand::array(self.nd()), operand(x)]));
        Some(r.to_bools().contains(&true))
    }

    fn set_item(&self, idx: &Obj, value: &Obj) {
        let parts = index(idx);
        // (one place of an array of objects takes any object as it is)
        let whole = self.nd().dtype() == DType::Object
            && !is_array(value)
            && matches!(got(self.nd().get(&parts)), np::Got::Item(_));
        let value = if whole {
            NdArray::objects(vec![], vec![Item(value.clone())])
        } else if self.nd().dtype() == DType::Object {
            asarray(value, None)
        } else {
            asarray(
                value,
                item::numpy_number(value)
                    .is_none()
                    .then_some(self.nd().dtype())
                    .filter(|_| !is_array(value)),
            )
        };
        got(self.nd().set(&parts, &value));
    }

    fn length(&self) -> usize {
        length(&self.nd())
    }

    fn iterate(&self) -> Vec<Obj> {
        if self.matrix {
            return got(self.nd().rows()).iter().map(matrix).collect();
        }
        items_of(&self.nd())
    }
}
