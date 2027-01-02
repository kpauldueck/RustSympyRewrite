//! The functions of `numpy` and `numpy.linalg` by name.

use rsympy_num::Int;
use rsympy_numpy::{self as np, Along, DType, NdArray, Operand, Scalar};

use super::array::{
    self, asarray, given, object, one_axis, operand, reduction, shape, shape_obj, sizes, to_obj,
};
use super::item::{self, Item};
use super::{Nd, dtype, got, type_error};
use crate::error::{ErrorKind, not_ported, raise};
use crate::parsing::dispatch;
use crate::parsing::eval::{self, Args};
use crate::parsing::pyobj::Obj;

/// An integer of Python's or numpy's (`operator.index`).
pub(in crate::parsing) fn integer(o: &Obj) -> Option<Int> {
    match item::numpy_number(o) {
        Some((t, Scalar::Int(n))) if t.is_integer() => Some(Int::from(n)),
        Some(_) => None,
        None => match given(o) {
            Some(a) if a.ndim() == 0 => integer(&array::first(&a)),
            Some(_) => None,
            None => eval::index(o),
        },
    }
}

/// `float(o)`.
pub(super) fn float(o: &Obj) -> f64 {
    array::to_python(&asarray(o, None), np::FLOAT64).float()
}

fn small(o: &Obj) -> i64 {
    integer(o).and_then(|i| i.as_i64()).unwrap_or_else(|| {
        type_error(format!(
            "'{}' object cannot be interpreted as an integer",
            eval::type_name(o)
        ))
    })
}

fn truthy(o: Option<Obj>, default: bool) -> bool {
    o.map_or(default, |o| o.truthy())
}

fn arrays(o: &Obj) -> Vec<Nd> {
    match given(o) {
        Some(a) => got(a.rows()),
        None => dispatch::iterate(o)
            .iter()
            .map(|o| asarray(o, None))
            .collect(),
    }
}

/// The type of `numpy.zeros(shape, dtype=...)`.
fn dtype_or(o: Option<Obj>, default: DType) -> DType {
    o.and_then(|o| dtype::of(&o)).unwrap_or(default)
}

fn required<const N: usize>(v: [Option<Obj>; N]) -> [Obj; N] {
    v.map(|o| o.expect("required"))
}

/// `numpy.name(*args)`, `name` with its module's (`linalg.norm`); gives the
/// arguments back for what is not there.
pub(in crate::parsing) fn call(name: &str, mut args: Args) -> Result<Obj, Args> {
    if np::is_ufunc(name) && name != "matmul" {
        return Ok(ufunc(name, args));
    }
    Ok(match name {
        "array" | "asarray" | "asanyarray" | "ascontiguousarray" => {
            let ndmin = args.take("ndmin").map_or(0, |n| small(&n));
            args.take("order");
            let copy = truthy(args.take("copy"), true);
            let [o, t] = args.bind(["object", "dtype"], 1);
            let o = o.expect("required");
            if name == "array" && !copy && array::given(&o).is_none() {
                if crate::parsing::matobj::is_matrix(&o)
                    || matches!(&o, Obj::Expr(e) if e.is_a(crate::generated::Tag::MatrixExpr))
                {
                    type_error("Cannot implement copy=False when converting Matrix to ndarray");
                }
                raise(
                    ErrorKind::ValueError,
                    "Unable to avoid copy while creating an array as requested.",
                );
            }
            let mut a = asarray(&o, t.and_then(|t| dtype::of(&t)));
            if name == "array" && copy {
                a = a.copy();
            }
            while (a.ndim() as i64) < ndmin {
                a = got(a.expand_dims(0));
            }
            object(a)
        }
        "matrix" | "asmatrix" => {
            let [o, t, _] = args.bind(["data", "dtype", "copy"], 1);
            let a = asarray(&o.expect("required"), t.and_then(|t| dtype::of(&t)));
            array::matrix(&a.copy())
        }
        "ndarray" | "empty" | "zeros" | "ones" => {
            args.take("order");
            let [s, t] = args.bind(["shape", "dtype"], 1);
            let (s, t) = (sizes(&s.expect("required")), dtype_or(t, np::FLOAT64));
            object(match (name, t) {
                ("ones", _) => got(np::ones(&s, t)),
                // (an empty array of objects holds None)
                ("empty" | "ndarray", DType::Object) => {
                    let n = np::total(&s, t);
                    NdArray::objects(s, vec![Item(Obj::None); n])
                }
                _ => np::zeros(&s, t),
            })
        }
        "empty_like" | "zeros_like" | "ones_like" | "full_like" => {
            let fill = match name {
                "full_like" if args.pos.len() > 1 => Some(args.pos.remove(1)),
                "full_like" => args.take("fill_value"),
                _ => None,
            };
            let [a, t] = args.bind(["a", "dtype"], 1);
            let a = asarray(&a.expect("required"), None);
            let t = dtype_or(t, a.dtype());
            object(match fill {
                Some(x) => got(np::full(a.shape(), &asarray(&x, None), t)),
                None if name == "ones_like" => got(np::ones(a.shape(), t)),
                None => np::zeros(a.shape(), t),
            })
        }
        "full" => {
            let [s, x, t] = args.bind(["shape", "fill_value", "dtype"], 2);
            let x = asarray(&x.expect("required"), None);
            let t = dtype_or(t, x.dtype());
            object(got(np::full(&sizes(&s.expect("required")), &x, t)))
        }
        "eye" | "identity" => {
            let t = dtype_or(args.take("dtype"), np::FLOAT64);
            let [n, m, k] = args.bind(["N", "M", "k"], 1);
            let n = small(&n.expect("required")) as usize;
            let m = m
                .filter(|m| !matches!(m, Obj::None))
                .map_or(n, |m| small(&m) as usize);
            object(got(np::eye(n, m, k.map_or(0, |k| small(&k) as isize), t)))
        }
        "arange" => arange(args),
        "linspace" => {
            let endpoint = truthy(args.take("endpoint"), true);
            let t = args.take("dtype").and_then(|t| dtype::of(&t));
            let [start, stop, num] = args.bind(["start", "stop", "num"], 2);
            let num = num.map_or(50, |n| small(&n));
            let ends = [start, stop].map(|o| asarray(&o.expect("required"), None));
            let a = if ends.iter().any(|a| matches!(a.dtype(), DType::Complex(_))) {
                let [a, b] = ends.map(|a| got(a.to_complexes())[0]);
                let v = got(np::linspace_complex(a, b, num));
                NdArray::new(vec![v.len()], np::COMPLEX128, np::Buf::Complex(v))
            } else {
                let [a, b] = ends.map(|a| array::to_python(&a, np::FLOAT64).float());
                let v = got(np::linspace(a, b, num, endpoint));
                NdArray::floats(vec![v.len()], v)
            };
            object(t.map_or_else(|| a.clone(), |t| got(a.as_type(t))))
        }
        "logspace" => {
            let [start, stop, num] = args.bind(["start", "stop", "num"], 2);
            let [a, b] = required([start, stop]).map(|o| float(&o));
            let v = got(np::linspace(a, b, num.map_or(50, |n| small(&n)), true));
            let v = v.into_iter().map(|x| 10f64.powf(x)).collect::<Vec<_>>();
            object(NdArray::floats(vec![v.len()], v))
        }
        "copy" => {
            let [a] = required(args.bind(["a"], 1));
            object(asarray(&a, None).copy())
        }
        "shape" | "ndim" | "size" => {
            let [a] = required(args.bind(["a"], 1));
            array::attribute(&asarray(&a, None), false, name).expect("one of them")
        }
        "sum" | "prod" | "mean" | "std" | "var" | "all" | "any" | "max" | "min" | "amax"
        | "amin" | "argmax" | "argmin" | "cumsum" => {
            let a = first_of(&mut args);
            let nd = asarray(&a, None);
            reduction(name, &nd, args).expect("one of them")
        }
        "count_nonzero" => {
            let [a] = required(args.bind(["a"], 1));
            let n = np::count_nonzero(&asarray(&a, None));
            item::scalar(np::INT64, Scalar::Int(n as i128))
        }
        "real" | "imag" => {
            let [a] = required(args.bind(["val"], 1));
            match (&a, name) {
                (Obj::Int(_) | Obj::Float(_), "real") => return Ok(a),
                (Obj::Int(_), _) => return Ok(Obj::Int(Int::ZERO)),
                (Obj::Float(_), _) => return Ok(Obj::Float(0.0)),
                (Obj::Complex(x, y), _) => {
                    return Ok(Obj::Float(if name == "real" { *x } else { *y }));
                }
                _ => {}
            }
            let nd = asarray(&a, None);
            let part = got(if name == "real" {
                np::real(&nd)
            } else {
                np::imag(&nd)
            });
            if super::is_array(&a) {
                object(part)
            } else {
                to_obj(part)
            }
        }
        "iscomplex" | "isreal" => {
            let [a] = required(args.bind(["x"], 1));
            let im = got(np::imag(&asarray(&a, None)));
            let zero = Operand::python(Scalar::Int(0));
            let op = if name == "isreal" {
                "equal"
            } else {
                "not_equal"
            };
            to_obj(got(np::apply(op, &[Operand::array(im), zero])))
        }
        "isscalar" => {
            let [a] = required(args.bind(["element"], 1));
            Obj::Bool(
                item::numpy_number(&a).is_some()
                    || matches!(
                        a,
                        Obj::Bool(_)
                            | Obj::Int(_)
                            | Obj::Float(_)
                            | Obj::Complex(..)
                            | Obj::Str(_)
                            | Obj::Bytes(_)
                    ),
            )
        }
        "isposinf" | "isneginf" => {
            let [a] = required(args.bind(["x"], 1));
            let end = if name == "isposinf" {
                f64::INFINITY
            } else {
                f64::NEG_INFINITY
            };
            let a = Operand::array(asarray(&a, None));
            let end = Operand::python(Scalar::Float(end));
            to_obj(got(np::apply("equal", &[a, end])))
        }
        "sinc" => {
            // y = pi * where(x == 0, 1.0e-20, x); sin(y)/y
            let [a] = required(args.bind(["x"], 1));
            let v = asarray(&a, None);
            let y = got(v.to_floats())
                .into_iter()
                .map(|x| std::f64::consts::PI * if x == 0.0 { 1.0e-20 } else { x })
                .collect();
            let y = Operand::array(NdArray::floats(v.shape().to_vec(), y));
            let sin = Operand::array(got(np::apply("sin", std::slice::from_ref(&y))));
            to_obj(got(np::apply("divide", &[sin, y])))
        }
        "round" | "around" => {
            let [a, decimals] = args.bind(["a", "decimals"], 1);
            let a = asarray(&a.expect("required"), None);
            let n = decimals.map_or(0, |n| small(&n));
            if a.dtype().is_integer() && n >= 0 {
                return Ok(to_obj(a));
            }
            let scale = Operand::python(Scalar::Float(10f64.powi(n.unsigned_abs() as i32)));
            let (before, after) = if n >= 0 {
                ("multiply", "divide")
            } else {
                ("divide", "multiply")
            };
            let r = if n == 0 {
                got(np::apply("rint", &[Operand::array(a)]))
            } else {
                let r = got(np::apply(before, &[Operand::array(a), scale.clone()]));
                let r = got(np::apply("rint", &[Operand::array(r)]));
                got(np::apply(after, &[Operand::array(r), scale]))
            };
            to_obj(r)
        }
        "clip" => {
            let out = args.take("out").filter(|o| !matches!(o, Obj::None));
            let [a, low, high] = required(args.bind(["a", "a_min", "a_max"], 3));
            let mut r = operand(&a);
            for (name, end) in [("maximum", &low), ("minimum", &high)] {
                if !matches!(end, Obj::None) {
                    r = Operand::array(got(np::apply(name, &[r, operand(end)])));
                }
            }
            match out {
                None => to_obj(r.array),
                Some(out) => {
                    got(asarray(&out, None).set(&[np::Index::Ellipsis], &r.array));
                    out
                }
            }
        }
        "dot" | "matmul" | "vdot" | "inner" => {
            let [a, b] = required(args.bind(["a", "b"], 2));
            let as_matrix = [&a, &b]
                .iter()
                .any(|o| matches!(o, Obj::Py(p) if p.class() == "numpy.matrix"));
            let (a, b) = (asarray(&a, None), asarray(&b, None));
            let r = got(match name {
                "matmul" => np::matmul(&a, &b),
                "vdot" => {
                    let a = got(np::apply("conjugate", &[Operand::array(a.ravel())]));
                    np::dot(&a, &b.ravel())
                }
                "inner" if b.ndim() > 1 => np::dot(&a, &got(b.swapaxes(-1, -2))),
                _ => np::dot(&a, &b),
            });
            if as_matrix && r.ndim() == 2 {
                array::matrix(&r)
            } else {
                to_obj(r)
            }
        }
        "outer" => {
            let [a, b] = required(args.bind(["a", "b"], 2));
            let [a, b] = [a, b].map(|o| asarray(&o, None).ravel());
            object(got(np::outer("multiply", &a, &b)))
        }
        "kron" => {
            let [a, b] = required(args.bind(["a", "b"], 2));
            to_obj(got(np::kron(&asarray(&a, None), &asarray(&b, None))))
        }
        "einsum" => {
            args.take("optimize");
            args.no_more_keywords();
            let Some(Obj::Str(subscripts)) = args.pos.first() else {
                // einsum(a, [0, 1], b, [1, 2], [0, 2])
                let letters = |o: &Obj| -> String {
                    let one = |i: &Obj| {
                        let i = small(i) as u8;
                        char::from(if i < 26 { b'A' + i } else { b'a' + i - 26 })
                    };
                    dispatch::iterate(o).iter().map(one).collect()
                };
                let (pairs, output) = args.pos.as_chunks::<2>();
                let inputs: Vec<String> = pairs.iter().map(|p| letters(&p[1])).collect();
                let mut text = inputs.join(",");
                if let [o] = output {
                    text = format!("{text}->{}", letters(o));
                }
                let all: Vec<Nd> = pairs.iter().map(|p| asarray(&p[0], None)).collect();
                return Ok(to_obj(got(np::einsum(&text, &all))));
            };
            let all: Vec<Nd> = args.pos[1..].iter().map(|o| asarray(o, None)).collect();
            to_obj(got(np::einsum(subscripts, &all)))
        }
        "transpose" => {
            let [a, axes] = args.bind(["a", "axes"], 1);
            let a = asarray(&a.expect("required"), None);
            object(match axes {
                None | Some(Obj::None) => a.t(),
                Some(o) => got(a.transpose(&shape(&o))),
            })
        }
        "reshape" => {
            let order = args.take("order");
            let [a, s] = required(args.bind(["a", "shape"], 2));
            object(got(array::reshaped(&asarray(&a, None), &shape(&s), order)))
        }
        "resize" => {
            let [a, s] = required(args.bind(["a", "new_shape"], 2));
            // (as often as it takes; ndarray.resize fills up with 0)
            let (a, s) = (asarray(&a, None).ravel(), sizes(&s));
            let n = np::total(&s, a.dtype());
            if a.size() == 0 {
                return Ok(object(np::zeros(&s, a.dtype())));
            }
            let times = got(np::tile(&a, &[n.div_ceil(a.size())]));
            object(times.resized(&s))
        }
        "ravel" => {
            let order = args.take("order");
            let [a] = required(args.bind(["a"], 1));
            object(got(array::reshaped(&asarray(&a, None), &[-1], order)))
        }
        "squeeze" | "swapaxes" | "nonzero" | "argsort" | "trace" => {
            let a = first_of(&mut args);
            array::method(&asarray(&a, None), false, name, args)
        }
        "sort" => {
            let [a] = required(args.bind(["a"], 1));
            object(got(np::sort(&asarray(&a, None))))
        }
        "expand_dims" => {
            let [a, axis] = required(args.bind(["a", "axis"], 2));
            object(got(asarray(&a, None).expand_dims(small(&axis) as isize)))
        }
        "diagonal" => {
            let a = asarray(&first_of(&mut args), None);
            array::method(&a, false, name, args)
        }
        "diag" | "diagflat" => {
            let [v, k] = args.bind(["v", "k"], 1);
            let mut v = asarray(&v.expect("required"), None);
            if name == "diagflat" {
                v = v.ravel();
            }
            object(got(np::diag(&v, k.map_or(0, |k| small(&k) as isize))))
        }
        "concatenate" | "concat" | "stack" => {
            let [v, axis] = args.bind(["arrays", "axis"], 1);
            let v = arrays(&v.expect("required"));
            let axis = match axis {
                Some(Obj::None) => {
                    let flat: Vec<Nd> = v.iter().map(NdArray::ravel).collect();
                    return Ok(object(got(np::concatenate(&flat, 0))));
                }
                axis => one_axis(axis).unwrap_or(0),
            };
            object(got(if name == "stack" {
                np::stack(&v, axis)
            } else {
                np::concatenate(&v, axis)
            }))
        }
        "vstack" | "hstack" => {
            let [v] = required(args.bind(["tup"], 1));
            let v = arrays(&v);
            if name == "vstack" {
                let v: Vec<Nd> = v.iter().map(|a| got(np::atleast_2d(a))).collect();
                return Ok(object(got(np::concatenate(&v, 0))));
            }
            let v: Vec<Nd> = v
                .into_iter()
                .map(|a| if a.ndim() == 0 { a.ravel() } else { a })
                .collect();
            let axis = isize::from(v.first().is_none_or(|a| a.ndim() > 1));
            object(got(np::concatenate(&v, axis)))
        }
        "atleast_1d" | "atleast_2d" => {
            let [a] = required(args.bind(["a"], 1));
            let a = asarray(&a, None);
            object(if name == "atleast_2d" {
                got(np::atleast_2d(&a))
            } else if a.ndim() == 0 {
                a.ravel()
            } else {
                a
            })
        }
        "tile" => {
            let [a, times] = required(args.bind(["A", "reps"], 2));
            object(got(np::tile(&asarray(&a, None), &sizes(&times))))
        }
        "repeat" | "take" => {
            let [a, other, axis] = args.bind(["a", "repeats", "axis"], 2);
            let [a, other] = required([a, other]);
            let a = asarray(&a, None);
            let axis = one_axis(axis).filter(|_| a.ndim() != 1);
            let (a, axis) = match axis {
                Some(i) => (a.clone(), got(a.axis(i))),
                None => (a.ravel(), 0),
            };
            let at = if name == "take" {
                asarray(&other, None)
            } else {
                let n = small(&other);
                np::total(&[a.size(), n.max(0) as usize], a.dtype());
                let places = (0..a.shape()[axis] as i64).flat_map(|i| (0..n).map(move |_| i));
                let places: Vec<i64> = places.collect();
                NdArray::ints(vec![places.len()], places)
            };
            let mut place = vec![np::Index::Slice(None, None, None); axis];
            place.push(np::Index::Array(at));
            match got(a.get(&place)) {
                np::Got::Item(r) => to_obj(r),
                np::Got::Array(r) => to_obj(r),
            }
        }
        "broadcast_to" => {
            args.take("subok");
            let [a, s] = required(args.bind(["array", "shape"], 2));
            object(got(asarray(&a, None).broadcast_to(&sizes(&s))))
        }
        "broadcast_shapes" => {
            let all: Vec<Vec<usize>> = args.pos.iter().map(sizes).collect();
            let all: Vec<&[usize]> = all.iter().map(Vec::as_slice).collect();
            shape_obj(&got(np::broadcast_shapes(&all)))
        }
        "broadcast_arrays" => {
            args.no_more_keywords();
            let all: Vec<Nd> = args.pos.iter().map(|o| asarray(o, None)).collect();
            let shapes: Vec<&[usize]> = all.iter().map(NdArray::shape).collect();
            let shape = got(np::broadcast_shapes(&shapes));
            Obj::tuple(
                all.iter()
                    .map(|a| object(got(a.broadcast_to(&shape))))
                    .collect(),
            )
        }
        "meshgrid" => {
            let xy = match args.take("indexing") {
                Some(Obj::Str(s)) => &*s == "xy",
                _ => true,
            };
            args.no_more_keywords();
            let all: Vec<Nd> = args.pos.iter().map(|o| asarray(o, None)).collect();
            Obj::tuple(
                got(np::meshgrid(&all, xy))
                    .into_iter()
                    .map(object)
                    .collect(),
            )
        }
        "where" => {
            let [c, x, y] = args.bind(["condition", "x", "y"], 1);
            let c = asarray(&c.expect("required"), None);
            match (x, y) {
                // (an array, of no dimension too)
                (Some(x), Some(y)) => object(got(np::choose(&c, &operand(&x), &operand(&y)))),
                (None, None) => Obj::tuple(np::nonzero(&c).into_iter().map(object).collect()),
                _ => raise(
                    ErrorKind::ValueError,
                    "either both or neither of x and y should be given",
                ),
            }
        }
        "select" => {
            let [conditions, choices, default] =
                args.bind(["condlist", "choicelist", "default"], 2);
            let [conditions, choices] = required([conditions, choices]);
            let default = default.unwrap_or(Obj::Int(Int::ZERO));
            let conditions = arrays(&conditions);
            if conditions.iter().any(|c| c.dtype() != DType::Bool) {
                type_error("invalid entry 0 in condlist: should be boolean ndarray");
            }
            let choices: Vec<_> = dispatch::iterate(&choices).iter().map(operand).collect();
            object(got(np::select(&conditions, &choices, &operand(&default))))
        }
        "isclose" | "allclose" => {
            let equal_nan = truthy(args.take("equal_nan"), false);
            let [a, b, rtol, atol] = args.bind(["a", "b", "rtol", "atol"], 2);
            let [a, b] = required([a, b]).map(|o| asarray(&o, None));
            let rtol = rtol.map_or(1e-5, |x| float(&x));
            let atol = atol.map_or(1e-8, |x| float(&x));
            let r = got(np::isclose(&a, &b, (rtol, atol), equal_nan));
            if name == "isclose" {
                to_obj(r)
            } else {
                Obj::Bool(!r.to_bools().contains(&false))
            }
        }
        "array_equal" => {
            let [a, b] = required(args.bind(["a1", "a2"], 2));
            Obj::Bool(got(np::array_equal(&asarray(&a, None), &asarray(&b, None))))
        }
        "trapezoid" => {
            let [y, x] = args.bind(["y", "x"], 1);
            let y = got(asarray(&y.expect("required"), None).to_floats());
            let x = match x {
                None | Some(Obj::None) => (0..y.len()).map(|i| i as f64).collect(),
                Some(x) => got(asarray(&x, None).to_floats()),
            };
            item::scalar(np::FLOAT64, Scalar::Float(np::trapezoid(&y, &x)))
        }
        "dtype" => {
            let [t] = required(args.bind(["dtype"], 1));
            dtype::object(dtype::of(&t).unwrap_or(np::FLOAT64))
        }
        "result_type" => {
            // (types, and arrays and numbers that have one)
            let one = |o: &Obj| match o {
                Obj::Entry(_) | Obj::Str(_) => np::zeros(&[1], dtype::of(o).unwrap_or(np::FLOAT64)),
                Obj::Py(p) if p.class() == "numpy.dtype" => {
                    np::zeros(&[1], dtype::of(o).unwrap_or(np::FLOAT64))
                }
                Obj::List(_) | Obj::Tuple(_) => type_error(format!(
                    "Cannot interpret '{}' as a data type",
                    eval::type_name(o)
                )),
                _ => asarray(o, None),
            };
            // (Python's own numbers only have a kind)
            let is_python = |o: &&Obj| matches!(o, Obj::Int(_) | Obj::Float(_) | Obj::Complex(..));
            let (python, others): (Vec<&Obj>, Vec<&Obj>) = args.pos.iter().partition(is_python);
            let others: Vec<Nd> = others.into_iter().map(one).collect();
            let Some(mut t) = np::result_type(&others) else {
                let all: Vec<Nd> = python.into_iter().map(one).collect();
                return Ok(dtype::object(np::result_type(&all).unwrap_or(np::FLOAT64)));
            };
            for o in python {
                t = match (o, t) {
                    (_, DType::Object) => t,
                    (Obj::Complex(..), DType::Float(32) | DType::Complex(64)) => DType::Complex(64),
                    (Obj::Complex(..), _) => np::COMPLEX128,
                    (Obj::Float(_), DType::Bool | DType::Int(_) | DType::UInt(_)) => np::FLOAT64,
                    (Obj::Int(_), DType::Bool) => np::INT64,
                    _ => t,
                };
            }
            dtype::object(t)
        }
        "seterr" => Obj::dict(vec![]),
        "set_printoptions" => set_print_options(args),
        "get_printoptions" => print_options(),
        _ if let Some(name) = name.strip_prefix("_native.") => {
            crate::parsing::scipy::native::call(name, args)
        }
        _ => match name.strip_prefix("linalg.") {
            Some(name) => return linalg(name, args),
            None => return Err(args),
        },
    })
}

/// The text of the setting `formatter` that SciPy's results are written with.
const OF_SCIPY: &str = "scipy";

fn print_options() -> Obj {
    let now = np::settings();
    let whole = |n: usize| Obj::Int((n as i64).into());
    let formatter = if now.scipy {
        Obj::str(OF_SCIPY)
    } else {
        Obj::None
    };
    let all = [
        ("edgeitems", whole(now.edge)),
        ("threshold", whole(now.threshold)),
        ("floatmode", Obj::str("maxprec")),
        ("precision", whole(now.precision)),
        ("suppress", Obj::Bool(now.suppress)),
        ("linewidth", whole(now.line)),
        ("nanstr", Obj::str("nan")),
        ("infstr", Obj::str("inf")),
        ("sign", Obj::str("-")),
        ("formatter", formatter),
        ("legacy", Obj::Bool(false)),
        ("override_repr", Obj::None),
    ];
    Obj::dict(all.map(|(k, v)| (Obj::str(k), v)).to_vec())
}

fn set_print_options(mut args: Args) -> Obj {
    let mut new = np::settings();
    let mut given = |name: &str| args.take(name).filter(|o| !matches!(o, Obj::None));
    // (always set)
    new.scipy = match given("formatter") {
        None => false,
        Some(Obj::Str(s)) if &*s == OF_SCIPY => true,
        Some(f) => {
            let f = dispatch::subscript(&f, &Obj::str("float_kind"));
            let name = dispatch::attribute(&f, "__name__");
            if !matches!(&name, Obj::Str(s) if &**s == "_float_formatter_10") {
                not_ported("numpy.set_printoptions with a formatter");
            }
            true
        }
    };
    for (name, usual) in [
        ("floatmode", "maxprec"),
        ("nanstr", "nan"),
        ("infstr", "inf"),
        ("sign", "-"),
    ] {
        if given(name).is_some_and(|o| !matches!(&o, Obj::Str(s) if &**s == usual)) {
            not_ported(format!("numpy.set_printoptions({name}=...)"));
        }
    }
    if given("legacy").is_some_and(|o| o.truthy()) || given("override_repr").is_some() {
        not_ported("numpy.set_printoptions for older versions");
    }
    let names = [
        "precision",
        "threshold",
        "edgeitems",
        "linewidth",
        "suppress",
    ];
    let [precision, threshold, edge, line, suppress] = args.bind(names, 0);
    let set = |to: &mut usize, from: Option<Obj>| match from {
        None | Some(Obj::None) => {}
        // (sys.maxsize, inf)
        Some(Obj::Float(x)) => *to = x as usize,
        Some(n) => *to = small(&n).max(0) as usize,
    };
    set(&mut new.precision, precision);
    set(&mut new.threshold, threshold);
    set(&mut new.edge, edge);
    set(&mut new.line, line);
    if let Some(o) = suppress.filter(|o| !matches!(o, Obj::None)) {
        new.suppress = o.truthy();
    }
    np::set_settings(new);
    Obj::None
}

/// Takes the first argument out, which may be given as `a`.
fn first_of(args: &mut Args) -> Obj {
    if args.pos.is_empty() {
        return args
            .take("a")
            .unwrap_or_else(|| type_error("missing 1 required positional argument: 'a'"));
    }
    args.pos.remove(0)
}

fn arange(mut args: Args) -> Obj {
    let t = args.take("dtype").and_then(|t| dtype::of(&t));
    let [start, stop, step] = args.bind(["start", "stop", "step"], 0);
    let zero = Obj::Int(Int::ZERO);
    let (start, stop) = match (start, stop) {
        (Some(stop), None | Some(Obj::None)) => (zero, stop),
        (Some(start), Some(stop)) => (start, stop),
        (None, Some(stop)) => (zero, stop),
        (None, None) => type_error("arange() requires stop to be specified."),
    };
    let step = step.unwrap_or(Obj::Int(Int::from(1)));
    let all = [start, stop, step];
    let a = if all.iter().all(|o| integer(o).is_some()) {
        let [a, b, c] = all.map(|o| small(&o));
        let v = got(np::arange_int(a, b, c));
        NdArray::ints(vec![v.len()], v)
    } else {
        let [a, b, c] = all.map(|o| float(&o));
        let v = np::arange(a, b, c);
        NdArray::floats(vec![v.len()], v)
    };
    object(t.map_or_else(|| a.clone(), |t| got(a.as_type(t))))
}

/// `numpy.name(*args)` for the functions that work item by item.
fn ufunc(name: &str, mut args: Args) -> Obj {
    let t = args.take("dtype").and_then(|t| dtype::of(&t));
    if args.take("out").is_some_and(|o| !matches!(o, Obj::None)) {
        not_ported(format!("numpy.{name} with `out`"));
    }
    args.no_more_keywords();
    let as_matrix = |o: &Obj| matches!(o, Obj::Py(p) if p.class() == "numpy.matrix");
    let matrix = args.pos.iter().any(as_matrix);
    let mut given: Vec<Operand<Item>> = args.pos.iter().map(operand).collect();
    if let Some(t) = t {
        for a in &mut given {
            *a = Operand::array(got(a.array.as_type(t)));
        }
    }
    let r = got(np::apply(name, &given));
    if matrix { array::matrix(&r) } else { to_obj(r) }
}

/// `numpy.name.method(*args)`.
pub(super) fn ufunc_method(name: &str, method: &str, mut args: Args) -> Result<Obj, Args> {
    if !np::is_ufunc(name) {
        return Err(args);
    }
    Ok(match method {
        "outer" => {
            let [a, b] = required(args.bind(["A", "B"], 2));
            to_obj(got(np::outer(name, &asarray(&a, None), &asarray(&b, None))))
        }
        "reduce" => {
            let keepdims = truthy(args.take("keepdims"), false);
            let [a, axis] = args.bind(["array", "axis"], 1);
            let a = asarray(&a.expect("required"), None);
            let axis = match axis {
                Some(Obj::None) => None,
                Some(Obj::Int(i)) => Some(i.as_i64().expect("an axis") as isize),
                None => Some(0),
                Some(_) => not_ported("reduce along these axes"),
            };
            if keepdims {
                not_ported("reduce with keepdims");
            }
            let rows = match axis {
                None => got(a.ravel().reshape(&[-1])),
                Some(0) => a,
                Some(i) => {
                    let i = got(a.axis(i)) as isize;
                    let mut order: Vec<isize> = (0..a.ndim() as isize).collect();
                    order.retain(|j| *j != i);
                    order.insert(0, i);
                    got(a.transpose(&order))
                }
            };
            let how = Along::axis(0);
            // (sums are added up in pairs)
            match name {
                "add" => to_obj(got(np::sum(&rows, &how))),
                "multiply" => to_obj(got(np::prod(&rows, &how))),
                "maximum" | "minimum" if rows.dtype() != DType::Object => {
                    to_obj(got(np::max_or_min(&rows, &how, name == "maximum")))
                }
                _ => {
                    let rows = got(rows.rows()).into_iter().map(Operand::array).collect();
                    let r: Nd = got(np::reduce_items(name, rows));
                    let logical = matches!(name, "logical_and" | "logical_or");
                    to_obj(if logical && r.dtype() != DType::Object {
                        got(r.as_type(DType::Bool))
                    } else {
                        r
                    })
                }
            }
        }
        "accumulate" if name == "add" => {
            let [a] = required(args.bind(["array"], 1));
            object(got(np::cumsum(&asarray(&a, None), Some(0))))
        }
        "accumulate" => {
            let [a, axis] = args.bind(["array", "axis"], 1);
            let a = asarray(&a.expect("required"), None);
            let axis = one_axis(axis).unwrap_or(0);
            let mut rows = vec![];
            for row in got(got(a.swapaxes(0, axis)).rows()) {
                let row = Operand::array(row);
                rows.push(match rows.last() {
                    None => row.array,
                    Some(before) => {
                        let before = Operand::array(Nd::clone(before));
                        got(np::apply(name, &[before, row]))
                    }
                });
            }
            if rows.is_empty() {
                return Ok(object(a));
            }
            let r = got(got(np::stack(&rows, 0)).swapaxes(0, axis));
            let logical = matches!(name, "logical_and" | "logical_or" | "logical_xor");
            let is_bool = logical && r.dtype() != DType::Object;
            object(if is_bool {
                got(r.as_type(DType::Bool))
            } else {
                r
            })
        }
        _ => return Err(args),
    })
}

fn linalg(name: &str, mut args: Args) -> Result<Obj, Args> {
    use np::linalg as la;
    Ok(match name {
        "norm" => {
            let keepdims = truthy(args.take("keepdims"), false);
            let [a, ord, axis] = args.bind(["x", "ord", "axis"], 1);
            let a = asarray(&a.expect("required"), None);
            // (the 2-norm of a vector is the default one)
            let plain = match &ord {
                None | Some(Obj::None) => true,
                Some(Obj::Int(n)) => *n == Int::from(2) && (a.ndim() == 1 || axis.is_some()),
                Some(_) => false,
            };
            if !plain {
                let axis = axis.unwrap_or(Obj::None);
                let given = vec![object(a), ord.expect("not None"), axis, Obj::Bool(keepdims)];
                let f = super::member("numpy._written", "norm_of").expect("it is in the source");
                return Ok(dispatch::call(&f, given, vec![]));
            }
            match one_axis(axis) {
                None if !keepdims => item::scalar(np::FLOAT64, Scalar::Float(got(la::norm(&a)))),
                axis => {
                    let how = Along {
                        axis: axis.map(|i| vec![i]),
                        keepdims,
                    };
                    to_obj(got(la::norm_along(&a, &how)))
                }
            }
        }
        "solve" => {
            let [a, b] = required(args.bind(["a", "b"], 2));
            object(got(la::solve(&asarray(&a, None), &asarray(&b, None))))
        }
        "inv" | "det" | "matrix_rank" => {
            let [o] = required(args.bind(["a"], 1));
            let a = asarray(&o, None);
            match name {
                "inv" => {
                    let r = got(la::inv(&a));
                    if matches!(&o, Obj::Py(p) if p.class() == "numpy.matrix") {
                        array::matrix(&r)
                    } else {
                        object(r)
                    }
                }
                "det" => to_obj(got(la::det(&a))),
                _ => item::scalar(np::INT64, Scalar::Int(got(la::matrix_rank(&a)).into())),
            }
        }
        "cholesky" => {
            let [a] = required(args.bind(["a"], 1));
            object(got(la::cholesky(&asarray(&a, None))))
        }
        "eigvals" => {
            let [a] = required(args.bind(["a"], 1));
            object(got(la::eigvals(&asarray(&a, None))))
        }
        "matrix_power" => {
            let [a, n] = required(args.bind(["a", "n"], 2));
            object(got(la::matrix_power(&asarray(&a, None), small(&n))))
        }
        _ => return Err(args),
    })
}
