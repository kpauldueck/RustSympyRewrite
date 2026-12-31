//! Functions that make arrays: of numbers in even steps, of other arrays
//! put together, and of chosen items.

use crate::array::{Buf, broadcast_shapes, shape_text};
use crate::cmath::{self, C};
use crate::reduce::{divide, extend};
use crate::{DType, Error, NdArray, Object, Operand, Result, Scalar, apply};

/// The type that arrays put together have.
pub fn result_type<O: Object>(arrays: &[NdArray<O>]) -> Option<DType> {
    arrays.iter().map(NdArray::dtype).reduce(DType::promote)
}

/// `numpy.zeros(shape, dtype)`.
pub fn zeros<O: Object>(shape: &[usize], dtype: DType) -> NdArray<O> {
    let n = crate::total(shape, dtype);
    NdArray::new(shape.to_vec(), dtype, Buf::zeros(dtype, n))
}

/// `numpy.full(shape, x)`: `x` broadcast to the shape.
pub fn full<O: Object>(shape: &[usize], x: &NdArray<O>, dtype: DType) -> Result<NdArray<O>> {
    crate::total(shape, dtype);
    x.broadcast_to(shape)?.astype(dtype)
}

pub fn ones<O: Object>(shape: &[usize], dtype: DType) -> Result<NdArray<O>> {
    let one = match dtype {
        DType::Object => NdArray::objects(vec![], vec![O::from_scalar(Scalar::Int(1))]),
        t => NdArray::scalar(t, t.cast(Scalar::Int(1), false)?),
    };
    full(shape, &one, dtype)
}

/// `numpy.eye(n, m, k)`.
pub fn eye<O: Object>(n: usize, m: usize, k: isize, dtype: DType) -> Result<NdArray<O>> {
    let out = zeros(&[n, m], dtype);
    let line = out.diagonal(k)?;
    line.set(&[crate::Index::Ellipsis], &ones(&[], dtype)?)?;
    Ok(out)
}

/// `numpy.diag(v, k)`.
pub fn diag<O: Object>(v: &NdArray<O>, k: isize) -> Result<NdArray<O>> {
    match v.ndim() {
        1 => {
            let n = v.size() + k.unsigned_abs();
            let out = zeros(&[n, n], v.dtype());
            out.diagonal(k)?.set(&[crate::Index::Ellipsis], v)?;
            Ok(out)
        }
        2 => v.diagonal(k),
        _ => Err(Error::value("Input must be 1- or 2-d.")),
    }
}

fn number_of_samples(num: i64) -> Result<usize> {
    let n = usize::try_from(num)
        .map_err(|_| Error::value(format!("Number of samples, {num}, must be non-negative.")))?;
    Ok(crate::total(&[n], crate::FLOAT64))
}

/// `numpy.linspace(start, stop, num, endpoint)` of reals.
pub fn linspace(start: f64, stop: f64, num: i64, endpoint: bool) -> Result<Vec<f64>> {
    let num = number_of_samples(num)?;
    let delta = stop - start;
    let div = num as f64 - if endpoint { 1.0 } else { 0.0 };
    let step = delta / div;
    let mut y: Vec<f64> = (0..num)
        .map(|k| {
            let k = k as f64;
            let y = if div <= 0.0 {
                k * delta
            } else if step == 0.0 {
                k / div * delta
            } else {
                k * step
            };
            y + start
        })
        .collect();
    if endpoint && num > 1 {
        y[num - 1] = stop;
    }
    Ok(y)
}

/// The same between complex numbers.
pub fn linspace_complex(start: C, stop: C, num: i64) -> Result<Vec<C>> {
    let num = number_of_samples(num)?;
    let delta = (stop.0 - start.0, stop.1 - start.1);
    let div = num as f64 - 1.0;
    let step = divide(delta, (div, 0.0));
    let mut y: Vec<C> = (0..num)
        .map(|k| {
            let k = (k as f64, 0.0);
            let y = if div <= 0.0 {
                cmath::mul(k, delta)
            } else if step == (0.0, 0.0) {
                cmath::mul(divide(k, (div, 0.0)), delta)
            } else {
                cmath::mul(k, step)
            };
            (y.0 + start.0, y.1 + start.1)
        })
        .collect();
    if num > 1 {
        y[num - 1] = stop;
    }
    Ok(y)
}

/// `numpy.arange(start, stop, step)` of floats.
pub fn arange(start: f64, stop: f64, step: f64) -> Vec<f64> {
    let n = ((stop - start) / step).ceil();
    crate::total(&[n.max(0.0) as usize], crate::FLOAT64);
    // (numpy adds the difference of the first two, not the step)
    let delta = (start + step) - start;
    (0..n.max(0.0) as usize)
        .map(|i| match i {
            1 => start + step,
            _ => start + i as f64 * delta,
        })
        .collect()
}

/// The same of integers.
pub fn arange_int(start: i64, stop: i64, step: i64) -> Result<Vec<i64>> {
    if step == 0 {
        return Err(Error::value("Maximum allowed size exceeded"));
    }
    let up = step > 0;
    if up == (start < stop) {
        let n = start.abs_diff(stop).div_ceil(step.unsigned_abs());
        crate::total(&[usize::try_from(n).unwrap_or(usize::MAX)], crate::INT64);
    }
    Ok(std::iter::successors(Some(start), |i| i.checked_add(step))
        .take_while(|i| if up { *i < stop } else { *i > stop })
        .collect())
}

/// `numpy.concatenate(arrays, axis)`.
pub fn concatenate<O: Object>(arrays: &[NdArray<O>], axis: isize) -> Result<NdArray<O>> {
    let Some(first) = arrays.first() else {
        return Err(Error::value("need at least one array to concatenate"));
    };
    if arrays.iter().any(|a| a.ndim() == 0) {
        return Err(Error::value(
            "zero-dimensional arrays cannot be concatenated",
        ));
    }
    let at = first.axis(axis)?;
    for (i, a) in arrays.iter().enumerate() {
        if a.ndim() != first.ndim() {
            return Err(Error::value(format!(
                "all the input array dimensions except for the concatenation axis must match exactly, but along dimension 0, the array at index 0 has {} dimension(s) and the array at index {i} has {} dimension(s)",
                first.ndim(),
                a.ndim()
            )));
        }
        for d in (0..a.ndim()).filter(|d| *d != at) {
            if a.shape()[d] != first.shape()[d] {
                return Err(Error::value(format!(
                    "all the input array dimensions except for the concatenation axis must match exactly, but along dimension {d}, the array at index 0 has size {} and the array at index {i} has size {}",
                    first.shape()[d],
                    a.shape()[d]
                )));
            }
        }
    }
    let t = result_type(arrays).expect("one at least");
    let mut shape = first.shape().to_vec();
    shape[at] = arrays.iter().map(|a| a.shape()[at]).sum();
    let out = zeros(&shape, t);
    let mut start = 0;
    for a in arrays {
        let end = start + a.shape()[at] as isize;
        let mut index = vec![crate::Index::Slice(None, None, None); at];
        index.push(crate::Index::Slice(Some(start), Some(end), None));
        out.set(&index, a)?;
        start = end;
    }
    Ok(out)
}

/// `numpy.stack(arrays, axis)`.
pub fn stack<O: Object>(arrays: &[NdArray<O>], axis: isize) -> Result<NdArray<O>> {
    if arrays.is_empty() {
        return Err(Error::value("need at least one array to stack"));
    }
    if arrays.iter().any(|a| a.shape() != arrays[0].shape()) {
        return Err(Error::value("all input arrays must have the same shape"));
    }
    let with: Result<Vec<_>> = arrays.iter().map(|a| a.expand_dims(axis)).collect();
    concatenate(&with?, axis)
}

/// `numpy.atleast_2d(a)`.
pub fn atleast_2d<O: Object>(a: &NdArray<O>) -> Result<NdArray<O>> {
    match a.ndim() {
        0 => a.reshape(&[1, 1]),
        1 => a.expand_dims(0),
        _ => Ok(a.clone()),
    }
}

/// `numpy.kron(a, b)`.
pub fn kron<O: Object>(a: &NdArray<O>, b: &NdArray<O>) -> Result<NdArray<O>> {
    let rank = a.ndim().max(b.ndim());
    let padded = |a: &NdArray<O>| [vec![1; rank - a.ndim()], a.shape().to_vec()].concat();
    let (s, t) = (padded(a), padded(b));
    let (mut left, mut right, mut shape) = (vec![], vec![], vec![]);
    for (m, n) in s.iter().zip(&t) {
        left.extend([*m as isize, 1]);
        right.extend([1, *n as isize]);
        shape.push((m * n) as isize);
    }
    let (m, n) = (a.size(), b.size());
    crate::total(
        &[m.saturating_mul(n)],
        result_type(&[a.clone(), b.clone()]).expect("two"),
    );
    let r = apply(
        "multiply",
        &[
            Operand::array(a.reshape(&left)?),
            Operand::array(b.reshape(&right)?),
        ],
    )?;
    r.reshape(&shape)
}

/// `numpy.where(condition, x, y)`.
pub fn choose<O: Object>(
    condition: &NdArray<O>,
    x: &Operand<O>,
    y: &Operand<O>,
) -> Result<NdArray<O>> {
    let shape = broadcast_shapes(&[condition.shape(), x.array.shape(), y.array.shape()])?;
    let t = match (x.python, y.python) {
        (true, false) => y.array.dtype().promote_python(x.array.dtype()),
        (false, true) => x.array.dtype().promote_python(y.array.dtype()),
        _ => x.array.dtype().promote(y.array.dtype()),
    };
    let which = condition.broadcast_to(&shape)?.to_bools();
    let n = which.len();
    let mut both = x.array.broadcast_to(&shape)?.astype(t)?.to_buf();
    extend(&mut both, y.array.broadcast_to(&shape)?.astype(t)?.to_buf());
    let places: Vec<usize> = (which.iter().enumerate())
        .map(|(i, first)| if *first { i } else { n + i })
        .collect();
    Ok(NdArray::new(shape, t, both.pick(&places)))
}

/// `numpy.select(conditions, choices, default)`.
pub fn select<O: Object>(
    conditions: &[NdArray<O>],
    choices: &[Operand<O>],
    default: &Operand<O>,
) -> Result<NdArray<O>> {
    if conditions.len() != choices.len() {
        return Err(Error::value(
            "list of cases must be same length as list of conditions",
        ));
    }
    if conditions.is_empty() {
        return Err(Error::value(
            "select with an empty condition list is not possible",
        ));
    }
    if let Some(i) = conditions.iter().position(|c| c.dtype() != DType::Bool) {
        return Err(Error::type_error(format!(
            "invalid entry {i} in condlist: should be boolean ndarray"
        )));
    }
    let all: Vec<&Operand<O>> = choices.iter().chain([default]).collect();
    let strong = all.iter().filter(|a| !a.python).map(|a| a.array.dtype());
    let weak = all.iter().filter(|a| a.python).map(|a| a.array.dtype());
    let t = match strong.reduce(DType::promote) {
        Some(t) => weak.fold(t, DType::promote_python),
        None => weak.reduce(DType::promote).expect("the default"),
    };
    let mut shapes: Vec<&[usize]> = conditions.iter().map(NdArray::shape).collect();
    shapes.extend(all.iter().map(|a| a.array.shape()));
    let shape = broadcast_shapes(&shapes)?;
    let mut result = default.array.broadcast_to(&shape)?.astype(t)?;
    for (c, x) in conditions.iter().zip(choices).rev() {
        let x = Operand::array(x.array.astype(t)?);
        result = choose(c, &x, &Operand::array(result))?;
    }
    if result.shape() != shape {
        return Err(Error::value(format!(
            "select gave the shape {}",
            shape_text(result.shape())
        )));
    }
    Ok(result)
}

/// `numpy.meshgrid(*axes, indexing="xy")`, or `"ij"`.
pub fn meshgrid<O: Object>(axes: &[NdArray<O>], xy: bool) -> Result<Vec<NdArray<O>>> {
    let swap = xy && axes.len() > 1;
    let mut shape: Vec<usize> = axes.iter().map(NdArray::size).collect();
    if swap {
        shape.swap(0, 1);
    }
    (axes.iter().enumerate())
        .map(|(i, a)| {
            let place = match i {
                0 | 1 if swap => 1 - i,
                i => i,
            };
            let mut along = vec![1; axes.len()];
            along[place] = a.size() as isize;
            Ok(a.reshape(&along)?.broadcast_to(&shape)?.copy())
        })
        .collect()
}

/// `numpy.tile(a, times)`.
pub fn tile<O: Object>(a: &NdArray<O>, times: &[usize]) -> Result<NdArray<O>> {
    let rank = a.ndim().max(times.len());
    let mut out = a.reshape(
        &[
            vec![1; rank - a.ndim()],
            a.shape().iter().map(|n| *n as isize).collect(),
        ]
        .concat(),
    )?;
    let first = rank - times.len();
    for (i, n) in times.iter().enumerate() {
        out = match n {
            0 => return Err(Error::not_ported("numpy.tile of nothing")),
            1 => out,
            n => {
                // (each of them has a head of its own, too)
                crate::total(&[*n, out.size()], out.dtype());
                rsympy_num::limit::before_items(*n, 160, String::new);
                concatenate(&vec![out; *n], (first + i) as isize)?
            }
        };
    }
    Ok(out.copy())
}
