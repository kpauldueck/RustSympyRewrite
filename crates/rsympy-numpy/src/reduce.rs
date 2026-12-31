//! Functions that take several items of an array together: sums, extremes,
//! counts, products of matrices.

use crate::array::Buf;
use crate::cmath::{self, C};
use crate::ufunc::{Operand, apply, complex_divide};
use crate::{DType, Error, ErrorKind, FLOAT64, INT64, NdArray, Object, Result, Scalar};

/// numpy's sum of neighbours: in pairs, so that less is lost by rounding.
fn pairwise(v: &[f64]) -> f64 {
    let n = v.len();
    if n < 8 {
        // (from -0.0, so that a sum of -0.0 stays one)
        return v.iter().fold(-0.0, |s, x| s + x);
    }
    if n <= 128 {
        let mut r: [f64; 8] = v[..8].try_into().expect("eight");
        let whole = n - n % 8;
        for chunk in v[8..whole].as_chunks::<8>().0 {
            r.iter_mut().zip(chunk).for_each(|(r, x)| *r += x);
        }
        let sum = ((r[0] + r[1]) + (r[2] + r[3])) + ((r[4] + r[5]) + (r[6] + r[7]));
        return v[whole..].iter().fold(sum, |s, x| s + x);
    }
    let half = n / 2;
    let half = half - half % 8;
    pairwise(&v[..half]) + pairwise(&v[half..])
}

/// The same for complex numbers, whose blocks are of half the size.
fn pairwise_complex(v: &[C]) -> C {
    let n = v.len();
    let add = |a: C, b: C| (a.0 + b.0, a.1 + b.1);
    if n < 4 {
        return v.iter().fold((-0.0, -0.0), |s, x| add(s, *x));
    }
    if n <= 64 {
        let mut r: [C; 4] = v[..4].try_into().expect("four");
        let whole = n - n % 4;
        for chunk in v[4..whole].as_chunks::<4>().0 {
            r.iter_mut().zip(chunk).for_each(|(r, x)| *r = add(*r, *x));
        }
        let sum = add(add(r[0], r[1]), add(r[2], r[3]));
        return v[whole..].iter().fold(sum, |s, x| add(s, *x));
    }
    let half = n / 2;
    let half = half - half % 4;
    add(pairwise_complex(&v[..half]), pairwise_complex(&v[half..]))
}

/// What a reduction is told besides the array.
#[derive(Clone, Debug, Default)]
pub struct Along {
    /// `axis`; all dimensions without it.
    pub axis: Option<Vec<isize>>,
    pub keepdims: bool,
}

impl Along {
    pub fn axis(axis: isize) -> Along {
        Along {
            axis: Some(vec![axis]),
            keepdims: false,
        }
    }
}

/// `f` of the items along the dimensions, for each place of the others. `f`
/// gets them as a one-dimensional array of its own.
fn along<O: Object, R>(
    a: &NdArray<O>,
    how: &Along,
    mut f: impl FnMut(&NdArray<O>) -> Result<R>,
) -> Result<(Vec<usize>, Vec<R>)> {
    let axes: Vec<usize> = match &how.axis {
        None => (0..a.ndim()).collect(),
        Some(axes) => axes.iter().map(|i| a.axis(*i)).collect::<Result<_>>()?,
    };
    let others: Vec<usize> = (0..a.ndim()).filter(|i| !axes.contains(i)).collect();
    let mut order = others.clone();
    order.extend((0..a.ndim()).filter(|i| axes.contains(i)));
    let order: Vec<isize> = order.into_iter().map(|i| i as isize).collect();
    let moved = a.transpose(&order)?;
    let count: usize = others.iter().map(|i| a.shape()[*i]).product();
    let each: usize = axes.iter().map(|i| a.shape()[*i]).product();
    let flat = moved.reshape(&[count as isize, each as isize])?;
    let out = flat.rows()?.iter().map(&mut f).collect::<Result<_>>()?;
    let shape = (0..a.ndim())
        .filter_map(|i| match (axes.contains(&i), how.keepdims) {
            (false, _) => Some(a.shape()[i]),
            (true, true) => Some(1),
            (true, false) => None,
        })
        .collect();
    Ok((shape, out))
}

/// The items of `$kind` in an array that has just this kind.
macro_rules! items {
    ($a:expr, $kind:ident) => {
        match &*$a.items() {
            Buf::$kind(v) => v.clone(),
            _ => unreachable!("the type of the array"),
        }
    };
}

fn collect<O: Object>(dtype: DType, r: (Vec<usize>, Vec<Scalar>)) -> NdArray<O> {
    NdArray::new(r.0, dtype, Buf::of(dtype, r.1))
}

fn round_all(t: DType, z: C) -> C {
    (t.round(z.0), t.round(z.1))
}

/// `numpy.sum(a, axis)`.
pub fn sum<O: Object>(a: &NdArray<O>, how: &Along) -> Result<NdArray<O>> {
    total(a, how, "add")
}

/// `numpy.prod(a, axis)`.
pub fn prod<O: Object>(a: &NdArray<O>, how: &Along) -> Result<NdArray<O>> {
    total(a, how, "multiply")
}

fn total<O: Object>(a: &NdArray<O>, how: &Along, op: &str) -> Result<NdArray<O>> {
    let is_sum = op == "add";
    let t = match a.dtype() {
        DType::Bool | DType::Int(_) => INT64,
        DType::UInt(_) => DType::UInt(64),
        t => t,
    };
    let a = a.as_type(t)?;
    let first = Scalar::Int(i128::from(!is_sum));
    match t {
        DType::Object => {
            let r = along(&a, how, |row| {
                let mut v = items!(row, Object).into_iter();
                let first = v.next().unwrap_or_else(|| O::from_scalar(first));
                v.try_fold(first, |s, x| O::binary(op, &s, &x))
            })?;
            Ok(NdArray::objects(r.0, r.1))
        }
        DType::Float(_) => {
            // (the sum of the last dimension goes in pairs, any other row by
            // row; so does the sum of all if the items lie in order)
            let last = match &how.axis {
                None => true,
                Some(axes) => {
                    let axes = axes
                        .iter()
                        .map(|i| a.axis(*i))
                        .collect::<Result<Vec<_>>>()?;
                    a.ndim() == 0 || axes.contains(&(a.ndim() - 1))
                }
            };
            let r = along(&a, how, |row| {
                let v = items!(row, Float);
                Ok(Scalar::Float(t.round(match (is_sum, last) {
                    (true, true) => 0.0 + pairwise(&v),
                    (true, false) => v.iter().sum(),
                    (false, _) => v.iter().product(),
                })))
            })?;
            Ok(collect(t, r))
        }
        DType::Complex(_) => {
            let r = along(&a, how, |row| {
                let v = items!(row, Complex);
                let z = if is_sum {
                    let z = pairwise_complex(&v);
                    (0.0 + z.0, 0.0 + z.1)
                } else {
                    v.into_iter().fold((1.0, 0.0), cmath::mul)
                };
                Ok(Scalar::Complex(round_all(t, z)))
            })?;
            Ok(collect(t, r))
        }
        _ => {
            let r = along(&a, how, |row| {
                let v = items!(row, Int);
                let n = if is_sum {
                    v.into_iter().fold(0, i64::wrapping_add)
                } else {
                    v.into_iter().fold(1, i64::wrapping_mul)
                };
                Ok(Scalar::Int(t.int_value(n)))
            })?;
            Ok(collect(t, r))
        }
    }
}

/// `numpy.mean(a, axis)`.
pub fn mean<O: Object>(a: &NdArray<O>, how: &Along) -> Result<NdArray<O>> {
    let whole = a.dtype().is_integer() || a.dtype() == DType::Bool;
    let a = if whole { a.astype(FLOAT64)? } else { a.clone() };
    let s = sum(&a, how)?;
    let n = a.size().checked_div(s.size()).unwrap_or(0);
    apply(
        "divide",
        &[Operand::array(s), Operand::python(Scalar::Int(n as i128))],
    )
}

/// `numpy.var(a, axis, ddof=ddof)`.
pub fn var<O: Object>(a: &NdArray<O>, how: &Along, ddof: f64) -> Result<NdArray<O>> {
    let kept = Along {
        keepdims: true,
        ..how.clone()
    };
    let mean = mean(a, &kept)?;
    let d = apply(
        "subtract",
        &[Operand::array(a.clone()), Operand::array(mean)],
    )?;
    let squares = if matches!(d.dtype(), DType::Complex(_)) {
        let c = apply("conjugate", &[Operand::array(d.clone())])?;
        real(&apply("multiply", &[Operand::array(d), Operand::array(c)])?)?
    } else {
        apply("multiply", &[Operand::array(d.clone()), Operand::array(d)])?
    };
    let s = sum(&squares, how)?;
    let n = a.size().checked_div(s.size()).unwrap_or(0) as f64;
    apply(
        "divide",
        &[
            Operand::array(s),
            Operand::python(Scalar::Float((n - ddof).max(0.0))),
        ],
    )
}

/// `numpy.std(a, axis, ddof=ddof)`.
pub fn std<O: Object>(a: &NdArray<O>, how: &Along, ddof: f64) -> Result<NdArray<O>> {
    apply("sqrt", &[Operand::array(var(a, how, ddof)?)])
}

/// `numpy.real(a)`.
pub fn real<O: Object>(a: &NdArray<O>) -> Result<NdArray<O>> {
    part(a, 0)
}

/// `numpy.imag(a)`.
pub fn imag<O: Object>(a: &NdArray<O>) -> Result<NdArray<O>> {
    part(a, 1)
}

fn part<O: Object>(a: &NdArray<O>, which: usize) -> Result<NdArray<O>> {
    let to = a.dtype().real();
    Ok(match &*a.items() {
        Buf::Complex(v) => {
            let v = v
                .iter()
                .map(|z| if which == 0 { z.0 } else { z.1 })
                .collect();
            NdArray::new(a.shape().to_vec(), to, Buf::Float(v))
        }
        // (numpy asks the array, not its items)
        _ if which == 0 => a.clone(),
        _ => NdArray::new(a.shape().to_vec(), to, Buf::zeros(to, a.size())),
    })
}

/// `numpy.all(a, axis)` and `numpy.any(a, axis)` of numbers.
pub fn all<O: Object>(a: &NdArray<O>, how: &Along) -> Result<NdArray<O>> {
    let (shape, v) = along(a, how, |row| Ok(row.to_bools().into_iter().all(|x| x)))?;
    Ok(NdArray::bools(shape, v))
}

pub fn any<O: Object>(a: &NdArray<O>, how: &Along) -> Result<NdArray<O>> {
    let (shape, v) = along(a, how, |row| Ok(row.to_bools().into_iter().any(|x| x)))?;
    Ok(NdArray::bools(shape, v))
}

/// The place of the first smallest (`largest`: largest) item; a nan is both.
fn extreme<O: Object>(row: &NdArray<O>, largest: bool) -> Result<usize> {
    fn find<T>(v: &[T], better: impl Fn(&T, &T) -> bool, is_nan: impl Fn(&T) -> bool) -> usize {
        if let Some(i) = v.iter().position(is_nan) {
            return i;
        }
        (1..v.len()).fold(0, |best, i| if better(&v[i], &v[best]) { i } else { best })
    }
    if row.size() == 0 {
        let name = if largest { "maximum" } else { "minimum" };
        return Err(Error::value(format!(
            "zero-size array to reduction operation {name} which has no identity"
        )));
    }
    let t = row.dtype();
    Ok(match &*row.items() {
        Buf::Bool(v) => find(v, |x, y| if largest { x > y } else { x < y }, |_| false),
        Buf::Int(v) => find(
            v,
            |x, y| {
                let (x, y) = (t.int_value(*x), t.int_value(*y));
                if largest { x > y } else { x < y }
            },
            |_| false,
        ),
        Buf::Float(v) => find(
            v,
            |x, y| if largest { x > y } else { x < y },
            |x| x.is_nan(),
        ),
        Buf::Complex(v) => {
            let op = if largest { "greater" } else { "less" };
            find(
                v,
                |x, y| crate::ufunc::complex_compare(op, *x, *y),
                |z| z.0.is_nan() || z.1.is_nan(),
            )
        }
        Buf::Object(v) => {
            let op = if largest { "greater" } else { "less" };
            let mut best = 0;
            for i in 1..v.len() {
                if O::binary(op, &v[i], &v[best])?.truthy() {
                    best = i;
                }
            }
            best
        }
    })
}

/// `numpy.max(a, axis)`, or `numpy.min`.
pub fn max_or_min<O: Object>(a: &NdArray<O>, how: &Along, largest: bool) -> Result<NdArray<O>> {
    let (shape, v) = along(a, how, |row| {
        Ok(row.to_buf().pick(&[extreme(row, largest)?]))
    })?;
    let mut all = Buf::zeros(a.dtype(), 0);
    for x in v {
        extend(&mut all, x);
    }
    Ok(NdArray::new(shape, a.dtype(), all))
}

/// `numpy.argmax(a, axis)`, or `numpy.argmin`.
pub fn arg_max_or_min<O: Object>(a: &NdArray<O>, how: &Along, largest: bool) -> Result<NdArray<O>> {
    let (shape, v) = along(a, how, |row| Ok(extreme(row, largest)? as i64))?;
    Ok(NdArray::ints(shape, v))
}

/// Adds the items of `b`, which is of the same kind.
pub(crate) fn extend<O>(a: &mut Buf<O>, b: Buf<O>) {
    match (a, b) {
        (Buf::Bool(a), Buf::Bool(b)) => a.extend(b),
        (Buf::Int(a), Buf::Int(b)) => a.extend(b),
        (Buf::Float(a), Buf::Float(b)) => a.extend(b),
        (Buf::Complex(a), Buf::Complex(b)) => a.extend(b),
        (Buf::Object(a), Buf::Object(b)) => a.extend(b),
        _ => unreachable!("of one kind"),
    }
}

/// `numpy.count_nonzero(a)`.
pub fn count_nonzero<O: Object>(a: &NdArray<O>) -> usize {
    a.to_bools().into_iter().filter(|x| *x).count()
}

/// `numpy.nonzero(a)`: the indices of the items that are not zero, one array
/// for each dimension.
pub fn nonzero<O: Object>(a: &NdArray<O>) -> Vec<NdArray<O>> {
    let places: Vec<usize> = (a.to_bools().into_iter().enumerate())
        .filter_map(|(i, x)| x.then_some(i))
        .collect();
    let shape = if a.ndim() == 0 { &[1][..] } else { a.shape() };
    let mut out = vec![];
    let mut below: usize = shape.iter().product();
    for n in shape {
        below /= (*n).max(1);
        let v = places
            .iter()
            .map(|p| (p / below.max(1) % n) as i64)
            .collect();
        out.push(NdArray::ints(vec![places.len()], v));
    }
    out
}

/// `numpy.cumsum(a, axis)`.
pub fn cumsum<O: Object>(a: &NdArray<O>, axis: Option<isize>) -> Result<NdArray<O>> {
    let a = match axis {
        None => a.ravel(),
        Some(_) => a.clone(),
    };
    let axis = axis.unwrap_or(0);
    let t = match a.dtype() {
        DType::Bool | DType::Int(_) => INT64,
        DType::UInt(_) => DType::UInt(64),
        t => t,
    };
    let last = a.ndim() as isize - 1;
    let moved = a.as_type(t)?.swapaxes(axis, last)?;
    let mut all: Buf<O> = Buf::zeros(t, 0);
    let width = *moved.shape().last().expect("a dimension");
    let flat = moved.reshape(&[-1, width as isize])?;
    for row in flat.rows()? {
        let mut row = row.to_buf();
        match &mut row {
            Buf::Int(v) => (1..v.len()).for_each(|i| v[i] = v[i].wrapping_add(v[i - 1])),
            Buf::Float(v) => (1..v.len()).for_each(|i| v[i] = t.round(v[i - 1] + v[i])),
            Buf::Complex(v) => (1..v.len()).for_each(|i| {
                v[i] = round_all(t, (v[i - 1].0 + v[i].0, v[i - 1].1 + v[i].1));
            }),
            Buf::Object(v) => {
                for i in 1..v.len() {
                    v[i] = O::binary("add", &v[i - 1], &v[i])?;
                }
            }
            Buf::Bool(_) => unreachable!("integers by now"),
        }
        extend(&mut all, row);
    }
    let shape = moved.shape().to_vec();
    NdArray::new(shape, t, all).swapaxes(axis, last)
}

/// `numpy.dot(a, b)` for the sum over the last dimension of `a` and the last
/// but one of `b`.
pub fn dot<O: Object>(a: &NdArray<O>, b: &NdArray<O>) -> Result<NdArray<O>> {
    if a.ndim() == 0 || b.ndim() == 0 {
        return apply(
            "multiply",
            &[Operand::array(a.clone()), Operand::array(b.clone())],
        );
    }
    let n = *a.shape().last().expect("a dimension");
    let (b_rows, b_moved) = match b.ndim() {
        1 => (b.shape()[0], b.clone()),
        r => (
            b.shape()[r - 2],
            b.swapaxes(r as isize - 2, r as isize - 1)?,
        ),
    };
    if n != b_rows {
        let text = crate::array::shape_text;
        return Err(Error::value(format!(
            "shapes {} and {} not aligned: {n} (dim {}) != {b_rows} (dim {})",
            text(a.shape()),
            text(b.shape()),
            a.ndim() - 1,
            b.ndim().saturating_sub(2),
        )));
    }
    let mut shape = a.shape()[..a.ndim() - 1].to_vec();
    shape.extend(&b_moved.shape()[..b.ndim() - 1]);
    let t = a.dtype().promote(b.dtype());
    let (x, y) = (a.as_type(t)?.to_buf(), b_moved.as_type(t)?.to_buf());
    Ok(NdArray::new(shape, t, products(t, &x, &y, n)?))
}

/// The sums of products of each `n` items of `x` with each `n` of `y`.
fn products<O: Object>(t: DType, x: &Buf<O>, y: &Buf<O>, n: usize) -> Result<Buf<O>> {
    fn each<T, R>(x: &[T], y: &[T], n: usize, mut f: impl FnMut(&[T], &[T]) -> R) -> Vec<R> {
        let shape = [x.len() / n, y.len() / n];
        let mut out = Vec::with_capacity(crate::total(&shape, crate::COMPLEX128));
        for row in x.chunks_exact(n) {
            for column in y.chunks_exact(n) {
                rsympy_num::limit::tick();
                out.push(f(row, column));
            }
        }
        out
    }
    if n == 0 {
        return Err(Error::not_ported("the product of empty matrices"));
    }
    Ok(match (x, y) {
        (Buf::Float(x), Buf::Float(y)) => Buf::Float(each(x, y, n, |a, b| {
            t.round(a.iter().zip(b).map(|(a, b)| a * b).sum())
        })),
        (Buf::Complex(x), Buf::Complex(y)) => Buf::Complex(each(x, y, n, |a, b| {
            let z = a.iter().zip(b).fold((0.0, 0.0), |s: C, (a, b)| {
                let p = cmath::mul(*a, *b);
                (s.0 + p.0, s.1 + p.1)
            });
            round_all(t, z)
        })),
        (Buf::Int(x), Buf::Int(y)) => Buf::Int(each(x, y, n, |a, b| {
            t.wrap(
                a.iter()
                    .zip(b)
                    .fold(0i64, |s, (a, b)| s.wrapping_add(a.wrapping_mul(*b))),
            )
        })),
        (Buf::Bool(x), Buf::Bool(y)) => {
            Buf::Bool(each(x, y, n, |a, b| a.iter().zip(b).any(|(a, b)| *a && *b)))
        }
        (Buf::Object(x), Buf::Object(y)) => Buf::Object(
            each(x, y, n, |a, b| {
                let mut sum = O::binary("multiply", &a[0], &b[0])?;
                for (a, b) in a[1..].iter().zip(&b[1..]) {
                    sum = O::binary("add", &sum, &O::binary("multiply", a, b)?)?;
                }
                Ok(sum)
            })
            .into_iter()
            .collect::<Result<_>>()?,
        ),
        _ => unreachable!("of one type"),
    })
}

/// `a @ b`.
pub fn matmul<O: Object>(a: &NdArray<O>, b: &NdArray<O>) -> Result<NdArray<O>> {
    if a.ndim() == 0 || b.ndim() == 0 {
        return Err(Error::value(format!(
            "matmul: Input operand {} does not have enough dimensions (has 0, gufunc core with signature (n?,k),(k,m?)->(n?,m?) requires 1)",
            usize::from(a.ndim() != 0)
        )));
    }
    let n = *a.shape().last().expect("a dimension");
    let m = if b.ndim() == 1 {
        b.shape()[0]
    } else {
        b.shape()[b.ndim() - 2]
    };
    if n != m {
        return Err(Error::value(format!(
            "matmul: Input operand 1 has a mismatch in its core dimension 0, with gufunc signature (n?,k),(k,m?)->(n?,m?) (size {m} is different from {n})"
        )));
    }
    if a.ndim() <= 2 && b.ndim() <= 2 {
        return dot(a, b);
    }
    // stacks of matrices
    let (row, column) = (a.ndim() == 1, b.ndim() == 1);
    let a = if row { a.expand_dims(0)? } else { a.clone() };
    let b = if column {
        b.expand_dims(-1)?
    } else {
        b.clone()
    };
    let (outer_a, inner_a) = a.shape().split_at(a.ndim() - 2);
    let (outer_b, inner_b) = b.shape().split_at(b.ndim() - 2);
    let outer = crate::broadcast_shapes(&[outer_a, outer_b])?;
    let stack = |a: &NdArray<O>, inner: &[usize]| -> Result<Vec<NdArray<O>>> {
        let full = a.broadcast_to(&[&outer[..], inner].concat())?;
        full.reshape(&[-1, inner[0] as isize, inner[1] as isize])?
            .rows()
    };
    let t = a.dtype().promote(b.dtype());
    let mut all = Buf::zeros(t, 0);
    for (x, y) in stack(&a, inner_a)?.iter().zip(stack(&b, inner_b)?) {
        extend(&mut all, dot(x, &y)?.to_buf());
    }
    let mut shape = outer;
    if !row {
        shape.push(inner_a[0]);
    }
    if !column {
        shape.push(inner_b[1]);
    }
    Ok(NdArray::new(shape, t, all))
}

/// `numpy.einsum(subscripts, *arrays)`: sums of products by the letters of
/// the dimensions.
pub fn einsum<O: Object>(subscripts: &str, arrays: &[NdArray<O>]) -> Result<NdArray<O>> {
    let text: String = subscripts.chars().filter(|c| *c != ' ').collect();
    if text.contains('.') {
        return Err(Error::not_ported("einsum with '...'"));
    }
    let (inputs, output) = match text.split_once("->") {
        Some((i, o)) => (i, Some(o.to_string())),
        None => (&text[..], None),
    };
    let inputs: Vec<Vec<char>> = inputs.split(',').map(|s| s.chars().collect()).collect();
    if inputs.len() != arrays.len() {
        return Err(Error::value(
            "more operands provided to einstein sum function than specified in the subscripts string",
        ));
    }
    let count = |c: char| inputs.iter().flatten().filter(|d| **d == c).count();
    let output: Vec<char> = match output {
        Some(o) => o.chars().collect(),
        None => {
            // the letters that come once, sorted
            let mut once: Vec<char> = inputs
                .iter()
                .flatten()
                .copied()
                .filter(|c| count(*c) == 1)
                .collect();
            once.sort_unstable();
            once
        }
    };
    let mut letters = output.clone();
    for c in inputs.iter().flatten() {
        if !letters.contains(c) {
            letters.push(*c);
        }
    }
    let mut sizes = vec![1usize; letters.len()];
    let place = |c: char| letters.iter().position(|d| *d == c).expect("listed");
    for (names, a) in inputs.iter().zip(arrays) {
        if names.len() != a.ndim() {
            return Err(Error::value(format!(
                "einstein sum subscripts string contains too many subscripts for operand {}",
                a.ndim()
            )));
        }
        for (c, n) in names.iter().zip(a.shape()) {
            let size = &mut sizes[place(*c)];
            if *size != 1 && *n != 1 && *size != *n {
                return Err(Error::value(format!(
                    "operands could not be broadcast together with remapped shapes: '{c}' has the lengths {size} and {n}"
                )));
            }
            *size = (*size).max(*n);
        }
    }
    if output.iter().any(|c| count(*c) == 0) {
        return Err(Error::value(
            "einstein sum subscripts string included output subscript which never appeared in an input",
        ));
    }
    // each array spread over all letters, then multiplied and summed
    let mut product: Option<NdArray<O>> = None;
    for (names, a) in inputs.iter().zip(arrays) {
        let mut strides = vec![0isize; letters.len()];
        for (d, c) in names.iter().enumerate() {
            if a.shape()[d] != 1 {
                strides[place(*c)] += a.strides[d];
            }
        }
        crate::total(&sizes, a.dtype());
        let full = a.view(a.offset, sizes.clone(), strides);
        product = Some(match product {
            None => full,
            Some(p) => apply("multiply", &[Operand::array(p), Operand::array(full)])?,
        });
    }
    let product = product.ok_or_else(|| Error::value("no arrays for einsum"))?;
    let gone: Vec<isize> = (output.len()..letters.len()).map(|i| i as isize).collect();
    if gone.is_empty() {
        return Ok(product.copy());
    }
    let t = product.dtype();
    let how = Along {
        axis: Some(gone),
        keepdims: false,
    };
    // (einsum keeps the type, where sum() goes to int64)
    sum(&product, &how)?.as_type(t)
}

/// `numpy.isclose(a, b, rtol, atol, equal_nan)`.
pub fn isclose<O: Object>(
    a: &NdArray<O>,
    b: &NdArray<O>,
    (rtol, atol): (f64, f64),
    equal_nan: bool,
) -> Result<NdArray<O>> {
    let shape = crate::broadcast_shapes(&[a.shape(), b.shape()])?;
    if a.dtype() == DType::Object || b.dtype() == DType::Object {
        return Err(Error::type_error(
            "ufunc 'isfinite' not supported for the input types, and the inputs could not be safely coerced to any supported types according to the casting rule ''safe''",
        ));
    }
    let (x, y) = (
        a.broadcast_to(&shape)?.to_complexes()?,
        b.broadcast_to(&shape)?.to_complexes()?,
    );
    let nan = |z: &C| z.0.is_nan() || z.1.is_nan();
    let finite = |z: &C| z.0.is_finite() && z.1.is_finite();
    let size = |z: &C| {
        if z.1 == 0.0 {
            z.0.abs()
        } else {
            crate::ufunc::complex_abs(*z)
        }
    };
    let close = x.iter().zip(&y).map(|(x, y)| {
        if finite(y) {
            size(&(x.0 - y.0, x.1 - y.1)) <= atol + rtol * size(y)
        } else {
            x == y || equal_nan && nan(x) && nan(y)
        }
    });
    Ok(NdArray::bools(shape, close.collect()))
}

/// `numpy.array_equal(a, b)`.
pub fn array_equal<O: Object>(a: &NdArray<O>, b: &NdArray<O>) -> Result<bool> {
    if a.shape() != b.shape() {
        return Ok(false);
    }
    let same = apply(
        "equal",
        &[Operand::array(a.clone()), Operand::array(b.clone())],
    )?;
    Ok(same.to_bools().into_iter().all(|x| x))
}

/// `numpy.trapezoid(y, x)` of one dimension.
pub fn trapezoid(y: &[f64], x: &[f64]) -> f64 {
    let parts: Vec<f64> = (1..y.len())
        .map(|i| (x[i] - x[i - 1]) * (y[i] + y[i - 1]) / 2.0)
        .collect();
    0.0 + pairwise(&parts)
}

/// `numpy.sort(a, axis=-1)`.
pub fn sort<O: Object>(a: &NdArray<O>) -> Result<NdArray<O>> {
    let places = argsort(a)?;
    let width = *a.shape().last().ok_or_else(|| {
        Error::new(
            ErrorKind::Axis,
            "axis -1 is out of bounds for array of dimension 0",
        )
    })?;
    let Buf::Int(places) = places.to_buf() else {
        unreachable!("integers")
    };
    let places: Vec<usize> = (places.iter().enumerate())
        .map(|(i, p)| i / width * width + *p as usize)
        .collect();
    Ok(NdArray::new(
        a.shape().to_vec(),
        a.dtype(),
        a.to_buf().pick(&places),
    ))
}

/// `numpy.argsort(a, axis=-1, kind="stable")`.
pub fn argsort<O: Object>(a: &NdArray<O>) -> Result<NdArray<O>> {
    let last = a.ndim() as isize - 1;
    let (_, rows) = along(a, &Along::axis(last), |row| {
        let mut order: Vec<usize> = (0..row.size()).collect();
        let t = row.dtype();
        // (a nan is larger than all)
        let float = |x: f64, y: f64| x.partial_cmp(&y).unwrap_or(x.is_nan().cmp(&y.is_nan()));
        match &*row.items() {
            Buf::Bool(v) => order.sort_by_key(|i| v[*i]),
            Buf::Int(v) => order.sort_by_key(|i| t.int_value(v[*i])),
            Buf::Float(v) => order.sort_by(|i, j| float(v[*i], v[*j])),
            Buf::Complex(v) => {
                order.sort_by(|i, j| float(v[*i].0, v[*j].0).then(float(v[*i].1, v[*j].1)));
            }
            Buf::Object(v) => {
                let mut failed = None;
                order.sort_by(|i, j| {
                    let mut less = |a: &O, b: &O| match O::binary("less", a, b) {
                        Ok(x) => x.truthy(),
                        Err(e) => {
                            failed = Some(e);
                            false
                        }
                    };
                    if less(&v[*i], &v[*j]) {
                        std::cmp::Ordering::Less
                    } else if less(&v[*j], &v[*i]) {
                        std::cmp::Ordering::Greater
                    } else {
                        std::cmp::Ordering::Equal
                    }
                });
                if let Some(e) = failed {
                    return Err(e);
                }
            }
        }
        Ok(order)
    })?;
    let v = rows.into_iter().flatten().map(|i| i as i64).collect();
    Ok(NdArray::ints(a.shape().to_vec(), v))
}

/// `numpy.divide` of two complex numbers, for other modules.
pub(crate) fn divide(a: C, b: C) -> C {
    complex_divide(a, b)
}
