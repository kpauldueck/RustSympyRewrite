//! `numpy.ndarray`: items in a block of memory that several arrays can
//! share, and how each array walks through it.

use std::cell::{Ref, RefCell};
use std::rc::Rc;

use crate::cmath::C;
use crate::{DType, Error, ErrorKind, Object, Result, Scalar};

/// The memory of an array.
#[derive(Clone, Debug, PartialEq)]
pub enum Buf<O> {
    Bool(Vec<bool>),
    /// Integers of every size; a `uint64` has the `i64` of the same bits.
    Int(Vec<i64>),
    /// Floats of every size.
    Float(Vec<f64>),
    Complex(Vec<C>),
    Object(Vec<O>),
}

/// `$body` with `$v` bound to the vector of the buffer.
macro_rules! on_vec {
    ($buf:expr, $v:ident => $body:expr) => {
        match $buf {
            Buf::Bool($v) => $body,
            Buf::Int($v) => $body,
            Buf::Float($v) => $body,
            Buf::Complex($v) => $body,
            Buf::Object($v) => $body,
        }
    };
}

/// The buffer of the same kind as `$buf`, of what `$body` makes of its vector.
macro_rules! map_vec {
    ($buf:expr, $v:ident => $body:expr) => {
        match $buf {
            Buf::Bool($v) => Buf::Bool($body),
            Buf::Int($v) => Buf::Int($body),
            Buf::Float($v) => Buf::Float($body),
            Buf::Complex($v) => Buf::Complex($body),
            Buf::Object($v) => Buf::Object($body),
        }
    };
}

impl<O: Object> Buf<O> {
    pub fn len(&self) -> usize {
        on_vec!(self, v => v.len())
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The items at these places.
    pub fn pick(&self, places: &[usize]) -> Buf<O> {
        map_vec!(self, v => places.iter().filter_map(|i| v.get(*i)).cloned().collect())
    }

    /// `n` zeros.
    pub fn zeros(dtype: DType, n: usize) -> Buf<O> {
        crate::total(&[n], dtype);
        match dtype {
            DType::Bool => Buf::Bool(vec![false; n]),
            DType::Int(_) | DType::UInt(_) => Buf::Int(vec![0; n]),
            DType::Float(_) => Buf::Float(vec![0.0; n]),
            DType::Complex(_) => Buf::Complex(vec![(0.0, 0.0); n]),
            // (numpy's memory for objects is filled with Python's 0)
            DType::Object => Buf::Object(vec![O::from_scalar(Scalar::Int(0)); n]),
        }
    }

    /// The number at `i`, which is of the type `dtype`; `None` for an object.
    pub fn number(&self, dtype: DType, i: usize) -> Option<Scalar> {
        Some(match self {
            Buf::Bool(v) => Scalar::Bool(v[i]),
            Buf::Int(v) => Scalar::Int(dtype.int_value(v[i])),
            Buf::Float(v) => Scalar::Float(v[i]),
            Buf::Complex(v) => Scalar::Complex(v[i]),
            Buf::Object(_) => return None,
        })
    }

    /// These items, of the type `from`, as items of the type `to`.
    pub fn cast(self, from: DType, to: DType) -> Result<Buf<O>> {
        if from == to {
            return Ok(self);
        }
        match (&self, to) {
            (Buf::Object(v), _) => {
                let items: Result<Vec<Scalar>> =
                    v.iter().map(|x| to.cast(x.to_scalar(to)?, true)).collect();
                return Ok(Buf::of(to, items?));
            }
            (Buf::Int(v), DType::Float(64)) if from != DType::UInt(64) => {
                return Ok(Buf::Float(v.iter().map(|x| *x as f64).collect()));
            }
            (Buf::Float(_), DType::Float(b)) if b > from.itemsize() as u8 * 8 => return Ok(self),
            _ => {}
        }
        let numbers = (0..self.len()).map(|i| self.number(from, i).expect("a number"));
        if to == DType::Object {
            return Ok(Buf::Object(numbers.map(O::from_scalar).collect()));
        }
        let items: Result<Vec<Scalar>> = numbers.map(|x| to.cast(x, false)).collect();
        Ok(Buf::of(to, items?))
    }

    /// A buffer of these numbers, which are of the type already.
    pub fn of(dtype: DType, items: Vec<Scalar>) -> Buf<O> {
        match dtype {
            DType::Bool => Buf::Bool(items.into_iter().map(Scalar::truthy).collect()),
            DType::Int(_) | DType::UInt(_) => Buf::Int(
                items
                    .into_iter()
                    .map(|x| match x {
                        Scalar::Int(n) => n as i64,
                        x => x.float() as i64,
                    })
                    .collect(),
            ),
            DType::Float(_) => Buf::Float(items.into_iter().map(Scalar::float).collect()),
            DType::Complex(_) => Buf::Complex(items.into_iter().map(Scalar::complex).collect()),
            DType::Object => Buf::Object(items.into_iter().map(O::from_scalar).collect()),
        }
    }

    pub fn floats(&self) -> &[f64] {
        match self {
            Buf::Float(v) => v,
            _ => panic!("not an array of floats"),
        }
    }
}

/// An array. A clone shares the items, as a second name does in Python.
#[derive(Clone, Debug)]
pub struct NdArray<O> {
    pub(crate) buf: Rc<RefCell<Buf<O>>>,
    pub(crate) offset: usize,
    pub(crate) shape: Vec<usize>,
    /// How many items lie between two neighbours, for each dimension.
    pub(crate) strides: Vec<isize>,
    dtype: DType,
}

/// The strides of items that lie one after the other, the last index fastest.
pub(crate) fn c_strides(shape: &[usize]) -> Vec<isize> {
    let mut out = vec![1; shape.len()];
    for i in (1..shape.len()).rev() {
        out[i - 1] = out[i] * shape[i].max(1) as isize;
    }
    out
}

/// The place of each item of an array of this kind, the last index fastest.
pub(crate) fn places(offset: usize, shape: &[usize], strides: &[isize]) -> Vec<usize> {
    let size = crate::total(shape, crate::INT64);
    let mut out = Vec::with_capacity(size);
    if size == 0 {
        return out;
    }
    let Some((&n, outer)) = shape.split_last() else {
        return vec![offset];
    };
    let step = strides[outer.len()];
    let mut index = vec![0; outer.len()];
    let mut start = offset as isize;
    loop {
        out.extend((0..n as isize).map(|i| (start + i * step) as usize));
        let mut d = outer.len();
        loop {
            if d == 0 {
                return out;
            }
            d -= 1;
            index[d] += 1;
            start += strides[d];
            if index[d] < outer[d] {
                break;
            }
            start -= strides[d] * outer[d] as isize;
            index[d] = 0;
        }
    }
}

pub(crate) fn shape_text(shape: &[usize]) -> String {
    match shape {
        [n] => format!("({n},)"),
        _ => {
            let all: Vec<String> = shape.iter().map(usize::to_string).collect();
            format!("({})", all.join(","))
        }
    }
}

/// The shape that arrays of these shapes have together.
pub fn broadcast_shapes(shapes: &[&[usize]]) -> Result<Vec<usize>> {
    let rank = shapes.iter().map(|s| s.len()).max().unwrap_or(0);
    let mut out = vec![1; rank];
    for s in shapes {
        for (o, n) in out.iter_mut().rev().zip(s.iter().rev()) {
            if *o == 1 {
                *o = *n;
            } else if *n != 1 && *n != *o {
                let all: Vec<String> = shapes.iter().map(|s| shape_text(s)).collect();
                return Err(Error::value(format!(
                    "operands could not be broadcast together with shapes {} ",
                    all.join(" ")
                )));
            }
        }
    }
    Ok(out)
}

impl<O: Object> NdArray<O> {
    /// An array of these items in the order of memory.
    pub fn new(shape: Vec<usize>, dtype: DType, buf: Buf<O>) -> NdArray<O> {
        rsympy_num::limit::tick();
        assert_eq!(shape.iter().product::<usize>(), buf.len(), "the size");
        NdArray {
            strides: c_strides(&shape),
            buf: Rc::new(RefCell::new(buf)),
            offset: 0,
            shape,
            dtype,
        }
    }

    pub fn floats(shape: Vec<usize>, v: Vec<f64>) -> NdArray<O> {
        NdArray::new(shape, crate::FLOAT64, Buf::Float(v))
    }

    pub fn ints(shape: Vec<usize>, v: Vec<i64>) -> NdArray<O> {
        NdArray::new(shape, crate::INT64, Buf::Int(v))
    }

    pub fn bools(shape: Vec<usize>, v: Vec<bool>) -> NdArray<O> {
        NdArray::new(shape, DType::Bool, Buf::Bool(v))
    }

    pub fn objects(shape: Vec<usize>, v: Vec<O>) -> NdArray<O> {
        NdArray::new(shape, DType::Object, Buf::Object(v))
    }

    /// An array of no dimension with this number.
    pub fn scalar(dtype: DType, x: Scalar) -> NdArray<O> {
        NdArray::new(vec![], dtype, Buf::of(dtype, vec![x]))
    }

    pub fn dtype(&self) -> DType {
        self.dtype
    }

    pub fn shape(&self) -> &[usize] {
        &self.shape
    }

    /// `a.strides`, in bytes.
    pub fn strides(&self) -> Vec<isize> {
        let size = self.dtype.itemsize() as isize;
        self.strides.iter().map(|s| s * size).collect()
    }

    pub fn ndim(&self) -> usize {
        self.shape.len()
    }

    /// Item `i` (from the end, if it is negative) of an array of `float64`
    /// with one dimension.
    pub fn float_at(&self, i: i64) -> Option<f64> {
        let ([n], [step]) = (&self.shape[..], &self.strides[..]) else {
            return None;
        };
        let n = *n as i64;
        let i = if i < 0 { i + n } else { i };
        if self.dtype != crate::FLOAT64 || !(0..n).contains(&i) {
            return None;
        }
        match &*self.buf.borrow() {
            Buf::Float(v) => v
                .get((self.offset as isize + i as isize * step) as usize)
                .copied(),
            _ => None,
        }
    }

    pub fn size(&self) -> usize {
        self.shape.iter().product()
    }

    /// Whether both are views of one block of memory.
    pub fn shares_memory(&self, other: &NdArray<O>) -> bool {
        Rc::ptr_eq(&self.buf, &other.buf)
    }

    /// Whether the items are all of the memory, in order.
    fn is_whole(&self) -> bool {
        self.offset == 0
            && self.size() == self.buf.borrow().len()
            && (self.size() == 0
                || self
                    .strides
                    .iter()
                    .zip(c_strides(&self.shape))
                    .zip(&self.shape)
                    .all(|((a, b), n)| *n == 1 || *a == b))
    }

    pub(crate) fn places(&self) -> Vec<usize> {
        places(self.offset, &self.shape, &self.strides)
    }

    /// The items in order, copied only if they are not so in memory.
    pub fn items(&self) -> Items<'_, O> {
        if self.is_whole() {
            Items::Memory(self.buf.borrow())
        } else {
            Items::Own(self.buf.borrow().pick(&self.places()))
        }
    }

    pub fn to_buf(&self) -> Buf<O> {
        self.items().clone()
    }

    /// Another array with the same items.
    pub fn copy(&self) -> NdArray<O> {
        NdArray::new(self.shape.clone(), self.dtype, self.to_buf())
    }

    /// `a.astype(dtype)`.
    pub fn astype(&self, dtype: DType) -> Result<NdArray<O>> {
        let buf = self.to_buf().cast(self.dtype, dtype)?;
        Ok(NdArray::new(self.shape.clone(), dtype, buf))
    }

    /// The array itself if it has this type, else one that does.
    pub fn as_type(&self, dtype: DType) -> Result<NdArray<O>> {
        if self.dtype == dtype {
            return Ok(self.clone());
        }
        self.astype(dtype)
    }

    /// The items as floats.
    pub fn to_floats(&self) -> Result<Vec<f64>> {
        match self.astype(crate::FLOAT64)?.to_buf() {
            Buf::Float(v) => Ok(v),
            _ => unreachable!("just made"),
        }
    }

    pub fn to_complexes(&self) -> Result<Vec<C>> {
        match self.astype(crate::COMPLEX128)?.to_buf() {
            Buf::Complex(v) => Ok(v),
            _ => unreachable!("just made"),
        }
    }

    /// The items as Python's truth values.
    pub fn to_bools(&self) -> Vec<bool> {
        match &*self.items() {
            Buf::Bool(v) => v.clone(),
            Buf::Int(v) => v.iter().map(|x| *x != 0).collect(),
            Buf::Float(v) => v.iter().map(|x| *x != 0.0).collect(),
            Buf::Complex(v) => v.iter().map(|x| *x != (0.0, 0.0)).collect(),
            Buf::Object(v) => v.iter().map(Object::truthy).collect(),
        }
    }

    /// `bool(a)`.
    pub fn truthy(&self) -> Result<bool> {
        match self.size() {
            1 => Ok(self.to_bools()[0]),
            0 => Err(Error::value(
                "The truth value of an empty array is ambiguous. Use `array.size > 0` to check that an array is not empty.",
            )),
            _ => Err(Error::value(
                "The truth value of an array with more than one element is ambiguous. Use a.any() or a.all()",
            )),
        }
    }

    /// The number at place `i` in the order of the items; `None` for an object.
    pub fn number(&self, i: usize) -> Option<Scalar> {
        self.items().number(self.dtype, i)
    }

    /// The same items through other strides.
    pub(crate) fn view(&self, offset: usize, shape: Vec<usize>, strides: Vec<isize>) -> NdArray<O> {
        NdArray {
            buf: self.buf.clone(),
            offset,
            shape,
            strides,
            dtype: self.dtype,
        }
    }

    /// The number of a dimension that may be counted from the end.
    pub fn axis(&self, axis: isize) -> Result<usize> {
        let n = self.ndim() as isize;
        let i = if axis < 0 { axis + n } else { axis };
        if (0..n).contains(&i) {
            Ok(i as usize)
        } else {
            Err(Error::new(
                ErrorKind::Axis,
                format!("axis {axis} is out of bounds for array of dimension {n}"),
            ))
        }
    }

    /// `numpy.broadcast_to(a, shape)`.
    pub fn broadcast_to(&self, shape: &[usize]) -> Result<NdArray<O>> {
        if crate::room::product(shape) > isize::MAX as usize {
            return Err(Error::value("iterator is too large"));
        }
        let extra = shape.len().checked_sub(self.ndim());
        let fits = extra.is_some_and(|e| {
            self.shape
                .iter()
                .zip(&shape[e..])
                .all(|(a, b)| a == b || *a == 1)
        });
        if !fits {
            return Err(Error::value(format!(
                "operands could not be broadcast together with remapped shapes [original->remapped]: {} and requested shape {}",
                shape_text(&self.shape),
                shape_text(shape)
            )));
        }
        let extra = extra.expect("fits");
        let strides = (0..shape.len())
            .map(|i| match i.checked_sub(extra) {
                Some(j) if self.shape[j] == shape[i] => self.strides[j],
                _ => 0,
            })
            .collect();
        Ok(self.view(self.offset, shape.to_vec(), strides))
    }

    /// `a.transpose(axes)`.
    pub fn transpose(&self, axes: &[isize]) -> Result<NdArray<O>> {
        if axes.len() != self.ndim() {
            return Err(Error::value("axes don't match array"));
        }
        let axes: Vec<usize> = axes.iter().map(|a| self.axis(*a)).collect::<Result<_>>()?;
        if (0..axes.len()).any(|i| !axes.contains(&i)) {
            return Err(Error::value("repeated axis in transpose"));
        }
        let shape = axes.iter().map(|a| self.shape[*a]).collect();
        let strides = axes.iter().map(|a| self.strides[*a]).collect();
        Ok(self.view(self.offset, shape, strides))
    }

    /// `a.T`.
    pub fn t(&self) -> NdArray<O> {
        let (mut shape, mut strides) = (self.shape.clone(), self.strides.clone());
        shape.reverse();
        strides.reverse();
        self.view(self.offset, shape, strides)
    }

    /// `numpy.swapaxes(a, i, j)`.
    pub fn swapaxes(&self, i: isize, j: isize) -> Result<NdArray<O>> {
        let (i, j) = (self.axis(i)?, self.axis(j)?);
        let (mut shape, mut strides) = (self.shape.clone(), self.strides.clone());
        shape.swap(i, j);
        strides.swap(i, j);
        Ok(self.view(self.offset, shape, strides))
    }

    /// `a.reshape(shape)`, where one length can be -1: a view if the items
    /// are in order, else a copy.
    pub fn reshape(&self, shape: &[isize]) -> Result<NdArray<O>> {
        let size = self.size();
        let fail = || {
            let text: Vec<String> = shape.iter().map(isize::to_string).collect();
            let comma = if shape.len() == 1 { "," } else { "" };
            Error::value(format!(
                "cannot reshape array of size {size} into shape ({}{comma})",
                text.join(",")
            ))
        };
        let known: usize = shape
            .iter()
            .filter(|n| **n >= 0)
            .map(|n| *n as usize)
            .fold(1, usize::saturating_mul);
        let shape: Vec<usize> = match shape.iter().filter(|n| **n < 0).count() {
            0 => shape.iter().map(|n| *n as usize).collect(),
            1 if known != 0 && size.is_multiple_of(known) => shape
                .iter()
                .map(|n| if *n < 0 { size / known } else { *n as usize })
                .collect(),
            1 => return Err(fail()),
            _ => return Err(Error::value("can only specify one unknown dimension")),
        };
        if crate::room::product(&shape) != size {
            return Err(fail());
        }
        let ordered = self
            .strides
            .iter()
            .zip(c_strides(&self.shape))
            .zip(&self.shape)
            .all(|((a, b), n)| *n == 1 || *a == b);
        if ordered {
            let strides = c_strides(&shape);
            return Ok(self.view(self.offset, shape, strides));
        }
        Ok(NdArray::new(shape, self.dtype, self.to_buf()))
    }

    /// `a.ravel()`.
    pub fn ravel(&self) -> NdArray<O> {
        self.reshape(&[-1]).unwrap_or_else(|_| {
            // (an empty array has no -1)
            NdArray::new(vec![0], self.dtype, Buf::zeros(self.dtype, 0))
        })
    }

    /// `a.resize(shape)`: zeros come behind the items.
    pub fn padded(&self, shape: &[usize]) -> NdArray<O> {
        let n = crate::total(shape, self.dtype());
        let zeros = NdArray::new(vec![1], self.dtype(), Buf::zeros(self.dtype(), 1));
        let mut buf = self.ravel().to_buf();
        let places: Vec<usize> = (0..n.min(self.size())).collect();
        buf = buf.pick(&places);
        if n > self.size() {
            let more = NdArray::new(vec![places.len()], self.dtype(), buf);
            let rest = zeros.resized(&[n - self.size()]);
            let all = crate::concatenate(&[more, rest], 0).expect("the same type");
            buf = all.to_buf();
        }
        NdArray::new(shape.to_vec(), self.dtype(), buf)
    }

    /// `a.resize(shape)`: the same items, then zeros.
    pub fn resized(&self, shape: &[usize]) -> NdArray<O> {
        let size = crate::total(shape, self.dtype());
        let old = self.to_buf();
        let mut buf = Buf::zeros(self.dtype, size);
        macro_rules! fill {
            ($($kind:ident),*) => {
                match (&mut buf, old) {
                    $((Buf::$kind(new), Buf::$kind(old)) => {
                        new.iter_mut().zip(old).for_each(|(a, b)| *a = b)
                    })*
                    _ => unreachable!("of one type"),
                }
            };
        }
        fill!(Bool, Int, Float, Complex, Object);
        NdArray::new(shape.to_vec(), self.dtype, buf)
    }

    /// `numpy.squeeze(a, axis)`.
    pub fn squeeze(&self, axes: Option<&[isize]>) -> Result<NdArray<O>> {
        let gone: Vec<usize> = match axes {
            None => (0..self.ndim()).filter(|i| self.shape[*i] == 1).collect(),
            Some(axes) => axes.iter().map(|a| self.axis(*a)).collect::<Result<_>>()?,
        };
        if gone.iter().any(|i| self.shape[*i] != 1) {
            return Err(Error::value(
                "cannot select an axis to squeeze out which has size not equal to one",
            ));
        }
        let kept = (0..self.ndim()).filter(|i| !gone.contains(i));
        let (shape, strides) = kept.map(|i| (self.shape[i], self.strides[i])).unzip();
        Ok(self.view(self.offset, shape, strides))
    }

    /// `numpy.expand_dims(a, axis)`.
    pub fn expand_dims(&self, axis: isize) -> Result<NdArray<O>> {
        let n = self.ndim() as isize + 1;
        let i = if axis < 0 { axis + n } else { axis };
        if !(0..n).contains(&i) {
            return Err(Error::new(
                ErrorKind::Axis,
                format!("axis {axis} is out of bounds for array of dimension {n}"),
            ));
        }
        let (mut shape, mut strides) = (self.shape.clone(), self.strides.clone());
        shape.insert(i as usize, 1);
        strides.insert(i as usize, 0);
        Ok(self.view(self.offset, shape, strides))
    }

    /// `numpy.diagonal(a, k)` of the first two dimensions.
    pub fn diagonal(&self, k: isize) -> Result<NdArray<O>> {
        let ([m, n, rest @ ..], [s, t, more @ ..]) = (&self.shape[..], &self.strides[..]) else {
            return Err(Error::value(
                "diag requires an array of at least two dimensions",
            ));
        };
        let (down, right) = ((-k).max(0), k.max(0));
        let len = (*m as isize - down).min(*n as isize - right).max(0);
        let offset = if len == 0 {
            self.offset as isize
        } else {
            self.offset as isize + down * s + right * t
        };
        let mut shape = rest.to_vec();
        shape.push(len as usize);
        let mut strides = more.to_vec();
        strides.push(s + t);
        Ok(self.view(offset as usize, shape, strides))
    }

    /// The parts `a[0]`, `a[1]`, ... along the first dimension.
    pub fn rows(&self) -> Result<Vec<NdArray<O>>> {
        let Some((n, rest)) = self.shape.split_first() else {
            return Err(Error::type_error("iteration over a 0-d array"));
        };
        rsympy_num::limit::before_items(*n, size_of::<NdArray<O>>() + 48, String::new);
        Ok((0..*n)
            .map(|i| {
                let offset = self.offset as isize + i as isize * self.strides[0];
                self.view(offset as usize, rest.to_vec(), self.strides[1..].to_vec())
            })
            .collect())
    }
}

/// The items of an array in order.
pub enum Items<'a, O> {
    Memory(Ref<'a, Buf<O>>),
    Own(Buf<O>),
}

impl<O> std::ops::Deref for Items<'_, O> {
    type Target = Buf<O>;

    fn deref(&self) -> &Buf<O> {
        match self {
            Items::Memory(b) => b,
            Items::Own(b) => b,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::NoObject;

    type A = NdArray<NoObject>;

    #[test]
    fn views_share_their_items() {
        let a = A::ints(vec![2, 3], (0..6).collect());
        let t = a.t();
        assert_eq!(t.shape(), [3, 2]);
        assert_eq!(t.to_buf(), Buf::Int(vec![0, 3, 1, 4, 2, 5]));
        assert!(t.shares_memory(&a));
        assert!(!t.reshape(&[-1]).unwrap().shares_memory(&a));
        assert_eq!(a.reshape(&[3, -1]).unwrap().shape(), [3, 2]);
        assert_eq!(a.diagonal(1).unwrap().to_buf(), Buf::Int(vec![1, 5]));
        assert_eq!(a.rows().unwrap()[1].to_buf(), Buf::Int(vec![3, 4, 5]));
        assert!(a.reshape(&[4]).is_err());
    }

    #[test]
    fn broadcasting() {
        assert_eq!(broadcast_shapes(&[&[3, 1], &[4], &[]]).unwrap(), [3, 4]);
        assert!(broadcast_shapes(&[&[3], &[4]]).is_err());
        let a = A::ints(vec![2, 1], vec![1, 2])
            .broadcast_to(&[2, 2])
            .unwrap();
        assert_eq!(a.to_buf(), Buf::Int(vec![1, 1, 2, 2]));
    }
}
