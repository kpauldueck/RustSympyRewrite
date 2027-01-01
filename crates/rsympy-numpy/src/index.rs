//! `a[index]` and `a[index] = value`.

use crate::array::{Buf, broadcast_shapes};
use crate::{Error, NdArray, Object, Result};

/// One part of an index.
#[derive(Clone, Debug)]
pub enum Index<O> {
    Int(isize),
    /// `start:stop:step`.
    Slice(Option<isize>, Option<isize>, Option<isize>),
    /// `...`
    Ellipsis,
    /// `None`, a new dimension of length 1.
    New,
    /// An array of integers or booleans.
    Array(NdArray<O>),
}

/// The first place, the step and the number of a slice of `n` items.
fn slice(
    start: Option<isize>,
    stop: Option<isize>,
    step: Option<isize>,
    n: usize,
) -> Result<(isize, isize, usize)> {
    let (n, step) = (n as isize, step.unwrap_or(1));
    if step == 0 {
        return Err(Error::value("slice step cannot be zero"));
    }
    let (low, high) = if step > 0 { (0, n) } else { (-1, n - 1) };
    let place = |x: Option<isize>, default: isize| match x {
        None => default,
        Some(x) if x < 0 => (x + n).max(low),
        Some(x) => x.min(high),
    };
    let (start, stop) = if step > 0 {
        (place(start, 0), place(stop, n))
    } else {
        (place(start, n - 1), place(stop, -1))
    };
    let count = if step > 0 {
        (stop - start + step - 1) / step
    } else {
        (start - stop - step - 1) / -step
    };
    Ok((start, step, count.max(0) as usize))
}

/// Which items an index means.
enum Found<O> {
    /// A part that shares the items, and whether each dimension had an
    /// integer (so it is one item, not an array of no dimension).
    View(NdArray<O>, bool),
    /// The places of the items in the memory, and their shape.
    Places(Vec<usize>, Vec<usize>),
}

/// What `a[index]` gives.
pub enum Got<O> {
    Item(NdArray<O>),
    Array(NdArray<O>),
}

impl<O: Object> NdArray<O> {
    fn find(&self, index: &[Index<O>]) -> Result<Found<O>> {
        // a mask stands for the places it has along each of its dimensions
        let mut parts = Vec::with_capacity(index.len());
        for part in index {
            match part {
                Index::Array(mask) if mask.dtype() == crate::DType::Bool => {
                    parts.push(Err(mask));
                }
                part => parts.push(Ok(part.clone())),
            }
        }
        let used: usize = parts
            .iter()
            .map(|p| match p {
                Err(mask) => mask.ndim(),
                Ok(Index::New | Index::Ellipsis) => 0,
                Ok(_) => 1,
            })
            .sum();
        if used > self.ndim() {
            return Err(Error::index(format!(
                "too many indices for array: array is {}-dimensional, but {used} were indexed",
                self.ndim()
            )));
        }
        let rest = self.ndim() - used;
        let ellipses = parts
            .iter()
            .filter(|p| matches!(p, Ok(Index::Ellipsis)))
            .count();
        if ellipses > 1 {
            return Err(Error::index(
                "an index can only have a single ellipsis ('...')",
            ));
        }
        if ellipses == 0 {
            parts.push(Ok(Index::Ellipsis));
        }

        let mut offset = self.offset as isize;
        let (mut shape, mut strides) = (vec![], vec![]);
        // (the arrays with the stride of their dimension, and where the
        // first of them stands among the other dimensions)
        let mut arrays: Vec<(NdArray<O>, usize, isize)> = vec![];
        let mut at = None;
        let mut apart = false;
        let mut last_was_array = false;
        let mut only_integers = true;
        let any_array = parts
            .iter()
            .any(|p| matches!(p, Err(_) | Ok(Index::Array(_))));
        let mut d = 0;
        for part in parts {
            let is_array = matches!(part, Err(_) | Ok(Index::Array(_)))
                || any_array && matches!(part, Ok(Index::Int(_)));
            if is_array {
                match at {
                    None => at = Some(shape.len()),
                    Some(_) if !last_was_array => apart = true,
                    _ => {}
                }
            }
            last_was_array = is_array;
            match part {
                Ok(Index::Int(i)) => {
                    let n = self.shape[d];
                    let place = checked(i, n, d)?;
                    offset += place as isize * self.strides[d];
                    d += 1;
                }
                Ok(Index::Slice(a, b, c)) => {
                    let (start, step, count) = slice(a, b, c, self.shape[d])?;
                    if count > 0 {
                        offset += start * self.strides[d];
                    }
                    shape.push(count);
                    strides.push(step * self.strides[d]);
                    d += 1;
                    only_integers = false;
                }
                Ok(Index::Ellipsis) => {
                    if ellipses > 0 || rest > 0 {
                        only_integers = false;
                    }
                    shape.extend(&self.shape[d..d + rest]);
                    strides.extend(&self.strides[d..d + rest]);
                    d += rest;
                    // (the one that is only there to take what is left)
                    last_was_array = last_was_array || rest == 0 && ellipses == 0;
                }
                Ok(Index::New) => {
                    shape.push(1);
                    strides.push(0);
                    only_integers = false;
                }
                Ok(Index::Array(a)) => {
                    arrays.push((a, self.shape[d], self.strides[d]));
                    d += 1;
                }
                Err(mask) => {
                    for (i, n) in mask.shape().iter().enumerate() {
                        if self.shape[d + i] != *n {
                            return Err(Error::index(format!(
                                "boolean index did not match indexed array along axis {}; size of axis is {} but size of corresponding boolean axis is {n}",
                                d + i,
                                self.shape[d + i]
                            )));
                        }
                    }
                    if mask.ndim() == 0 {
                        // (a new dimension, with one place or none)
                        let n = crate::count_nonzero(mask);
                        arrays.push((NdArray::ints(vec![n], vec![0; n]), 1, 0));
                        continue;
                    }
                    for places in crate::nonzero(mask) {
                        arrays.push((places, self.shape[d], self.strides[d]));
                        d += 1;
                    }
                }
            }
        }
        let view = self.view(offset as usize, shape, strides);
        if !any_array {
            return Ok(Found::View(view, only_integers));
        }
        // the shape of the arrays stands where they do, or first if they are
        // not next to each other
        let shapes: Vec<&[usize]> = arrays.iter().map(|a| a.0.shape()).collect();
        let common = broadcast_shapes(&shapes).map_err(|_| {
            let all: Vec<String> = shapes.iter().map(|s| crate::array::shape_text(s)).collect();
            Error::index(format!(
                "shape mismatch: indexing arrays could not be broadcast together with shapes {} ",
                all.join(" ")
            ))
        })?;
        let mut steps = vec![0isize; crate::total(&common, crate::INT64)];
        for (axis, (a, n, stride)) in arrays.iter().enumerate() {
            if !a.dtype().is_integer() && a.size() > 0 {
                return Err(Error::index(
                    "arrays used as indices must be of integer (or boolean) type",
                ));
            }
            let a = a.as_type(crate::INT64)?.broadcast_to(&common)?.to_buf();
            let Buf::Int(a) = a else {
                unreachable!("integers")
            };
            for (step, i) in steps.iter_mut().zip(a) {
                *step += checked(i as isize, *n, axis)? as isize * stride;
            }
        }
        let at = if apart { 0 } else { at.expect("an array") };
        let (before, after) = view.shape.split_at(at);
        let first = crate::array::places(0, before, &vec![0; at]).len();
        // (places can be negative before the offset is added)
        let walk = |shape: &[usize], strides: &[isize]| -> Vec<isize> {
            let size: usize = shape.iter().product();
            let zero = shape
                .iter()
                .zip(strides)
                .map(|(n, s)| {
                    if *s < 0 {
                        -s * (*n as isize - 1).max(0)
                    } else {
                        0
                    }
                })
                .sum::<isize>();
            let places = crate::array::places(zero as usize, shape, strides);
            debug_assert_eq!(places.len(), size);
            places.into_iter().map(|p| p as isize - zero).collect()
        };
        let outer = walk(before, &view.strides[..at]);
        let inner = walk(after, &view.strides[at..]);
        let all = crate::total(&[first, steps.len(), inner.len()], crate::INT64);
        let mut places = Vec::with_capacity(all);
        for o in &outer {
            for s in &steps {
                for i in &inner {
                    places.push((view.offset as isize + o + s + i) as usize);
                }
            }
        }
        let shape = [before, &common[..], after].concat();
        Ok(Found::Places(places, shape))
    }

    /// `a[index]`.
    pub fn get(&self, index: &[Index<O>]) -> Result<Got<O>> {
        Ok(match self.find(index)? {
            Found::View(v, true) => Got::Item(v),
            Found::View(v, false) => Got::Array(v),
            Found::Places(places, shape) => {
                let buf = self.buf.borrow().pick(&places);
                Got::Array(NdArray::new(shape, self.dtype(), buf))
            }
        })
    }

    /// `a[index] = value`.
    pub fn set(&self, index: &[Index<O>], value: &NdArray<O>) -> Result<()> {
        let (places, shape) = match self.find(index)? {
            Found::View(v, _) => (v.places(), v.shape),
            Found::Places(places, shape) => (places, shape),
        };
        // (dimensions of length 1 in front do not count)
        let extra = value.ndim().saturating_sub(shape.len());
        let value = if value.shape[..extra].iter().all(|n| *n == 1) {
            value.view(
                value.offset,
                value.shape[extra..].to_vec(),
                value.strides[extra..].to_vec(),
            )
        } else {
            value.clone()
        };
        let new = value
            .broadcast_to(&shape)
            .map_err(|_| {
                Error::value(format!(
                    "could not broadcast input array from shape {} into shape {}",
                    crate::array::shape_text(value.shape()),
                    crate::array::shape_text(&shape)
                ))
            })?
            .to_buf()
            .cast(value.dtype(), self.dtype())?;
        macro_rules! put {
            ($($kind:ident),*) => {
                match (&mut *self.buf.borrow_mut(), new) {
                    $((Buf::$kind(all), Buf::$kind(new)) => {
                        places.iter().zip(new).for_each(|(i, x)| all[*i] = x)
                    })*
                    _ => unreachable!("of one type"),
                }
            };
        }
        put!(Bool, Int, Float, Complex, Object);
        Ok(())
    }
}

/// The place that `i` means among `n`.
fn checked(i: isize, n: usize, axis: usize) -> Result<usize> {
    let place = if i < 0 { i + n as isize } else { i };
    if place < 0 || place >= n as isize {
        return Err(Error::index(format!(
            "index {i} is out of bounds for axis {axis} with size {n}"
        )));
    }
    Ok(place as usize)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::NoObject;

    type A = NdArray<NoObject>;

    fn ints(a: &A, index: &[Index<NoObject>]) -> (Vec<usize>, Vec<i64>) {
        let (Got::Item(v) | Got::Array(v)) = a.get(index).unwrap();
        match v.to_buf() {
            Buf::Int(items) => (v.shape().to_vec(), items),
            _ => panic!("integers"),
        }
    }

    #[test]
    fn basic_and_advanced() {
        use Index::*;
        let a = A::ints(vec![2, 3, 4], (0..24).collect());
        let all = || Slice(None, None, None);
        assert_eq!(ints(&a, &[Int(1), Int(-1), Int(0)]), (vec![], vec![20]));
        assert_eq!(
            ints(&a, &[Int(0), all(), Slice(None, None, Some(-2))]),
            (vec![3, 2], vec![3, 1, 7, 5, 11, 9])
        );
        assert_eq!(ints(&a, &[Ellipsis, Int(0)]).0, [2, 3]);
        assert_eq!(ints(&a, &[New, Int(0), Int(0)]).0, [1, 4]);
        let two = || Array(A::ints(vec![2], vec![0, 1]));
        assert_eq!(ints(&a, &[two(), two(), two()]), (vec![2], vec![0, 17]));
        // (with a slice between the arrays their dimension comes first)
        assert_eq!(ints(&a, &[Int(0), all(), two()]).0, [2, 3]);
        assert_eq!(ints(&a, &[all(), two(), two()]).0, [2, 2]);
        assert_eq!(
            ints(&a, &[all(), two(), Slice(None, None, Some(-1))]).0,
            [2, 2, 4]
        );
        let mask = A::bools(vec![2], vec![false, true]);
        assert_eq!(
            ints(&a, &[Array(mask), Int(0), Int(0)]),
            (vec![1], vec![12])
        );
        assert!(a.get(&[Int(2)]).is_err());
        a.t()
            .set(&[Int(0), Int(0)], &A::ints(vec![], vec![-1]))
            .unwrap();
        assert_eq!(ints(&a, &[all(), Int(0), Int(0)]), (vec![2], vec![-1, -1]));
    }
}
