//! numpy arrays, as far as `sympy.plotting.series` uses them, and the array
//! functions it calls (`linspace`, `geomspace`, `meshgrid`, ...), number by
//! number in numpy's order.
//!
//! An array in an object's state is a Python object of its own
//! (`New_(7, 'numpy.ndarray', (dtype, shape, numbers), {})` in the
//! recordings); [`NdArray`] is its content, read and written whole.

use super::cmath::{self, C};
use crate::error::{ErrorKind, not_ported, raise};
use crate::parsing::instance::{Inst, int};
use crate::parsing::pyobj::Obj;
use crate::parsing::pyrepr::float_repr;

pub(crate) const PATH: &str = "numpy.ndarray";

#[derive(Clone, Debug, PartialEq)]
pub enum Data {
    B(Vec<bool>),
    I(Vec<i64>),
    F(Vec<f64>),
    C(Vec<C>),
}

#[derive(Clone, Debug, PartialEq)]
pub struct NdArray {
    pub shape: Vec<usize>,
    /// In C order.
    pub data: Data,
}

impl NdArray {
    pub fn floats(v: Vec<f64>) -> NdArray {
        NdArray::new(vec![v.len()], Data::F(v))
    }

    pub fn new(shape: Vec<usize>, data: Data) -> NdArray {
        NdArray { shape, data }
    }

    /// `a.size`.
    pub fn len(&self) -> usize {
        match &self.data {
            Data::B(v) => v.len(),
            Data::I(v) => v.len(),
            Data::F(v) => v.len(),
            Data::C(v) => v.len(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn dtype(&self) -> &'static str {
        match self.data {
            Data::B(_) => "bool",
            Data::I(_) => "int64",
            Data::F(_) => "float64",
            Data::C(_) => "complex128",
        }
    }

    /// The content of a recorded array.
    pub fn read(o: &Obj) -> Option<NdArray> {
        if let Obj::Py(_) = o {
            return crate::parsing::numpy::recorded(o);
        }
        let i = o.as_inst().filter(|i| i.is(PATH))?;
        let [Obj::Str(dtype), Obj::Tuple(shape), Obj::Str(data)] = &i.args()[..] else {
            panic!("an array without its three parts");
        };
        let shape = shape
            .iter()
            .map(|n| match n {
                Obj::Int(n) => n.as_u64().expect("a length") as usize,
                _ => panic!("a shape of integers"),
            })
            .collect();
        let items = data.split_ascii_whitespace();
        let number = |x: &str| x.parse::<f64>().expect("a float");
        let data = match &**dtype {
            "bool" => Data::B(items.map(|x| x == "True").collect()),
            "int64" => Data::I(items.map(|x| x.parse().expect("an int64")).collect()),
            "float64" => Data::F(items.map(number).collect()),
            "complex128" => {
                let v: Vec<f64> = items.map(number).collect();
                Data::C(v.chunks(2).map(|c| (c[0], c[1])).collect())
            }
            t => panic!("an array of {t}"),
        };
        Some(NdArray { shape, data })
    }

    /// A new array object.
    pub fn obj(&self) -> Obj {
        if crate::parsing::numpy::on() {
            return crate::parsing::numpy::from_recorded(self.clone());
        }
        let mut out = String::new();
        let mut put = |x: String| {
            if !out.is_empty() {
                out.push(' ');
            }
            out.push_str(&x);
        };
        match &self.data {
            Data::B(v) => v
                .iter()
                .for_each(|x| put(if *x { "True" } else { "False" }.to_string())),
            Data::I(v) => v.iter().for_each(|x| put(x.to_string())),
            Data::F(v) => v.iter().for_each(|x| put(float_repr(*x))),
            Data::C(v) => v.iter().for_each(|(x, y)| {
                put(float_repr(*x));
                put(float_repr(*y));
            }),
        }
        let shape = self.shape.iter().map(|n| int(*n as i64)).collect();
        Obj::Inst(Inst::with_base(
            PATH,
            Obj::tuple(vec![
                Obj::str(self.dtype()),
                Obj::tuple(shape),
                Obj::str(&out),
            ]),
        ))
    }

    /// `list(a)` for one dimension: numbers of numpy's.
    pub fn items(&self) -> Vec<Obj> {
        (0..self.len())
            .map(|i| super::numeric::item(self, i).into_obj())
            .collect()
    }

    /// `a.astype(complex)`.
    pub fn complex(&self) -> Vec<C> {
        match &self.data {
            Data::B(v) => v.iter().map(|x| (f64::from(*x), 0.0)).collect(),
            Data::I(v) => v.iter().map(|x| (*x as f64, 0.0)).collect(),
            Data::F(v) => v.iter().map(|x| (*x, 0.0)).collect(),
            Data::C(v) => v.clone(),
        }
    }

    /// The numbers of a real array as floats.
    pub fn reals(&self) -> Vec<f64> {
        match &self.data {
            Data::B(v) => v.iter().map(|x| f64::from(*x)).collect(),
            Data::I(v) => v.iter().map(|x| *x as f64).collect(),
            Data::F(v) => v.clone(),
            Data::C(_) => not_ported("a complex array where a real one is usual"),
        }
    }

    /// `np.real(a)`.
    pub fn real(&self) -> NdArray {
        match &self.data {
            Data::C(v) => NdArray {
                shape: self.shape.clone(),
                data: Data::F(v.iter().map(|z| z.0).collect()),
            },
            _ => self.clone(),
        }
    }

    /// `_re[np.invert(np.isclose(_im, np.zeros_like(_im)))] = np.nan` for the
    /// real and imaginary parts of `a`.
    pub fn real_or_nan(&self) -> NdArray {
        match &self.data {
            Data::C(v) => NdArray {
                shape: self.shape.clone(),
                data: Data::F(
                    v.iter()
                        .map(|z| if close_to_zero(z.1) { z.0 } else { f64::NAN })
                        .collect(),
                ),
            },
            _ => self.clone(),
        }
    }

    /// The items at these places, as a one-dimensional array.
    pub fn at(&self, places: impl Iterator<Item = usize>) -> NdArray {
        let places = places.inspect(|_| rsympy_num::limit::tick());
        let data = match &self.data {
            Data::B(v) => Data::B(places.map(|i| v[i]).collect()),
            Data::I(v) => Data::I(places.map(|i| v[i]).collect()),
            Data::F(v) => Data::F(places.map(|i| v[i]).collect()),
            Data::C(v) => Data::C(places.map(|i| v[i]).collect()),
        };
        let mut out = NdArray {
            shape: vec![],
            data,
        };
        out.shape = vec![out.len()];
        out
    }
}

/// `np.isclose(y, 0.0)`.
pub fn close_to_zero(y: f64) -> bool {
    y.abs() <= 1e-08
}

/// `(np.amin(a), np.amax(a))`.
pub fn limits(a: &[f64]) -> (f64, f64) {
    let Some(first) = a.first() else {
        raise(
            ErrorKind::ValueError,
            "zero-size array to reduction operation minimum which has no identity",
        );
    };
    if a.iter().any(|x| x.is_nan()) {
        return (f64::NAN, f64::NAN);
    }
    a.iter().fold((*first, *first), |(lo, hi), x| {
        (if *x < lo { *x } else { lo }, if *x > hi { *x } else { hi })
    })
}

fn number_of_samples(num: i64) -> usize {
    let num = usize::try_from(num).unwrap_or_else(|_| {
        raise(
            ErrorKind::ValueError,
            format!("Number of samples, {num}, must be non-negative."),
        )
    });
    room(num);
    num
}

/// Python's `MemoryError` if `n` numbers are too many.
fn room(n: usize) {
    rsympy_num::limit::room(n.saturating_mul(16));
}

/// `np.linspace(start, stop, num)` of reals.
pub fn linspace(start: f64, stop: f64, num: i64) -> Vec<f64> {
    let num = number_of_samples(num);
    let delta = stop - start;
    let div = num as f64 - 1.0;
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
    if num > 1 {
        y[num - 1] = stop;
    }
    y
}

/// The same between complex numbers.
pub fn linspace_complex(start: C, stop: C, num: i64) -> Vec<C> {
    let num = number_of_samples(num);
    let delta = (stop.0 - start.0, stop.1 - start.1);
    let div = num as f64 - 1.0;
    let step = super::numeric::numpy_div(delta, (div, 0.0));
    let mut y: Vec<C> = (0..num)
        .map(|k| {
            let k = (k as f64, 0.0);
            let y = if div <= 0.0 {
                cmath::mul(k, delta)
            } else if step == (0.0, 0.0) {
                cmath::mul(super::numeric::numpy_div(k, (div, 0.0)), delta)
            } else {
                cmath::mul(k, step)
            };
            (y.0 + start.0, y.1 + start.1)
        })
        .collect();
    if num > 1 {
        y[num - 1] = stop;
    }
    y
}

/// `np.geomspace(start, stop, num)` of reals.
pub fn geomspace(start: f64, stop: f64, num: i64) -> Vec<f64> {
    if start == 0.0 || stop == 0.0 {
        raise(
            ErrorKind::ValueError,
            "Geometric sequence cannot include zero",
        );
    }
    let sign = if start.is_nan() {
        start
    } else {
        1f64.copysign(start)
    };
    let (start, stop) = (start / sign, stop / sign);
    let mut y: Vec<f64> = linspace(start.log10(), stop.log10(), num)
        .into_iter()
        .map(|x| 10f64.powf(x))
        .collect();
    let n = y.len();
    if n > 0 {
        y[0] = start;
        if n > 1 {
            y[n - 1] = stop;
        }
    }
    y.iter_mut().for_each(|x| *x *= sign);
    y
}

/// `np.meshgrid(*axes, indexing="xy")`.
pub fn meshgrid(axes: &[NdArray]) -> Vec<NdArray> {
    match axes {
        [a] => vec![a.clone()],
        [a, b] => {
            let (n, m) = (a.len(), b.len());
            room(n.saturating_mul(m));
            let mesh = |v: &NdArray, pick: fn(usize, usize) -> usize| NdArray {
                shape: vec![m, n],
                ..v.at((0..n * m).map(|i| pick(i, n)))
            };
            vec![mesh(a, |i, n| i % n), mesh(b, |i, n| i / n)]
        }
        _ => not_ported("a grid in three dimensions"),
    }
}

/// `np.unwrap(p, discont, period=period)`.
pub fn unwrap(p: &[f64], discont: Option<f64>, period: f64) -> Vec<f64> {
    let discont = discont.unwrap_or(period / 2.0);
    let high = period / 2.0;
    let low = -high;
    let mut out = p.to_vec();
    let mut sum = 0.0;
    for i in 1..p.len() {
        let dd = p[i] - p[i - 1];
        let mut ddmod = super::numeric::numpy_mod(dd - low, period) + low;
        if ddmod == low && dd > 0.0 {
            ddmod = high;
        }
        let correct = if dd.abs() < discont { 0.0 } else { ddmod - dd };
        sum = if i == 1 { correct } else { sum + correct };
        out[i] = p[i] + sum;
    }
    out
}
