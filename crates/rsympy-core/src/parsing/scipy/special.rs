//! `scipy.special`: its functions on numbers and arrays.

use rsympy_numpy::{self as np, DType, NdArray, Scalar};
use rsympy_scipy::special::{self as sp, Order};

use crate::error::{ErrorKind, not_ported, raise};
use crate::parsing::eval::Args;
use crate::parsing::numpy::{asarray, got, object, to_obj};
use crate::parsing::pyobj::Obj;

type Nd = NdArray<crate::parsing::numpy::Item>;

/// What a function works out from floats.
enum Fun {
    One(fn(f64) -> f64),
    Two(fn(f64, f64) -> f64),
    Three(fn(f64, f64, f64) -> f64),
    /// A polynomial: its order can be an int or a float.
    Order1(fn(Order, f64) -> f64),
    Order2(fn(Order, f64, f64) -> f64),
    Order3(fn(Order, f64, f64, f64) -> f64),
    /// A tuple of values.
    Many(fn(f64) -> Vec<f64>),
}

fn function(name: &str) -> Option<Fun> {
    use Fun::{Many, One, Order1, Order2, Order3, Three, Two};
    Some(match name {
        "gamma" => One(sp::gamma),
        "gammaln" => One(sp::gammaln),
        "loggamma" => One(|x| if x < 0.0 { f64::NAN } else { sp::gammaln(x) }),
        "rgamma" => One(sp::rgamma),
        "psi" | "digamma" => One(sp::psi),
        "erf" => One(sp::erf),
        "erfc" => One(sp::erfc),
        "expi" => One(sp::expi),
        "exp1" => One(sp::exp1),
        "cosm1" => One(sp::cosm1),
        "expm1" => One(sp::expm1),
        "log1p" => One(sp::log1p),
        "sici" => Many(|x| <[f64; 2]>::from(sp::sici(x)).to_vec()),
        "fresnel" => Many(|x| <[f64; 2]>::from(sp::fresnel(x)).to_vec()),
        "airy" => Many(|x| <[f64; 4]>::from(sp::airy(x)).to_vec()),
        "beta" => Two(sp::beta),
        "betaln" => Two(sp::lbeta),
        "poch" => Two(sp::poch),
        "binom" => Two(sp::binom),
        "gammainc" => Two(sp::gammainc),
        "gammaincc" => Two(sp::gammaincc),
        "jv" | "jn" => Two(sp::jv),
        "yv" => Two(sp::yv),
        "iv" => Two(sp::iv),
        "kv" => Two(sp::kv),
        "powm1" => Two(sp::powm1),
        "betainc" => Three(sp::exact::betainc),
        "lpmv" => Three(sp::lpmv),
        "eval_chebyt" => Order1(sp::chebyt),
        "eval_chebyu" => Order1(sp::chebyu),
        "eval_legendre" => Order1(sp::legendre),
        "eval_laguerre" => Order1(sp::laguerre),
        "eval_hermite" => Order1(|n, x| sp::hermite(int(n), x)),
        "eval_hermitenorm" => Order1(|n, x| sp::hermitenorm(int(n), x)),
        "eval_gegenbauer" => Order2(sp::gegenbauer),
        "eval_genlaguerre" => Order2(sp::genlaguerre),
        "eval_jacobi" => Order3(sp::jacobi),
        _ => return None,
    })
}

/// (numpy casts the order to an int)
fn int(n: Order) -> i64 {
    match n {
        Order::Int(n) => n,
        Order::Real(n) => n as i64,
    }
}

/// The arguments with one shape, and that shape.
fn broadcast(args: &[Nd]) -> (Vec<usize>, Vec<Vec<f64>>) {
    let shapes: Vec<&[usize]> = args.iter().map(NdArray::shape).collect();
    let shape = got(np::broadcast_shapes(&shapes));
    let columns = args
        .iter()
        .map(|a| got(got(a.broadcast_to(&shape)).to_floats()));
    let columns = columns.collect();
    (shape, columns)
}

fn numbers(name: &str, args: &[Obj]) -> Vec<Nd> {
    let args: Vec<Nd> = args.iter().map(|o| asarray(o, None)).collect();
    for a in &args {
        match a.dtype() {
            DType::Complex(_) => not_ported(format!("scipy.special.{name} of complex numbers")),
            DType::Object => raise(
                ErrorKind::TypeError,
                format!(
                    "ufunc '{name}' not supported for the input types, and the inputs could \
                     not be safely coerced to any supported types according to the casting \
                     rule ''safe''"
                ),
            ),
            _ => {}
        }
    }
    args
}

fn array(shape: Vec<usize>, v: Vec<f64>) -> Obj {
    to_obj(Nd::floats(shape, v))
}

/// `scipy.special.name(*args)`.
pub(super) fn call(name: &str, mut args: Args) -> Obj {
    let required = |o: Option<Obj>| o.expect("required");
    match name {
        "zeta" => {
            let [x, q] = args.bind(["x", "q"], 1);
            return match q {
                None | Some(Obj::None) => map(name, vec![required(x)], &Fun::One(sp::riemann_zeta)),
                Some(q) => map(name, vec![required(x), q], &Fun::Two(sp::hurwitz)),
            };
        }
        "polygamma" => {
            let [n, x] = args.bind(["n", "x"], 2);
            let given = numbers(name, &[required(n), required(x)]);
            let (shape, v) = broadcast(&given);
            let v = v[0].iter().zip(&v[1]).map(|(n, x)| sp::polygamma(*n, *x));
            // (`where` gives an array also of no dimension)
            let v = v.collect();
            return object(Nd::floats(shape, v));
        }
        "factorial" => {
            let exact = args.take("exact").is_some_and(|e| e.truthy());
            let [n] = args.bind(["n"], 1);
            if exact {
                let f = crate::parsing::dispatch::object("math.factorial", false);
                return crate::parsing::dispatch::call(&f, vec![required(n)], vec![]);
            }
            let f = |x: f64| if x < 0.0 { 0.0 } else { sp::gamma(x + 1.0) };
            return map(name, vec![required(n)], &Fun::One(f));
        }
        "spherical_jn" | "spherical_yn" => {
            let [n, z, derivative] = args.bind(["n", "z", "derivative"], 2);
            if derivative.is_some_and(|d| d.truthy()) {
                not_ported(format!("the derivative of {name}"));
            }
            let f: Fun = if name == "spherical_jn" {
                Fun::Order1(|n, x| sp::spherical_jn(int(n), x))
            } else {
                Fun::Order1(|n, x| sp::spherical_yn(int(n), x))
            };
            return map(name, vec![required(n), required(z)], &f);
        }
        "lambertw" => {
            let [z, k, tol] = args.bind(["z", "k", "tol"], 1);
            if tol.is_some() {
                not_ported("lambertw with another tolerance");
            }
            let z = asarray(&required(z), None);
            let k = asarray(&k.unwrap_or_else(|| Obj::Int(0.into())), None);
            let shape = got(np::broadcast_shapes(&[z.shape(), k.shape()]));
            let z = got(got(z.broadcast_to(&shape)).to_complexes());
            let k = got(got(k.broadcast_to(&shape)).to_floats());
            let w = z.into_iter().zip(k).map(|(z, k)| {
                let (re, im) = sp::lambertw(z, k as i64);
                Scalar::Complex((re, im))
            });
            let buf = np::Buf::of(np::COMPLEX128, w.collect());
            return to_obj(Nd::new(shape, np::COMPLEX128, buf));
        }
        _ => {}
    }
    let Some(f) = function(name) else {
        not_ported(format!("scipy.special.{name}"));
    };
    args.no_more_keywords();
    map(name, args.pos, &f)
}

/// The function of each number, the last of which are complex.
fn map_complex(name: &str, args: &[Obj]) -> Obj {
    let last = asarray(&args[args.len() - 1], None);
    let reals = numbers(name, &args[..args.len() - 1]);
    let mut shapes: Vec<&[usize]> = reals.iter().map(NdArray::shape).collect();
    shapes.push(last.shape());
    let shape = got(np::broadcast_shapes(&shapes));
    let z = got(got(last.broadcast_to(&shape)).to_complexes());
    let reals = reals
        .iter()
        .map(|a| got(got(a.broadcast_to(&shape)).to_floats()));
    let reals: Vec<Vec<f64>> = reals.collect();
    let mut out: Vec<Vec<Scalar>> = vec![];
    for (i, z) in z.into_iter().enumerate() {
        let r: Vec<f64> = reals.iter().map(|v| v[i]).collect();
        let Some(w) = sp::complex(name, &r, z) else {
            raise(
                ErrorKind::TypeError,
                format!(
                    "ufunc '{name}' not supported for the input types, and the inputs could \
                     not be safely coerced to any supported types according to the casting \
                     rule ''safe''"
                ),
            );
        };
        out.resize_with(w.len(), Vec::new);
        for (out, w) in out.iter_mut().zip(w) {
            out.push(Scalar::Complex(w));
        }
    }
    let mut out: Vec<Obj> = out
        .into_iter()
        .map(|v| {
            let buf = np::Buf::of(np::COMPLEX128, v);
            to_obj(Nd::new(shape.clone(), np::COMPLEX128, buf))
        })
        .collect();
    match out.len() {
        0 => not_ported(format!("scipy.special.{name} of no numbers")),
        1 => out.remove(0),
        _ => Obj::tuple(out),
    }
}

/// The function of each number.
fn map(name: &str, args: Vec<Obj>, f: &Fun) -> Obj {
    if let Some(last) = args.last()
        && matches!(asarray(last, None).dtype(), DType::Complex(_))
    {
        return map_complex(name, &args);
    }
    let expected = match f {
        Fun::One(_) | Fun::Many(_) => 1,
        Fun::Two(_) | Fun::Order1(_) => 2,
        Fun::Three(_) | Fun::Order2(_) => 3,
        Fun::Order3(_) => 4,
    };
    if args.len() != expected {
        raise(
            ErrorKind::TypeError,
            format!(
                "{name}() takes from {expected} to {} positional arguments but {} were given",
                expected + 1,
                args.len()
            ),
        );
    }
    let args = numbers(name, &args);
    let whole = matches!(args[0].dtype(), DType::Int(_) | DType::Bool);
    let (shape, v) = broadcast(&args);
    let n = |i: usize| {
        if whole {
            Order::Int(v[0][i] as i64)
        } else {
            Order::Real(v[0][i])
        }
    };
    let all = 0..v[0].len();
    let out: Vec<f64> = match f {
        Fun::One(f) => all.map(|i| f(v[0][i])).collect(),
        Fun::Two(f) => all.map(|i| f(v[0][i], v[1][i])).collect(),
        Fun::Three(f) => all.map(|i| f(v[0][i], v[1][i], v[2][i])).collect(),
        Fun::Order1(f) => all.map(|i| f(n(i), v[1][i])).collect(),
        Fun::Order2(f) => all.map(|i| f(n(i), v[1][i], v[2][i])).collect(),
        Fun::Order3(f) => all.map(|i| f(n(i), v[1][i], v[2][i], v[3][i])).collect(),
        Fun::Many(f) => {
            let rows: Vec<Vec<f64>> = all.map(|i| f(v[0][i])).collect();
            let count = f(0.0).len();
            let part = |j: usize| rows.iter().map(|r| r[j]).collect();
            return Obj::tuple((0..count).map(|j| array(shape.clone(), part(j))).collect());
        }
    };
    array(shape, out)
}
