//! `sympy.physics.quantum.matrixcache`: the matrices of the common gates.

use super::matrixutils::dense;
use super::not_implemented;
use crate::error::not_ported;
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::matrices::Mat;
use crate::numbers::s;
use crate::ops;
use crate::parsing::dispatch;
use crate::parsing::eval::py_eq;
use crate::parsing::protocol::ObjectArea;
use crate::parsing::pyobj::Obj;

/// `matrix_cache.get_matrix(name, format)`.
pub(crate) fn get_matrix(name: &str, format: &str) -> Mat {
    if format != "sympy" {
        // no NumPy: only this format was stored
        not_implemented(format!(
            "Matrix with name {name} and format {format} is not available."
        ));
    }
    let numbers = |n: usize, v: &[i64]| dense(n, n, v.iter().map(|i| Expr::integer(*i)).collect());
    let (one, zero, i) = (s::one(), s::zero(), s::imaginary_unit());
    match name {
        "eye2" => numbers(2, &[1, 0, 0, 1]),
        "op11" => numbers(2, &[0, 0, 0, 1]),
        "op00" => numbers(2, &[1, 0, 0, 0]),
        "op10" => numbers(2, &[0, 0, 1, 0]),
        "op01" => numbers(2, &[0, 1, 0, 0]),
        "X" => numbers(2, &[0, 1, 1, 0]),
        "Y" => dense(2, 2, vec![zero.clone(), ops::neg(&i), i, zero]),
        "Z" => numbers(2, &[1, 0, 0, -1]),
        "S" => dense(2, 2, vec![one, zero.clone(), zero, i]),
        "T" => {
            let angle = ops::div(&ops::mul(&i, &s::pi()), &Expr::integer(4));
            dense(
                2,
                2,
                vec![one, zero.clone(), zero, crate::functions::exp(&angle)],
            )
        }
        "H" | "ZX" => {
            // sqrt2_inv = Pow(2, Rational(-1, 2), evaluate=False)
            let half = vec![Expr::integer(2), Expr::rational(-1, 2)];
            let inv = crate::construct::raw(C::Pow, half);
            let minus = ops::mul(&inv, &s::negative_one());
            dense(2, 2, vec![inv.clone(), inv.clone(), inv, minus])
        }
        "Hsqrt2" => numbers(2, &[1, 1, 1, -1]),
        "SWAP" => numbers(4, &[1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1]),
        "ZY" => dense(2, 2, vec![i.clone(), zero.clone(), zero, ops::neg(&i)]),
        _ => not_implemented(format!(
            "Matrix with name {name} and format {format} is not available."
        )),
    }
}

fn not_available(name: &str, format: &str) -> ! {
    not_implemented(format!(
        "Matrix with name {name} and format {format} is not available."
    ))
}

/// A `MatrixCache` of one's own, which holds only SymPy's matrices: there is
/// no NumPy or SciPy.
pub(crate) static OBJECTS: ObjectArea = ObjectArea {
    prefix: "sympy.physics.quantum.matrixcache.MatrixCache",
    method: |_, name, obj, args| {
        Some(match name {
            "__init__" => {
                let [dtype] = args.bind(["dtype"], 0);
                obj.set("_cache", Obj::dict(vec![]));
                obj.set("dtype", dtype.unwrap_or(Obj::str("complex")));
                Obj::None
            }
            "cache_matrix" => {
                let [name, m] = args.bind(["name", "m"], 2).map(|o| o.expect("required"));
                let Obj::Matrix(_) = &m else {
                    not_ported("MatrixCache.cache_matrix of no Matrix");
                };
                let key = Obj::tuple(vec![name, Obj::str("sympy")]);
                dispatch::set_subscript(&obj.get("_cache"), &key, &m);
                Obj::None
            }
            "get_matrix" => {
                let key = args
                    .bind(["name", "format"], 2)
                    .map(|o| o.expect("required"));
                let [Obj::Str(name), Obj::Str(format)] = &key else {
                    not_ported("MatrixCache.get_matrix with a name that is no string");
                };
                let (name, format) = (name.clone(), format.clone());
                let cache = dispatch::iterate(&dispatch::method(
                    &obj.get("_cache"),
                    "items",
                    vec![],
                    vec![],
                ));
                let key = Obj::tuple(key.to_vec());
                let found = cache
                    .iter()
                    .map(dispatch::iterate)
                    .find(|kv| py_eq(&kv[0], &key));
                match found {
                    Some(kv) => kv[1].clone(),
                    None => not_available(&name, &format),
                }
            }
            _ => return None,
        })
    },
    ..ObjectArea::NONE
};
