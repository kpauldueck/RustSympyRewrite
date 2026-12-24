//! `RayTransferMatrix`, its subclasses and `GeometricRay` of
//! `sympy.physics.optics.gaussopt`.
//!
//! They are subclasses of `MutableDenseMatrix`: objects with its attributes
//! `rows`, `cols` and `_rep`. What they compute runs on a plain matrix with
//! the same `_rep`.

use crate::error::{ErrorKind, not_ported, raise};
use crate::parsing::eval::Args;
use crate::parsing::instance::Inst;
use crate::parsing::pyobj::Obj;
use crate::physics::pyval::{V, args, call, f, sympify, tup, v};

const PATH: &str = "sympy.physics.optics.gaussopt.";
const MATRIX: &str = "sympy.matrices.dense.MutableDenseMatrix";
const RAY_MATRIX: &str = "sympy.physics.optics.gaussopt.RayTransferMatrix";
const RAY: &str = "sympy.physics.optics.gaussopt.GeometricRay";
const BEAM: &str = "sympy.physics.optics.gaussopt.BeamParameter";

/// `Matrix(x)`.
fn matrix(x: &V) -> V {
    match &x.0 {
        Obj::Inst(i) => v(crate::parsing::protocol::matrix_of(i)
            .unwrap_or_else(|| not_ported("this object as a matrix"))),
        _ => f("Matrix", args![x]),
    }
}

/// The argument if it is a mutable dense matrix of this shape.
fn of_shape(x: &V, rows: i64, cols: i64) -> Option<V> {
    let is_matrix = x.is_a(MATRIX) || x.type_name() == "MutableDenseMatrix";
    (is_matrix && x.attr("rows") == rows && x.attr("cols") == cols).then(|| matrix(x))
}

fn new_of(cls: &str, m: &V) -> V {
    let obj = Inst::bare(cls);
    for name in ["rows", "cols", "_rep"] {
        obj.set(name, m.attr(name).0);
    }
    v(Obj::Inst(obj))
}

/// The `ValueError` of a constructor. (SymPy also wraps the text.)
fn expected(what: &str, args: &[V]) -> ! {
    let args = tup(args.iter().map(|a| a.0.clone()).collect());
    raise(
        ErrorKind::ValueError,
        format!("\nExpecting {what} of the Matrix but got {}", args.str()),
    )
}

/// `RayTransferMatrix.__new__(cls, *args)`.
fn new_matrix(cls: &str, args: &[V]) -> V {
    let m = match args {
        [a, b, c, d] => Some(f("Matrix", args![vec![vec![a, b], vec![c, d]]])),
        [m] => of_shape(m, 2, 2),
        _ => None,
    };
    let m = m.unwrap_or_else(|| expected("2x2 Matrix or the 4 elements", args));
    new_of(cls, &m)
}

/// `GeometricRay.__new__(cls, *args)`.
fn new_ray(cls: &str, args: &[V]) -> V {
    let m = match args {
        [height, angle] => Some(f("Matrix", args![vec![vec![height], vec![angle]]])),
        [m] => of_shape(m, 2, 1),
        _ => None,
    };
    let m = m.unwrap_or_else(|| expected("2x1 Matrix or the 2 elements", args));
    new_of(cls, &m)
}

/// `cls.__new__(cls, *args)`, where `owner` defines it.
pub(super) fn class_method(owner: &str, name: &str, cls: &str, args: &mut Args) -> Option<Obj> {
    if name != "__new__" {
        return None;
    }
    let from = |a: V, b: V, c: V, d: V| new_matrix(cls, &[a, b, c, d]);
    let number = |x: Option<Obj>| x.map(|x| sympify(&x));
    let new = match owner.strip_prefix(PATH)? {
        name @ ("RayTransferMatrix" | "GeometricRay") => {
            args.no_more_keywords();
            let args: Vec<V> = args.pos.iter().map(v).collect();
            if name == "GeometricRay" {
                new_ray(cls, &args)
            } else {
                new_matrix(cls, &args)
            }
        }
        "FreeSpace" => {
            let [d] = args.bind(["d"], 1);
            from(v(1), v(d?), v(0), v(1))
        }
        "FlatRefraction" => {
            let [n1, n2] = args.bind(["n1", "n2"], 2).map(number);
            from(v(1), v(0), v(0), n1? / n2?)
        }
        "CurvedRefraction" => {
            let [r, n1, n2] = args.bind(["R", "n1", "n2"], 3).map(number);
            let (n1, n2) = (n1?, n2?);
            from(v(1), v(0), (&n1 - &n2) / r? / &n2, &n1 / &n2)
        }
        "FlatMirror" => {
            let [] = args.bind([], 0);
            from(v(1), v(0), v(0), v(1))
        }
        "CurvedMirror" => {
            let [r] = args.bind(["R"], 1).map(number);
            from(v(1), v(0), -2 / r?, v(1))
        }
        "ThinLens" => {
            let [length] = args.bind(["f"], 1).map(number);
            from(v(1), v(0), -1 / length?, v(1))
        }
        _ => return None,
    };
    Some(new.0)
}

pub(super) fn property(name: &str, me: &V) -> Option<Obj> {
    let at = |i: i64, j: i64| Some(matrix(me).at(tup(args![i, j])).0);
    match name {
        "A" | "height" => at(0, 0),
        "B" => at(0, 1),
        "C" | "angle" => at(1, 0),
        "D" => at(1, 1),
        _ => None,
    }
}

/// `RayTransferMatrix.__mul__`.
pub(super) fn mul(me: &V, other: &V) -> V {
    if other.is_a(RAY_MATRIX) {
        return new_matrix(RAY_MATRIX, &[matrix(me) * matrix(other)]);
    }
    if other.is_a(RAY) {
        return new_ray(RAY, &[matrix(me) * matrix(other)]);
    }
    if other.is_a(BEAM) {
        let point = f("Matrix", args![vec![vec![other.attr("q")], vec![v(1)]]]);
        let temp = matrix(me) * point;
        let q = (temp.at(0) / temp.at(1)).mk("expand", vec![], vec![("complex", Obj::Bool(true))]);
        let part = |name: &str| f("together", args![f(name, args![q])]);
        return call(
            BEAM,
            args![other.attr("wavelen"), part("re")],
            vec![("z_r", part("im").0)],
        );
    }
    not_ported("RayTransferMatrix.__mul__ with another object")
}
