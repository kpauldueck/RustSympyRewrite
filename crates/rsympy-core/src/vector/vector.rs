//! `sympy.vector.vector`.

use crate::error::{ErrorKind, catch_kind, not_ported, raise};
use crate::expr::{AttrValue, Data, Expr};
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::ops;
use crate::py::PyDict;

use super::basisdependent::{self as bd, Family};
use super::{coordsys, dyadic, express, matrix};

/// `isinstance(e, Vector)`.
pub fn is_vector(e: &Expr) -> bool {
    Family::Vector.has(e)
}

/// `Vector.zero`.
pub fn zero() -> Expr {
    Family::Vector.zero()
}

/// `index in range(0, 3)`, as an index.
pub(crate) fn component_index(index: &Expr) -> Option<usize> {
    if index.is_Float() {
        not_ported("a float as the index of a base vector");
    }
    let i = usize::try_from(index.as_int()?.as_i64()?).ok()?;
    (i < 3).then_some(i)
}

/// `BaseVector(index, system, pretty_str, latex_str)`.
pub fn base_vector(
    index: &Expr,
    system: &Expr,
    pretty_str: Option<&str>,
    latex_str: Option<&str>,
) -> Expr {
    let pretty = pretty_str.map_or_else(|| format!("x{index}"), str::to_string);
    let latex = latex_str.map_or_else(|| format!("x_{index}"), str::to_string);
    // Verify arguments
    if component_index(index).is_none() {
        raise(ErrorKind::ValueError, "index must be 0, 1 or 2");
    }
    if !coordsys::is_system(system) {
        raise(ErrorKind::TypeError, "system should be a CoordSys3D");
    }
    super::raw_with_attrs(
        C::BaseVector,
        vec![index.clone(), system.clone()],
        vec![
            ("_pretty_form", AttrValue::Str(pretty.into())),
            ("_latex_form", AttrValue::Str(latex.into())),
        ],
    )
}

/// `VectorAdd(*args)`.
pub fn vector_add(args: Vec<Expr>) -> Expr {
    bd::add(Family::Vector, args)
}

/// `VectorMul(*args)`.
pub fn vector_mul(args: Vec<Expr>) -> Expr {
    bd::mul(Family::Vector, args)
}

/// `Cross(expr1, expr2)`, not evaluated.
pub fn cross_node(expr1: &Expr, expr2: &Expr) -> Expr {
    if key_gt(expr1, expr2) {
        return ops::neg(&cross_node(expr2, expr1));
    }
    Expr::make(C::Cross, Data::None, vec![expr1.clone(), expr2.clone()])
}

/// `Dot(expr1, expr2)`, not evaluated.
pub fn dot_node(expr1: &Expr, expr2: &Expr) -> Expr {
    let mut args = vec![expr1.clone(), expr2.clone()];
    crate::compare::sorted_default(&mut args);
    Expr::make(C::Dot, Data::None, args)
}

/// `default_sort_key(a) > default_sort_key(b)`.
fn key_gt(a: &Expr, b: &Expr) -> bool {
    let key = |e| crate::compare::default_sort_key(e, None);
    let (a, b) = (key(a), key(b));
    // (tuples compare by the first items that differ)
    !crate::compare::key_eq(&a, &b) && crate::compare::key_lt(&b, &a)
}

/// The function `cross(vect1, vect2)`.
pub fn cross_of(vect1: &Expr, vect2: &Expr) -> Expr {
    if vect1.is_Add() {
        return vector_add(vect1.args().iter().map(|i| cross_of(i, vect2)).collect());
    }
    if vect2.is_Add() {
        return vector_add(vect2.args().iter().map(|i| cross_of(vect1, i)).collect());
    }
    if vect1.is_cls(C::BaseVector) && vect2.is_cls(C::BaseVector) {
        let (sys1, sys2) = (bd::sys(vect1), bd::sys(vect2));
        if sys1 == sys2 {
            let n1 = component_index(vect1.arg(0)).expect("an index");
            let n2 = component_index(vect2.arg(0)).expect("an index");
            if n1 == n2 {
                return zero();
            }
            let n3 = 3 - n1 - n2;
            let sign = if (n1 + 1) % 3 == n2 { 1 } else { -1 };
            return ops::mul(&Expr::integer(sign), &coordsys::base_vectors(&sys1)[n3]);
        }
        return match catch_kind(ErrorKind::ValueError, || {
            express::express(vect1, &sys2, None, false)
        }) {
            None => cross_node(vect1, vect2),
            Some(v) => cross_of(&v, vect2),
        };
    }
    if vect1.is_cls(C::VectorZero) || vect2.is_cls(C::VectorZero) {
        return zero();
    }
    if vect1.is_cls(C::VectorMul) {
        let (v1, m1) = (bd::base_instance(vect1), bd::measure_number(vect1));
        return ops::mul(&m1, &cross_of(&v1, vect2));
    }
    if vect2.is_cls(C::VectorMul) {
        let (v2, m2) = (bd::base_instance(vect2), bd::measure_number(vect2));
        return ops::mul(&m2, &cross_of(vect1, &v2));
    }
    cross_node(vect1, vect2)
}

/// The function `dot(vect1, vect2)`.
pub fn dot_of(vect1: &Expr, vect2: &Expr) -> Expr {
    if vect1.is_Add() {
        return crate::add::add(vect1.args().iter().map(|i| dot_of(i, vect2)).collect());
    }
    if vect2.is_Add() {
        return crate::add::add(vect2.args().iter().map(|i| dot_of(vect1, i)).collect());
    }
    if vect1.is_cls(C::BaseVector) && vect2.is_cls(C::BaseVector) {
        let (sys1, sys2) = (bd::sys(vect1), bd::sys(vect2));
        if sys1 == sys2 {
            return if vect1 == vect2 { s::one() } else { s::zero() };
        }
        return match catch_kind(ErrorKind::ValueError, || {
            express::express(vect2, &sys1, None, false)
        }) {
            None => dot_node(vect1, vect2),
            Some(v) => dot_of(vect1, &v),
        };
    }
    if vect1.is_cls(C::VectorZero) || vect2.is_cls(C::VectorZero) {
        return s::zero();
    }
    if vect1.is_cls(C::VectorMul) {
        let (v1, m1) = (bd::base_instance(vect1), bd::measure_number(vect1));
        return ops::mul(&m1, &dot_of(&v1, vect2));
    }
    if vect2.is_cls(C::VectorMul) {
        let (v2, m2) = (bd::base_instance(vect2), bd::measure_number(vect2));
        return ops::mul(&m2, &dot_of(vect1, &v2));
    }
    dot_node(vect1, vect2)
}

/// `Vector.dot(self, other)` (`self & other`), for a vector or a dyadic.
pub fn dot(this: &Expr, other: &Expr) -> Expr {
    if dyadic::is_dyadic(other) {
        let mut outvec = zero();
        if this.is_cls(C::VectorZero) {
            return outvec;
        }
        for (k, v) in bd::components(other).iter() {
            let vect_dot = dot(k.arg(0), this);
            let term = ops::mul(&ops::mul(&vect_dot, v), k.arg(1));
            outvec = ops::add(&outvec, &term);
        }
        return outvec;
    }
    if other.is_cls(C::Del) {
        not_ported("Vector.dot(Del): a Python function");
    }
    if !is_vector(other) {
        raise(
            ErrorKind::TypeError,
            format!(
                "{} is not a vector, dyadic or del operator",
                other.class_name()
            ),
        );
    }
    dot_of(this, other)
}

/// `Vector.cross(self, other)` (`self ^ other`).
pub fn cross(this: &Expr, other: &Expr) -> Expr {
    if dyadic::is_dyadic(other) {
        let mut outdyad = dyadic::zero();
        if this.is_cls(C::VectorZero) {
            return outdyad;
        }
        for (k, v) in bd::components(other).iter() {
            let cross_product = cross(this, k.arg(0));
            let outer = outer(&cross_product, k.arg(1));
            outdyad = ops::add(&outdyad, &ops::mul(v, &outer));
        }
        return outdyad;
    }
    cross_of(this, other)
}

/// `Vector.outer(self, other)` (`self | other`).
pub fn outer(this: &Expr, other: &Expr) -> Expr {
    if !is_vector(other) {
        raise(ErrorKind::TypeError, "Invalid operand for outer product");
    }
    if this.is_cls(C::VectorZero) || other.is_cls(C::VectorZero) {
        return dyadic::zero();
    }
    // Iterate over components of both the vectors to generate
    // the required Dyadic instance
    let (a, b) = (bd::components(this), bd::components(other));
    let mut args = Vec::new();
    for (k1, v1) in a.iter() {
        for (k2, v2) in b.iter() {
            args.push(ops::mul(&ops::mul(v1, v2), &dyadic::base_dyadic(k1, k2)));
        }
    }
    dyadic::dyadic_add(args)
}

/// `Vector.magnitude(self)`.
pub fn magnitude(this: &Expr) -> Expr {
    crate::power::pow(&dot(this, this), &s::half())
}

/// `Vector.normalize(self)`; the zero vector is its own.
pub fn normalize(this: &Expr) -> Expr {
    if this.is_cls(C::VectorZero) {
        return this.clone();
    }
    ops::div(this, &magnitude(this))
}

/// `Vector.equals(self, other)`.
pub fn equals(this: &Expr, other: &Expr) -> Option<bool> {
    let diff = ops::sub(this, other);
    let diff_mag2 = dot(&diff, &diff);
    crate::relational::equals(&diff_mag2, &s::zero())
}

/// `Vector.projection(self, other, scalar=scalar)`.
pub fn projection(this: &Expr, other: &Expr, scalar: bool) -> Expr {
    if equals(this, &zero()) == Some(true) {
        return if scalar { s::zero() } else { zero() };
    }
    let ratio = ops::div(&dot(this, other), &dot(this, this));
    if scalar {
        ratio
    } else {
        ops::mul(&ratio, this)
    }
}

/// `Vector._projections`: the components, those that are zero too.
pub fn projections(this: &Expr) -> [Expr; 3] {
    if this.is_cls(C::VectorZero) {
        return [s::zero(), s::zero(), s::zero()];
    }
    let systems = express::coord_systems(this);
    let [system] = systems.as_slice() else {
        // next(iter(...)) of a frozenset
        not_ported("Vector._projections in several coordinate systems (set order)");
    };
    coordsys::base_vectors(system).map(|i| dot(this, &i))
}

/// `Vector.to_matrix(self, system)`.
pub fn to_matrix(this: &Expr, system: &Expr) -> Expr {
    let v = coordsys::base_vectors(system).map(|unit| dot(this, &unit));
    matrix::matrix(3, 1, v.to_vec())
}

/// `Vector.separate(self)`: the part in each coordinate system.
pub fn separate(this: &Expr) -> PyDict<Expr, Expr> {
    let mut parts: PyDict<Expr, Expr> = PyDict::new();
    for (vect, measure) in bd::components(this).iter() {
        let system = vect.arg(1).clone();
        let part = parts.get(&system).cloned().unwrap_or_else(zero);
        parts.insert(system, ops::add(&part, &ops::mul(vect, measure)));
    }
    parts
}

/// The postprocessor of `Add` for a sum that has a `Vector` among its
/// terms: `VectorAdd(*vectors).doit(deep=False)`, `vectors` the terms whose
/// kind is `VectorKind`.
pub(crate) fn add_postprocessor(sum: &Expr) -> Expr {
    let vectors: Vec<Expr> = sum
        .args()
        .iter()
        .filter(|t| matches!(crate::kind::kind(t), crate::kind::Kind::Vector(_)))
        .cloned()
        .collect();
    let mut hints = crate::functions::Hints::default();
    hints.set("deep", crate::functions::HintValue::Bool(false));
    vector_add(vectors).doit(&hints)
}

/// Whether [`add_postprocessor`] is for this new object.
pub(crate) fn needs_postprocessing(e: &Expr) -> bool {
    e.is_cls(C::Add)
        && e.args()
            .iter()
            .any(|a| a.info().area && a.is_a(Tag::Vector))
}
