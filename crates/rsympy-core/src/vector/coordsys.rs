//! `sympy.vector.coordsysrect`: `CoordSys3D`.
//!
//! The args are `(Str(name), transformation[, parent])`; the transformation
//! is `Tuple(rotation_matrix, location)`, `Str(name of a known one)` or a
//! `Lambda`. The names of the base vectors and scalars are attributes
//! (`_vector_names`, `_variable_names`); a system without them has the
//! default ones. Everything else is computed from the args.

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::{AttrValue, Expr};
use crate::functions::{call, lambda};
use crate::generated::ClassId as C;
use crate::numbers::{py_eq, s};
use crate::ops;
use crate::power::pow;
use crate::py::PyDict;

use super::{deps, express, orienters, point, scalar, tmp_matrix, vector};

/// `isinstance(e, CoordSys3D)`.
pub fn is_system(e: &Expr) -> bool {
    e.is_cls(C::CoordSys3D)
}

/// The arguments of `CoordSys3D(...)`. A transformation given as a string is
/// a `Str` here; a Python tuple or list is not a `Tuple` (see [`new`]).
#[derive(Clone, Copy, Debug)]
pub struct Options<'a> {
    pub name: &'a str,
    pub transformation: Option<&'a Expr>,
    pub parent: Option<&'a Expr>,
    pub location: Option<&'a Expr>,
    pub rotation_matrix: Option<&'a Expr>,
    pub vector_names: Option<&'a [String]>,
    pub variable_names: Option<&'a [String]>,
}

impl<'a> Options<'a> {
    /// `CoordSys3D(name)`.
    pub fn named(name: &'a str) -> Options<'a> {
        Options {
            name,
            transformation: None,
            parent: None,
            location: None,
            rotation_matrix: None,
            vector_names: None,
            variable_names: None,
        }
    }
}

/// `CoordSys3D(name)`.
pub fn named(name: &str) -> Expr {
    new(&Options::named(name))
}

fn three_strings(what: &str, v: &[String]) {
    if v.len() != 3 {
        raise(
            ErrorKind::ValueError,
            format!("{what} must be an iterable of 3 string-types"),
        );
    }
}

fn str_list(v: &[String]) -> AttrValue {
    AttrValue::List(
        v.iter()
            .map(|s| AttrValue::Str(s.as_str().into()))
            .collect(),
    )
}

/// `CoordSys3D(name, transformation, parent, location, rotation_matrix,
/// vector_names, variable_names)`.
pub fn new(o: &Options) -> Expr {
    let mut transformation = o.transformation.cloned();
    let mut rotation_matrix = o.rotation_matrix.cloned();
    let mut location = o.location.cloned();
    if let Some(t) = &transformation {
        if location.is_some() || rotation_matrix.is_some() {
            raise(
                ErrorKind::ValueError,
                "specify either `transformation` or `location`/`rotation_matrix`",
            );
        }
        match t.cls() {
            C::Tuple => {
                let [first, second, rest @ ..] = t.args() else {
                    raise(ErrorKind::IndexError, "tuple index out of range")
                };
                if tmp_matrix::is_matrix(first) {
                    if !rest.is_empty() {
                        raise(
                            ErrorKind::ValueError,
                            "too many values to unpack (expected 2)",
                        );
                    }
                    rotation_matrix = Some(first.clone());
                    location = Some(second.clone());
                } else {
                    transformation = Some(lambda::lambda(first, second));
                }
            }
            // (a Lambda is a Callable)
            C::Lambda | C::IdentityFunction => {
                let x = ["x1", "x2", "x3"].map(|n| crate::symbol::dummy(Some(n), &[]));
                let body = lambda::call(t, &x);
                let signature = crate::construct::raw(C::Tuple, x.to_vec());
                transformation = Some(lambda::lambda(&signature, &body));
            }
            C::Str => {}
            _ => raise(
                ErrorKind::TypeError,
                format!("transformation: wrong type {}", t.class_name()),
            ),
        }
    }

    // If orientation information has been provided, store
    // the rotation matrix accordingly
    let rotation_matrix = match rotation_matrix {
        None => tmp_matrix::identity(3),
        Some(m) if tmp_matrix::is_matrix(&m) => m,
        Some(_) => raise(
            ErrorKind::TypeError,
            "rotation_matrix should be an ImmutableMatrix instance",
        ),
    };

    // If location information is not given, adjust the default
    // location as Vector.zero
    let location = match (o.parent, location) {
        (Some(p), _) if !is_system(p) => {
            raise(ErrorKind::TypeError, "parent should be a CoordSys3D/None")
        }
        (None, _) | (Some(_), None) => vector::zero(),
        (Some(_), Some(l)) => {
            if !vector::is_vector(&l) {
                raise(ErrorKind::TypeError, "location should be a Vector");
            }
            // Check that location does not contain base
            // scalars
            if l.free_symbols().iter().any(scalar::is_base_scalar) {
                raise(
                    ErrorKind::ValueError,
                    "location should not contain BaseScalars",
                );
            }
            l
        }
    };

    let transformation = transformation
        .unwrap_or_else(|| crate::construct::raw(C::Tuple, vec![rotation_matrix, location]));
    match transformation.cls() {
        C::Tuple => {
            // (`translation.dot(i) for i in parent.base_vectors()`, and
            // `_projections`, are asked for already here)
            let l = transformation.arg(1);
            if !vector::is_vector(l) {
                raise(
                    ErrorKind::AttributeError,
                    format!(
                        "'{}' object has no attribute '_projections'",
                        l.class_name()
                    ),
                );
            }
        }
        C::Str => {
            let name = transformation.name().expect("a Str");
            if !matches!(name, "cartesian" | "spherical" | "cylindrical") {
                raise(
                    ErrorKind::ValueError,
                    "Wrong set of parameters.Type of coordinate system is defined",
                );
            }
            if let Some(p) = o.parent
                && lame_coefficients(p).iter().any(|c| !py_eq(c, &s::one()))
            {
                raise(
                    ErrorKind::ValueError,
                    "Parent for pre-defined coordinate system should be Cartesian.",
                );
            }
        }
        _ => {
            if !check_orthogonality(&transformation) {
                raise(
                    ErrorKind::ValueError,
                    "The transformation equation does not \
                     create orthogonal coordinate system",
                );
            }
        }
    }

    if let Some(v) = o.vector_names {
        three_strings("vector_names", v);
    }
    let vectors = o.vector_names.map_or_else(
        || ["i", "j", "k"].map(str::to_string).to_vec(),
        <[_]>::to_vec,
    );
    let variables = o.variable_names.map_or_else(
        || {
            default_variables(&transformation)
                .map(str::to_string)
                .to_vec()
        },
        <[_]>::to_vec,
    );
    if variables.len() < 3 {
        raise(ErrorKind::IndexError, "list index out of range");
    }
    let mut args = vec![point::str_node(o.name), transformation];
    args.extend(o.parent.cloned());
    super::raw_with_attrs(
        C::CoordSys3D,
        args,
        vec![
            ("_vector_names", str_list(&vectors)),
            ("_variable_names", str_list(&variables)),
        ],
    )
}

/// The `variable_names` of a system that is given none.
fn default_variables(transformation: &Expr) -> [&'static str; 3] {
    match transformation.cls() {
        C::Lambda | C::IdentityFunction => ["x1", "x2", "x3"],
        C::Str => match transformation.name() {
            Some("spherical") => ["r", "theta", "phi"],
            Some("cylindrical") => ["r", "theta", "z"],
            _ => ["x", "y", "z"],
        },
        _ => ["x", "y", "z"],
    }
}

fn names(e: &Expr, attr: &str) -> Option<Vec<String>> {
    match e.attr(attr)? {
        AttrValue::List(v) => v
            .iter()
            .map(|s| match s {
                AttrValue::Str(s) => Some(s.to_string()),
                _ => None,
            })
            .collect(),
        _ => None,
    }
}

/// `self._vector_names`.
pub fn vector_names(this: &Expr) -> Vec<String> {
    names(this, "_vector_names").unwrap_or_else(|| ["i", "j", "k"].map(str::to_string).to_vec())
}

/// `self._variable_names`.
pub fn variable_names(this: &Expr) -> Vec<String> {
    names(this, "_variable_names")
        .unwrap_or_else(|| default_variables(this.arg(1)).map(str::to_string).to_vec())
}

/// `self._name`.
pub fn name(this: &Expr) -> &str {
    this.arg(0).name().expect("a Str")
}

/// `self._transformation`.
pub fn transformation(this: &Expr) -> &Expr {
    this.arg(1)
}

/// `self._parent`.
pub fn parent(this: &Expr) -> Option<&Expr> {
    this.args().get(2)
}

/// `self._root`.
pub fn root(this: &Expr) -> Expr {
    let mut this = this;
    while let Some(p) = parent(this) {
        this = p;
    }
    this.clone()
}

/// `self._parent_rotation_matrix`.
pub fn parent_rotation_matrix(this: &Expr) -> Expr {
    match transformation(this) {
        t if t.is_cls(C::Tuple) => t.arg(0).clone(),
        _ => tmp_matrix::identity(3),
    }
}

/// `self.origin`.
pub fn origin(this: &Expr) -> Expr {
    let origin_name = format!("{}.origin", name(this));
    match parent(this) {
        None => point::new(&origin_name, &vector::zero(), None),
        Some(p) => {
            let t = transformation(this);
            let location = if t.is_cls(C::Tuple) {
                t.arg(1).clone()
            } else {
                vector::zero()
            };
            point::locate_new(&origin(p), &origin_name, &location)
        }
    }
}

/// `self.base_vectors()`.
pub fn base_vectors(this: &Expr) -> [Expr; 3] {
    let (names, name) = (vector_names(this), name(this));
    [0, 1, 2].map(|i| {
        let x = &names[i];
        vector::base_vector(
            &Expr::integer(i as i64),
            this,
            Some(&format!("{x}_{name}")),
            Some(&format!(r"\mathbf{{\hat{{{x}}}_{{{name}}}}}")),
        )
    })
}

/// `self.base_scalars()`.
pub fn base_scalars(this: &Expr) -> [Expr; 3] {
    let (names, name) = (variable_names(this), name(this));
    [0, 1, 2].map(|i| {
        let x = &names[i];
        scalar::base_scalar(
            &Expr::integer(i as i64),
            this,
            Some(&format!("{x}_{name}")),
            Some(&format!(r"\mathbf{{{{{x}}}_{{{name}}}}}")),
        )
    })
}

/// The base scalar or vector that is the attribute `attr` of the system
/// (`C.x`, `C.i`): the last one set under this name.
pub fn base_attribute(this: &Expr, attr: &str) -> Option<Expr> {
    let find = |names: Vec<String>| names.iter().take(3).rposition(|n| n == attr);
    if let Some(i) = find(vector_names(this)) {
        return Some(base_vectors(this)[i].clone());
    }
    find(variable_names(this)).map(|i| base_scalars(this)[i].clone())
}

fn sin(x: &Expr) -> Expr {
    call(C::Sin, vec![x.clone()])
}

fn cos(x: &Expr) -> Expr {
    call(C::Cos, vec![x.clone()])
}

fn square(x: &Expr) -> Expr {
    pow(x, &Expr::integer(2))
}

fn sqrt(x: &Expr) -> Expr {
    pow(x, &s::half())
}

fn sum3(v: [Expr; 3]) -> Expr {
    let [a, b, c] = v;
    ops::add(&ops::add(&a, &b), &c)
}

/// `CoordSys3D._get_lame_coeff(...)(*self.base_scalars())`.
pub fn lame_coefficients(this: &Expr) -> [Expr; 3] {
    let t = transformation(this);
    let one = s::one;
    match t.cls() {
        C::Str => {
            let [r, theta, _] = base_scalars(this);
            match t.name() {
                Some("spherical") => {
                    let h = ops::mul(&r, &sin(&theta));
                    [one(), r, h]
                }
                Some("cylindrical") => [one(), r, one()],
                _ => [one(), one(), one()],
            }
        }
        // _calculate_lame_coeff
        C::Lambda | C::IdentityFunction => {
            let x = base_scalars(this);
            let equations = equations_at(t, &x);
            x.each_ref().map(|x| {
                sqrt(&sum3(
                    equations
                        .each_ref()
                        .map(|e| square(&crate::derivative::diff(e, &[x.clone()]))),
                ))
            })
        }
        _ => [one(), one(), one()],
    }
}

/// `equations(x1, x2, x3)[0]`, `[1]` and `[2]`.
fn equations_at(l: &Expr, x: &[Expr; 3]) -> [Expr; 3] {
    let v = lambda::call(l, x);
    match v.args() {
        [a, b, c, ..] if v.is_cls(C::Tuple) => [a.clone(), b.clone(), c.clone()],
        _ if v.is_cls(C::Tuple) => raise(ErrorKind::IndexError, "tuple index out of range"),
        _ => not_ported("a CoordSys3D with a Lambda that gives no tuple"),
    }
}

/// `CoordSys3D._check_orthogonality(equations)`.
pub fn check_orthogonality(equations: &Expr) -> bool {
    let x = ["x1", "x2", "x3"].map(|n| crate::symbol::dummy(Some(n), &[]));
    let equations = equations_at(equations, &x);
    let v = x.each_ref().map(|x| {
        equations
            .each_ref()
            .map(|e| crate::derivative::diff(e, &[x.clone()]))
    });
    let is_zero = |e: &Expr| py_eq(&deps::simplify(e), &s::zero());
    if v.iter().any(|i| is_zero(&sum3(i.clone()))) {
        return false;
    }
    let dot = |a: &[Expr; 3], b: &[Expr; 3]| {
        crate::add::add((0..3).map(|i| ops::mul(&a[i], &b[i])).collect())
    };
    is_zero(&dot(&v[0], &v[1])) && is_zero(&dot(&v[1], &v[2])) && is_zero(&dot(&v[2], &v[0]))
}

/// `CoordSys3D._rotation_trans_equations(matrix, equations)`.
pub fn rotation_trans_equations(matrix: &Expr, equations: &[Expr]) -> Vec<Expr> {
    let v = tmp_matrix::matrix(equations.len(), 1, equations.to_vec());
    tmp_matrix::flat(&tmp_matrix::mul(matrix, &v)).to_vec()
}

/// `self.transformation_to_parent()`: a tuple of three (a `Tuple` if the
/// transformation is a `Lambda`).
pub fn transformation_to_parent(this: &Expr) -> [Expr; 3] {
    let x = base_scalars(this);
    let t = transformation(this);
    match t.cls() {
        C::Str => {
            let [r, theta, h] = x;
            match t.name() {
                Some("spherical") => {
                    let rs = ops::mul(&r, &sin(&theta));
                    [
                        ops::mul(&rs, &cos(&h)),
                        ops::mul(&rs, &sin(&h)),
                        ops::mul(&r, &cos(&theta)),
                    ]
                }
                Some("cylindrical") => [ops::mul(&r, &cos(&theta)), ops::mul(&r, &sin(&theta)), h],
                _ => [r, theta, h],
            }
        }
        C::Lambda | C::IdentityFunction => equations_at(t, &x),
        // _compose_rotation_and_translation
        _ => {
            let v = rotation_trans_equations(t.arg(0), &x);
            let [a, b, c]: [Expr; 3] = v.try_into().expect("three rows");
            let Some(p) = parent(this) else {
                return [a, b, c];
            };
            let [dx, dy, dz] = base_vectors(p).map(|i| vector::dot(t.arg(1), &i));
            [ops::add(&a, &dx), ops::add(&b, &dy), ops::add(&c, &dz)]
        }
    }
}

/// `self.transformation_from_parent()`: a tuple of three.
pub fn transformation_from_parent(this: &Expr) -> [Expr; 3] {
    let Some(p) = parent(this) else {
        raise(
            ErrorKind::ValueError,
            "no parent coordinate system, use `transformation_from_parent_function()`",
        )
    };
    transformation_from_parent_function(this, &base_scalars(p))
}

/// `self.transformation_from_parent_function()(x, y, z)`.
pub fn transformation_from_parent_function(this: &Expr, xyz: &[Expr; 3]) -> [Expr; 3] {
    let t = transformation(this);
    let [x, y, z] = xyz;
    match t.cls() {
        // _set_inv_trans_equations
        C::Str => {
            let atan2 = || call(C::Atan2, vec![y.clone(), x.clone()]);
            match t.name() {
                Some("spherical") => {
                    let r = sqrt(&sum3(xyz.each_ref().map(square)));
                    let theta = call(C::Acos, vec![ops::div(z, &r)]);
                    [r, theta, atan2()]
                }
                Some("cylindrical") => {
                    [sqrt(&ops::add(&square(x), &square(y))), atan2(), z.clone()]
                }
                _ => xyz.clone(),
            }
        }
        C::Lambda | C::IdentityFunction => {
            raise(ErrorKind::TypeError, "'NoneType' object is not callable")
        }
        // r.inv()*Matrix([x - l[0], y - l[1], z - l[2]])
        _ => {
            let l = vector::projections(t.arg(1));
            let v = [0, 1, 2].map(|i| ops::sub(&xyz[i], &l[i]));
            let v = rotation_trans_equations(&tmp_matrix::inverse(t.arg(0)), &v);
            v.try_into().expect("three rows")
        }
    }
}

/// `self.rotation_matrix(other)`. (With itself, SymPy gives a mutable
/// matrix.)
pub fn rotation_matrix(this: &Expr, other: &Expr) -> Expr {
    if !is_system(other) {
        raise(ErrorKind::TypeError, format!("{other} is not a CoordSys3D"));
    }
    // Handle special cases
    if other == this {
        return tmp_matrix::identity(3);
    } else if Some(other) == parent(this) {
        return parent_rotation_matrix(this);
    } else if parent(other) == Some(this) {
        return tmp_matrix::transpose(&parent_rotation_matrix(other));
    }
    // Else, use tree to calculate position
    let (rootindex, path) = express::path(this, other);
    let mut result = tmp_matrix::identity(3);
    for p in &path[..rootindex] {
        result = tmp_matrix::mul(&result, &parent_rotation_matrix(p));
    }
    for p in &path[rootindex + 1..] {
        result = tmp_matrix::mul(&result, &tmp_matrix::transpose(&parent_rotation_matrix(p)));
    }
    result
}

/// `self.position_wrt(other)`, `other` a point or a system.
pub fn position_wrt(this: &Expr, other: &Expr) -> Expr {
    point::position_wrt(&origin(this), other)
}

/// `self.scalar_map(other)`.
pub fn scalar_map(this: &Expr, other: &Expr) -> PyDict<Expr, Expr> {
    let origin_coords = vector::to_matrix(&position_wrt(this, other), other);
    let relocated_scalars: Vec<Expr> = base_scalars(other)
        .iter()
        .zip(tmp_matrix::flat(&origin_coords))
        .map(|(x, o)| ops::sub(x, o))
        .collect();
    let vars_matrix = rotation_trans_equations(&rotation_matrix(this, other), &relocated_scalars);
    base_scalars(this)
        .into_iter()
        .zip(vars_matrix.iter().map(deps::trigsimp))
        .collect()
}

/// `vector_names`, `variable_names` and `location`: what the methods that
/// make a new system take besides.
#[derive(Clone, Copy, Debug, Default)]
pub struct Names<'a> {
    pub location: Option<&'a Expr>,
    pub vector_names: Option<&'a [String]>,
    pub variable_names: Option<&'a [String]>,
}

/// `self.locate_new(name, position, vector_names, variable_names)`.
pub fn locate_new(this: &Expr, name: &str, position: &Expr, names: Names) -> Expr {
    child(this, name, None, Some(position), names)
}

fn child(
    this: &Expr,
    name: &str,
    rotation_matrix: Option<&Expr>,
    location: Option<&Expr>,
    names: Names,
) -> Expr {
    new(&Options {
        name,
        transformation: None,
        parent: Some(this),
        location,
        rotation_matrix,
        vector_names: Some(names.vector_names.unwrap_or(&vector_names(this))),
        variable_names: Some(names.variable_names.unwrap_or(&variable_names(this))),
    })
}

/// `self.orient_new(name, orienter, ...)`, for one orienter by itself.
pub fn orient_new(this: &Expr, name: &str, orienter: &Expr, names: Names) -> Expr {
    let m = orienters::rotation_matrix(orienter, this);
    let (r, c) = tmp_matrix::shape(&m);
    let flat = tmp_matrix::flat(&m).iter().map(deps::trigsimp).collect();
    let m = tmp_matrix::matrix(r, c, flat);
    child(this, name, Some(&m), names.location, names)
}

/// `self.orient_new(name, (orienter, ...), ...)`, for an iterable of them.
pub fn orient_new_all(this: &Expr, name: &str, orienters: &[Expr], names: Names) -> Expr {
    let mut m = tmp_matrix::identity(3);
    for o in orienters {
        m = tmp_matrix::mul(&m, &orienters::rotation_matrix(o, this));
    }
    child(this, name, Some(&m), names.location, names)
}

/// `self.create_new(name, transformation, variable_names, vector_names)`.
pub fn create_new(this: &Expr, name: &str, transformation: &Expr, names: Names) -> Expr {
    new(&Options {
        name,
        transformation: Some(transformation),
        parent: Some(this),
        location: None,
        rotation_matrix: None,
        vector_names: names.vector_names,
        variable_names: names.variable_names,
    })
}
