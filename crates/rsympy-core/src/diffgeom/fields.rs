//! The fields and operators of `sympy.diffgeom.diffgeom`: scalar and vector
//! fields, forms, their products and derivatives.

use std::collections::HashSet;

use super::coords::{self, jacobian, symbols, sys_dim};
use crate::add::add;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::{Data, Expr};
use crate::exprtools::via::subs_list;
use crate::functions::{Hints, call_undefined, undefined_function};
use crate::generated::ClassId as C;
use crate::mul::mul;
use crate::numbers::s;
use crate::ops;
use crate::rcall::{call as call_expr, rcall};

fn node(cls: C, args: Vec<Expr>) -> Expr {
    Expr::make(cls, Data::None, args)
}

fn value_error(m: &str) -> ! {
    raise(ErrorKind::ValueError, m)
}

/// `isinstance(e, TensorProduct)`: a `WedgeProduct` is one.
fn is_tensor_product(e: &Expr) -> bool {
    matches!(e.cls(), C::DiffgeomTensorProduct | C::WedgeProduct)
}

/// The objects of `sympy.diffgeom` that act on fields when called.
pub fn is_operator(e: &Expr) -> bool {
    matches!(
        e.cls(),
        C::BaseVectorField
            | C::DiffgeomCommutator
            | C::Differential
            | C::DiffgeomTensorProduct
            | C::WedgeProduct
            | C::LieDerivative
            | C::BaseCovarDerivativeOp
            | C::CovarDerivativeOp
    )
}

/// `list(e.atoms(*classes))`. (SymPy's order is a set's.)
pub(crate) fn atoms(e: &Expr, classes: &[C]) -> Vec<Expr> {
    e.atoms_where(|x| classes.contains(&x.cls()))
}

/// `set` of the systems of these fields, in first-seen order.
fn systems(fields: &[Expr]) -> Vec<Expr> {
    let mut seen = HashSet::new();
    fields
        .iter()
        .map(|f| f.arg(0).clone())
        .filter(|s| seen.insert(s.clone()))
        .collect()
}

/// `_find_coords(expr)`: the coordinate systems in an expression.
pub(crate) fn find_coords(e: &Expr) -> Vec<Expr> {
    systems(&atoms(e, &[C::BaseScalarField, C::BaseVectorField]))
}

/// `simplify(e)`, for what `simplify` returns as it is.
pub(crate) fn simplify(e: &Expr) -> Expr {
    // expr.is_zero: S.Zero if not expr.is_Number else expr
    if e.is_zero() == Some(true) && !e.is_Number() {
        return s::zero();
    }
    if e.is_Atom() && e.args().is_empty() {
        return e.clone();
    }
    not_ported("sympy.simplify.simplify.simplify")
}

// ---------------------------------------------------------------------------
// Orders

#[derive(Clone, Copy, PartialEq)]
enum Order {
    Contravariant,
    Covariant,
}

fn order(e: &Expr, kind: Order, strict: bool) -> i64 {
    let (terms, factors, power) = match kind {
        Order::Contravariant => (
            "Misformed expression containing contravariant fields of varying order.",
            "Misformed expression containing multiplication between vectors.",
            "Misformed expression containing a power of a vector.",
        ),
        Order::Covariant => (
            "Misformed expression containing form fields of varying order.",
            "Misformed expression containing multiplication between forms.",
            "Misformed expression containing a power of a form.",
        ),
    };
    let sub = |a: &Expr| order(a, kind, false);
    match e.cls() {
        C::Add => {
            let orders: Vec<i64> = e.args().iter().map(sub).collect();
            if orders.iter().any(|o| *o != orders[0]) {
                value_error(terms);
            }
            orders[0]
        }
        C::Mul => {
            let orders: Vec<i64> = e.args().iter().map(sub).collect();
            let mut not_zero = orders.into_iter().filter(|o| *o != 0);
            let first = not_zero.next().unwrap_or(0);
            if not_zero.next().is_some() {
                value_error(factors);
            }
            first
        }
        C::Pow => {
            // (contravariant_order asks for covariant orders here too)
            if e.args().iter().any(|a| covariant_order(a, false) != 0) {
                value_error(power);
            }
            0
        }
        C::BaseVectorField if kind == Order::Contravariant => 1,
        C::Differential if kind == Order::Covariant => sub(e.arg(0)) + 1,
        _ if is_tensor_product(e) => e.args().iter().map(sub).sum(),
        _ if !strict || !atoms(e, &[C::BaseScalarField]).is_empty() => 0,
        // If it does not contain anything related to the diffgeom module
        // and it is _strict
        _ => -1,
    }
}

/// `contravariant_order(expr, _strict)`.
pub fn contravariant_order(e: &Expr, strict: bool) -> i64 {
    order(e, Order::Contravariant, strict)
}

/// `covariant_order(expr, _strict)`.
pub fn covariant_order(e: &Expr, strict: bool) -> i64 {
    order(e, Order::Covariant, strict)
}

/// The covariant and the contravariant order together, of `None` too.
fn total_order(e: &Expr) -> i64 {
    covariant_order(e, false) + contravariant_order(e, false)
}

/// Whether `e` is a vector field: contravariant of order 1, and no form.
pub(crate) fn is_vector_field(e: &Expr) -> bool {
    contravariant_order(e, false) == 1 && covariant_order(e, false) == 0
}

// ---------------------------------------------------------------------------
// Constructors

/// `BaseScalarField(coord_sys, index)`.
pub fn base_scalar_field(sys: &Expr, index: &Expr) -> Expr {
    node(C::BaseScalarField, vec![sys.clone(), index.clone()])
}

/// `BaseVectorField(coord_sys, index)`.
pub fn base_vector_field(sys: &Expr, index: &Expr) -> Expr {
    node(C::BaseVectorField, vec![sys.clone(), index.clone()])
}

/// `Commutator(v1, v2)`.
pub fn commutator(v1: &Expr, v2: &Expr) -> Expr {
    if !is_vector_field(v1) || !is_vector_field(v2) {
        value_error("Only commutators of vector fields are supported.");
    }
    if v1 == v2 {
        return s::zero();
    }
    let mut coord_sys = find_coords(v1);
    for c in find_coords(v2) {
        if !coord_sys.contains(&c) {
            coord_sys.push(c);
        }
    }
    if coord_sys.len() != 1 {
        return node(C::DiffgeomCommutator, vec![v1.clone(), v2.clone()]);
    }
    // Only one coordinate systems is used, hence it is easy enough to
    // actually evaluate the commutator.
    if [v1, v2].iter().all(|v| v.is_cls(C::BaseVectorField)) {
        return s::zero();
    }
    let coeffs = |v: &Expr| -> Vec<(Expr, Expr)> {
        let expanded = v.expand(true, &Hints::default());
        atoms(v, &[C::BaseVectorField])
            .into_iter()
            .map(|b| (expanded.coeff(&b, 1, false), b))
            .collect()
    };
    let (first, second) = (coeffs(v1), coeffs(v2));
    let mut res = s::zero();
    let derived = |b: &Expr, c: &Expr| call_vector_field(b, Some(c));
    for (c1, b1) in &first {
        for (c2, b2) in &second {
            // c1*b1(c2)*b2 - c2*b2(c1)*b1
            let a = ops::mul(&ops::mul(c1, &derived(b1, c2)), b2);
            let b = ops::mul(&ops::mul(c2, &derived(b2, c1)), b1);
            res = ops::add(&res, &ops::sub(&a, &b));
        }
    }
    res
}

/// `Differential(form_field)`.
pub fn differential(form_field: &Expr) -> Expr {
    if contravariant_order(form_field, false) != 0 {
        value_error("A vector field was supplied as an argument to Differential.");
    }
    if form_field.is_cls(C::Differential) {
        return s::zero();
    }
    node(C::Differential, vec![form_field.clone()])
}

/// `TensorProduct(*args)`.
pub fn tensor_product(args: &[Expr]) -> Expr {
    product(C::DiffgeomTensorProduct, args)
}

/// `WedgeProduct(*args)`.
pub fn wedge_product(args: &[Expr]) -> Expr {
    product(C::WedgeProduct, args)
}

/// `TensorProduct.__new__(cls, *args)`.
fn product(cls: C, args: &[Expr]) -> Expr {
    let (multifields, scalars): (Vec<Expr>, Vec<Expr>) =
        args.iter().cloned().partition(|m| total_order(m) != 0);
    let scalar = mul(scalars);
    match multifields.as_slice() {
        [] => scalar,
        [m] => ops::mul(&scalar, m),
        _ => ops::mul(&scalar, &node(cls, multifields)),
    }
}

/// `LieDerivative(v_field, expr)`.
pub fn lie_derivative(v_field: &Expr, expr: &Expr) -> Expr {
    let expr_form_ord = covariant_order(expr, false);
    if !is_vector_field(v_field) {
        value_error(
            "Lie derivatives are defined only with respect to vector fields. The supplied argument was not a vector field.",
        );
    }
    if expr_form_ord > 0 {
        return node(C::LieDerivative, vec![v_field.clone(), expr.clone()]);
    }
    if !atoms(expr, &[C::BaseVectorField]).is_empty() {
        commutator(v_field, expr)
    } else {
        rcall(v_field, &[Some(expr.clone())])
    }
}

/// `BaseCovarDerivativeOp(coord_sys, index, christoffel)`, `christoffel` an
/// `ImmutableDenseNDimArray`.
pub fn base_covar_derivative_op(sys: &Expr, index: &Expr, christoffel: &Expr) -> Expr {
    node(
        C::BaseCovarDerivativeOp,
        vec![sys.clone(), index.clone(), christoffel.clone()],
    )
}

/// What `CovarDerivativeOp.__new__` checks of `wrt` before it looks at the
/// Christoffel symbols.
pub fn check_wrt(wrt: &Expr) {
    if systems(&atoms(wrt, &[C::BaseVectorField])).len() > 1 {
        raise(ErrorKind::NotImplementedError, "");
    }
    if !is_vector_field(wrt) {
        value_error(
            "Covariant derivatives are defined only with respect to vector fields. The supplied argument was not a vector field.",
        );
    }
}

/// `CovarDerivativeOp(wrt, christoffel)`, `christoffel` an
/// `ImmutableDenseNDimArray`.
pub fn covar_derivative_op(wrt: &Expr, christoffel: &Expr) -> Expr {
    check_wrt(wrt);
    node(C::CovarDerivativeOp, vec![wrt.clone(), christoffel.clone()])
}

// ---------------------------------------------------------------------------
// Calls

/// `e(*args)`; an argument that is `None` in Python is `None`.
pub fn call(e: &Expr, args: &[Option<Expr>]) -> Expr {
    let one = || match args {
        [a] => a.as_ref(),
        _ => raise(
            ErrorKind::TypeError,
            format!(
                "{}.__call__() takes 2 positional arguments but {} were given",
                e.class_name(),
                args.len() + 1
            ),
        ),
    };
    let attribute_error = || -> ! {
        raise(
            ErrorKind::AttributeError,
            "'NoneType' object has no attribute 'atoms'",
        )
    };
    match e.cls() {
        C::BaseScalarField => call_scalar_field(e, args),
        C::BaseVectorField => call_vector_field(e, one()),
        C::DiffgeomCommutator => {
            let f = [one().cloned()];
            // self.v1(self.v2(f)) - self.v2(self.v1(f))
            let (v1, v2) = (e.arg(0), e.arg(1));
            let a = call_expr(v1, &[Some(call_expr(v2, &f))]);
            let b = call_expr(v2, &[Some(call_expr(v1, &f))]);
            ops::sub(&a, &b)
        }
        C::Differential => call_differential(e, args),
        C::DiffgeomTensorProduct => call_tensor_product(e, args),
        C::WedgeProduct => call_wedge_product(e, args),
        C::LieDerivative => call_lie_derivative(e, args),
        C::BaseCovarDerivativeOp => {
            call_base_covar_derivative_op(e, one().unwrap_or_else(|| attribute_error()))
        }
        C::CovarDerivativeOp => {
            // self._wrt.subs(zip(vectors, base_ops)).rcall(field)
            let pairs: Vec<(Expr, Expr)> = atoms(e.arg(0), &[C::BaseVectorField])
                .into_iter()
                .map(|v| {
                    let op = base_covar_derivative_op(v.arg(0), v.arg(1), e.arg(1));
                    (v, op)
                })
                .collect();
            rcall(&subs_list(e.arg(0), &pairs), &[one().cloned()])
        }
        _ => unreachable!("a callable of sympy.diffgeom"),
    }
}

/// `BaseScalarField.__call__`.
fn call_scalar_field(e: &Expr, args: &[Option<Expr>]) -> Expr {
    let point = match args {
        [] => raise(ErrorKind::IndexError, "tuple index out of range"),
        [Some(p)] if p.is_cls(C::DiffgeomPoint) => p,
        _ => return e.clone(),
    };
    let coords = coords::point_coords(point, Some(e.arg(0))).flat();
    // XXX Calling doit  is necessary with all the Subs expressions
    // XXX Calling simplify is necessary with all the trig expressions
    simplify(&coords[coords::place(e.arg(1), coords.len())]).doit(&Hints::default())
}

/// `Function('_#_%s' % i)(x)` for each of `fields`: stand-ins that can be
/// derived.
fn dummy_functions(fields: &[Expr], x: &Expr) -> Vec<Expr> {
    (0..fields.len())
        .map(|i| {
            call_undefined(
                &undefined_function(&format!("_#_{i}"), &[]),
                vec![x.clone()],
            )
        })
        .collect()
}

fn zip(a: &[Expr], b: &[Expr]) -> Vec<(Expr, Expr)> {
    a.iter().cloned().zip(b.iter().cloned()).collect()
}

/// `BaseVectorField.__call__`.
fn call_vector_field(e: &Expr, scalar_field: Option<&Expr>) -> Expr {
    let Some(scalar_field) = scalar_field else {
        return e.clone();
    };
    if covariant_order(scalar_field, false) != 0 || contravariant_order(scalar_field, false) != 0 {
        value_error("Only scalar fields can be supplied as arguments to vector fields.");
    }
    let (sys, index) = (e.arg(0), e.arg(1));
    let base_scalars = atoms(scalar_field, &[C::BaseScalarField]);

    // First step: e_x(x+r**2) -> e_x(x) + 2*r*e_x(r)
    let d_var = crate::symbol::dummy(None, &[]);
    let d_funcs = dummy_functions(&base_scalars, &d_var);
    let d_result = subs_list(scalar_field, &zip(&base_scalars, &d_funcs)).diff(&d_var);

    // Second step: e_x(x) -> 1 and e_x(r) -> cos(atan2(x, y))
    let coords = symbols(sys);
    let d_funcs_deriv: Vec<Expr> = d_funcs.iter().map(|f| f.diff(&d_var)).collect();
    let d_funcs_deriv_sub: Vec<Expr> = base_scalars
        .iter()
        .map(|b| {
            let jac = jacobian(sys, b.arg(0), Some(&coords));
            let row = &jac[coords::place(b.arg(1), jac.len())];
            row[coords::place(index, row.len())].clone()
        })
        .collect();
    let d_result = subs_list(&d_result, &zip(&d_funcs_deriv, &d_funcs_deriv_sub));

    // Remove the dummies
    let result = subs_list(&d_result, &zip(&d_funcs, &base_scalars));
    let result = subs_list(&result, &zip(&coords, &coords::base_scalars(sys)));
    result.doit(&Hints::default())
}

/// `Differential.__call__`.
fn call_differential(e: &Expr, vector_fields: &[Option<Expr>]) -> Expr {
    if vector_fields.iter().flatten().any(|a| !is_vector_field(a)) {
        value_error("The arguments supplied to Differential should be vector fields or Nones.");
    }
    let f = e.arg(0);
    let v = vector_fields;
    let k = v.len();
    if let [v] = v {
        return match v {
            Some(v) => rcall(v, &[Some(f.clone())]),
            None => e.clone(),
        };
    }
    // For higher form it is more complicated:
    // Invariant formula:
    // https://en.wikipedia.org/wiki/Exterior_derivative#Invariant_formula
    // df(v1, ... vn) = +/- vi(f(v1..no i..vn))
    //                  +/- f([vi,vj],v1..no i, no j..vn)
    let signed = |n: usize, t: &Expr| ops::mul(&Expr::integer(if n % 2 == 0 { 1 } else { -1 }), t);
    let mut ret = s::zero();
    for i in 0..k {
        let Some(vi) = &v[i] else {
            raise(
                ErrorKind::AttributeError,
                "'NoneType' object has no attribute 'rcall'",
            )
        };
        let rest: Vec<Option<Expr>> = v[..i].iter().chain(&v[i + 1..]).cloned().collect();
        let t = rcall(f, &rest);
        ret = ops::add(&ret, &signed(i, &rcall(vi, &[Some(t)])));
        for j in i + 1..k {
            let Some(vj) = &v[j] else {
                value_error("Only commutators of vector fields are supported.")
            };
            let c = commutator(vi, vj);
            if c.is_cls(C::Zero) {
                continue;
            }
            let args: Vec<Option<Expr>> = std::iter::once(Some(c))
                .chain(v[..i].iter().cloned())
                .chain(v[i + 1..j].iter().cloned())
                .chain(v[j + 1..].iter().cloned())
                .collect();
            ret = ops::add(&ret, &signed(i + j, &rcall(f, &args)));
        }
    }
    ret
}

/// `TensorProduct.__call__`.
fn call_tensor_product(e: &Expr, fields: &[Option<Expr>]) -> Expr {
    let tot_order = usize::try_from(total_order(e)).unwrap_or(0);
    let mut fields = fields.to_vec();
    if fields.len() < tot_order {
        fields.resize(tot_order, None);
    }
    let last = e.args().len() - 1;
    let mut start = 0;
    let mut multipliers = Vec::new();
    for (i, f) in e.args().iter().enumerate() {
        let end = if i == last {
            fields.len()
        } else {
            (start + total_order(f) as usize).min(fields.len())
        };
        multipliers.push(rcall(f, &fields[start..end]));
        start = end;
    }
    tensor_product(&multipliers)
}

/// The permutations of `0..n` in the order of `itertools.permutations`,
/// each with its signature.
fn permutations(n: usize) -> Vec<(Vec<usize>, i64)> {
    fn extend(n: usize, prefix: &mut Vec<usize>, sign: i64, out: &mut Vec<(Vec<usize>, i64)>) {
        if prefix.len() == n {
            out.push((prefix.clone(), sign));
            return;
        }
        let left: Vec<usize> = (0..n).filter(|i| !prefix.contains(i)).collect();
        for (skipped, i) in left.into_iter().enumerate() {
            // `i` goes before the `skipped` smaller ones
            let sign = if skipped % 2 == 0 { sign } else { -sign };
            prefix.push(i);
            extend(n, prefix, sign, out);
            prefix.pop();
        }
    }
    let mut out = Vec::new();
    extend(n, &mut Vec::new(), 1, &mut out);
    out
}

/// `WedgeProduct.__call__`.
fn call_wedge_product(e: &Expr, fields: &[Option<Expr>]) -> Expr {
    let orders = e
        .args()
        .iter()
        .map(|a| crate::functions::factorials::factorial(&Expr::integer(total_order(a))))
        .collect();
    let factor = ops::div(&s::one(), &mul(orders));
    let tensor_prod = tensor_product(e.args());
    let terms = permutations(fields.len())
        .into_iter()
        .map(|(p, sign)| {
            let permuted: Vec<Option<Expr>> = p.iter().map(|i| fields[*i].clone()).collect();
            ops::mul(&call_expr(&tensor_prod, &permuted), &Expr::integer(sign))
        })
        .collect();
    ops::mul(&factor, &add(terms))
}

/// `LieDerivative.__call__`.
fn call_lie_derivative(e: &Expr, args: &[Option<Expr>]) -> Expr {
    let (v, expr) = (e.arg(0), e.arg(1));
    let lead_term = call_expr(v, &[Some(call_expr(expr, args))]);
    let args: Vec<&Expr> = args
        .iter()
        .map(|a| {
            a.as_ref()
                .unwrap_or_else(|| value_error("Only commutators of vector fields are supported."))
        })
        .collect();
    let rest = (0..args.len())
        .map(|i| {
            let mut factors: Vec<Expr> = args.iter().map(|a| (*a).clone()).collect();
            factors[i] = commutator(v, args[i]);
            mul(factors)
        })
        .collect();
    ops::sub(&lead_term, &add(rest))
}

/// `BaseCovarDerivativeOp.__call__`.
fn call_base_covar_derivative_op(e: &Expr, field: &Expr) -> Expr {
    if covariant_order(field, false) != 0 {
        raise(ErrorKind::NotImplementedError, "");
    }
    let (sys, index, christoffel) = (e.arg(0), e.arg(1), e.arg(2));

    let field = vectors_in_basis(field, sys);

    let wrt_vector = base_vector_field(sys, index);
    let wrt_scalar = base_scalar_field(sys, index);
    let vectors = atoms(&field, &[C::BaseVectorField]);
    let derive = |f: &Expr| call_vector_field(&wrt_vector, Some(f));

    // First step: replace all vectors with something susceptible to
    // derivation and do the derivation
    let d_funcs = dummy_functions(&vectors, &wrt_scalar);
    let d_result = derive(&subs_list(&field, &zip(&vectors, &d_funcs)));

    // Second step: backsubstitute the vectors in
    let d_result = subs_list(&d_result, &zip(&d_funcs, &vectors));

    // Third step: evaluate the derivatives of the vectors
    let derivs: Vec<Expr> = vectors
        .iter()
        .map(|v| {
            let terms = (0..sys_dim(v.arg(0)))
                .map(|k| {
                    let k = Expr::integer(k as i64);
                    let c = super::metric::array_item(christoffel, &[&k, index, v.arg(1)]);
                    ops::mul(&c, &base_vector_field(v.arg(0), &k))
                })
                .collect();
            add(terms)
        })
        .collect();
    let to_subs: Vec<Expr> = d_funcs.iter().map(derive).collect();
    let result = subs_list(&d_result, &zip(&to_subs, &derivs));

    // Remove the dummies
    subs_list(&result, &zip(&d_funcs, &vectors)).doit(&Hints::default())
}

/// `vectors_in_basis(expr, to_sys)`: all base vectors written in those of
/// another system.
pub fn vectors_in_basis(e: &Expr, to_sys: &Expr) -> Expr {
    let vectors = atoms(e, &[C::BaseVectorField]);
    let new_vectors: Vec<Expr> = vectors
        .iter()
        .map(|v| {
            let cs = v.arg(0);
            let jac = jacobian(cs, to_sys, Some(&coords::base_scalars(cs)));
            // (jac.T*Matrix(to_sys.base_vectors()))[v._index]
            let index = coords::place(v.arg(1), jac.first().map_or(0, Vec::len));
            let products = jac
                .iter()
                .zip(coords::base_vectors(to_sys))
                .map(|(row, b)| ops::mul(&row[index], &b))
                .collect();
            add(products)
        })
        .collect();
    subs_list(e, &zip(&vectors, &new_vectors))
}
