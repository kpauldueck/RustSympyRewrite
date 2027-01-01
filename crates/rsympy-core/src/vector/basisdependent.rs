//! `sympy.vector.basisdependent`: what vectors and dyadics have in common.
//!
//! Python's class attributes `_expr_type`, `_mul_func`, `_add_func`,
//! `_zero_func` and `_base_func` are a [`Family`] here.

use std::sync::Arc;

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::{AttrValue, Attrs, Data, Expr};
use crate::facts::{Fact, Kb};
use crate::functions::Hints;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::{py_eq, s};
use crate::ops;
use crate::py::PyDict;

use super::{deps, matrix};

/// `Vector` or `Dyadic`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Family {
    Vector,
    Dyadic,
}

impl Family {
    /// The family of an instance of `BasisDependent`.
    pub fn of(e: &Expr) -> Option<Family> {
        if !e.info().area {
            None
        } else if e.is_a(Tag::Vector) {
            Some(Family::Vector)
        } else if e.is_a(Tag::Dyadic) {
            Some(Family::Dyadic)
        } else {
            None
        }
    }

    /// `isinstance(e, self._expr_type)`.
    pub fn has(self, e: &Expr) -> bool {
        Family::of(e) == Some(self)
    }

    fn pick(self, vector: C, dyadic: C) -> C {
        match self {
            Family::Vector => vector,
            Family::Dyadic => dyadic,
        }
    }

    fn add_cls(self) -> C {
        self.pick(C::VectorAdd, C::DyadicAdd)
    }

    fn mul_cls(self) -> C {
        self.pick(C::VectorMul, C::DyadicMul)
    }

    fn zero_cls(self) -> C {
        self.pick(C::VectorZero, C::DyadicZero)
    }

    fn base_cls(self) -> C {
        self.pick(C::BaseVector, C::BaseDyadic)
    }

    /// `Vector.zero` or `Dyadic.zero`.
    pub fn zero(self) -> Expr {
        Expr::make(self.zero_cls(), Data::None, vec![])
    }
}

/// `isinstance(e, BasisDependentZero)`.
pub fn is_zero(e: &Expr) -> bool {
    matches!(e.cls(), C::VectorZero | C::DyadicZero)
}

/// A node whose `_assumptions` are `StdFactKB({'commutative': True})`;
/// `slot` is the `is_commutative` attribute of an `AssocOp`.
pub(crate) fn node(
    cls: C,
    args: Vec<Expr>,
    attrs: Vec<(&'static str, AttrValue)>,
    slot: Option<Option<bool>>,
) -> Expr {
    let kb = Kb::deduced(&[(Fact::Commutative, Some(true))]);
    Expr::make_full(cls, Data::Attrs(Arc::new(Attrs(attrs))), args, kb, slot)
}

/// `obj._assumptions = StdFactKB({'commutative': True})` on the base
/// instance `obj` that a constructor gives back.
fn mark_commutative(e: &Expr) -> Expr {
    match e.cls() {
        C::BaseDyadic => {
            let kb = Kb::deduced(&[(Fact::Commutative, Some(true))]);
            Expr::make_with_kb(C::BaseDyadic, Data::None, e.args().to_vec(), kb)
        }
        _ => e.clone(),
    }
}

fn no_attribute(e: &Expr, name: &str) -> ! {
    raise(
        ErrorKind::AttributeError,
        format!("'{}' object has no attribute '{name}'", e.class_name()),
    )
}

/// `Cross`, `Dot`, `Curl`, `Gradient`: factors that are kept apart from the
/// measure number.
fn extra_factor(e: &Expr) -> bool {
    matches!(e.cls(), C::Cross | C::Dot | C::Curl | C::Gradient)
}

fn is_base(e: &Expr) -> bool {
    matches!(e.cls(), C::BaseVector | C::BaseDyadic)
}

/// `e._base_instance` of a base vector (or dyadic) or a multiple of one.
pub fn base_instance(e: &Expr) -> Expr {
    if is_base(e) {
        return e.clone();
    }
    match e.cls() {
        C::VectorMul | C::DyadicMul => e.args().iter().find(|a| is_base(a)).cloned(),
        _ => None,
    }
    .unwrap_or_else(|| no_attribute(e, "_base_instance"))
}

/// `e._measure_number` of a base vector (or dyadic) or a multiple of one.
pub fn measure_number(e: &Expr) -> Expr {
    if is_base(e) {
        return s::one();
    }
    if !matches!(e.cls(), C::VectorMul | C::DyadicMul) {
        no_attribute(e, "_measure_number");
    }
    if let Some(AttrValue::Expr(m)) = e.attr("_measure_number") {
        return m.clone();
    }
    // the constructor, given the args
    let factors = e.args().iter().filter(|a| !is_base(a) && !extra_factor(a));
    factors.fold(s::one(), |m, a| ops::mul(&m, a))
}

/// `e.components`.
pub fn components(e: &Expr) -> PyDict<Expr, Expr> {
    match e.cls() {
        C::VectorZero | C::DyadicZero => PyDict::new(),
        C::BaseVector | C::BaseDyadic => [(e.clone(), s::one())].into_iter().collect(),
        C::VectorMul | C::DyadicMul => [(base_instance(e), measure_number(e))]
            .into_iter()
            .collect(),
        C::VectorAdd | C::DyadicAdd => match e.attr("_components") {
            Some(AttrValue::Dict(items)) => items
                .iter()
                .map(|(k, v)| match (k, v) {
                    (AttrValue::Expr(k), AttrValue::Expr(v)) => (k.clone(), v.clone()),
                    _ => unreachable!("set by `add`"),
                })
                .collect(),
            _ => sum_components(Family::of(e).expect("a sum"), e.args().to_vec()),
        },
        _ => no_attribute(
            e,
            if Family::of(e).is_some() {
                "_components"
            } else {
                "components"
            },
        ),
    }
}

/// `e._sys`: the system of the first component.
pub fn sys(e: &Expr) -> Expr {
    match e.cls() {
        C::BaseVector => e.arg(1).clone(),
        C::BaseDyadic => sys(e.arg(0)),
        C::VectorMul | C::DyadicMul => sys(&base_instance(e)),
        C::VectorAdd | C::DyadicAdd => {
            let first = components(e).keys().next().cloned();
            sys(&first.expect("a sum has components"))
        }
        _ => no_attribute(e, "_sys"),
    }
}

/// What `AssocOp.__new__` makes.
enum New {
    /// A node of `cls` with these args and this `is_commutative`.
    Node(Vec<Expr>, Option<bool>),
    /// One of the args, or a number.
    Other(Expr),
}

/// `AssocOp.__new__(cls, *args, evaluate=evaluate)` for a subclass of `Mul`
/// (`mul`) or `Add`.
fn assoc_new(mul: bool, args: Vec<Expr>, evaluate: bool) -> New {
    let one_or = |mut args: Vec<Expr>, c: Option<bool>| match args.len() {
        0 => New::Other(if mul { s::one() } else { s::zero() }),
        1 => New::Other(args.pop().expect("one arg")),
        _ => New::Node(args, c),
    };
    if !evaluate {
        let c = crate::assume::fuzzy_and(args.iter().map(Expr::is_commutative));
        return one_or(args, c);
    }
    let identity = if mul { C::One } else { C::Zero };
    let args: Vec<Expr> = args.into_iter().filter(|a| !a.is_cls(identity)).collect();
    if args.len() < 2 {
        return one_or(args, None);
    }
    let (mut c_part, nc_part) = if mul {
        crate::mul::flatten_factors(args)
    } else {
        crate::add::flatten(args)
    };
    let c = nc_part.is_empty();
    c_part.extend(nc_part);
    one_or(c_part, Some(c))
}

/// `VectorMul(*args)` or `DyadicMul(*args)`.
pub fn mul(f: Family, args: Vec<Expr>) -> Expr {
    mul_with(f, args, crate::ctx::evaluate())
}

/// `VectorMul(*args, evaluate=evaluate)`: `BasisDependentMul._new`.
pub fn mul_with(f: Family, args: Vec<Expr>, evaluate: bool) -> Expr {
    let mut count = 0;
    let mut measure_number_ = s::one();
    let mut zeroflag = false;
    let mut extra_args = Vec::new();
    let mut expr = None;
    // Determine the component and check arguments
    // Also keep a count to ensure two vectors aren't
    // being multiplied
    for arg in &args {
        if arg.is_cls(f.zero_cls()) {
            count += 1;
            zeroflag = true;
        } else if !matrix::is_matrix(arg) && py_eq(arg, &s::zero()) {
            zeroflag = true;
        } else if arg.is_cls(f.base_cls()) || arg.is_cls(f.mul_cls()) {
            count += 1;
            expr = Some(base_instance(arg));
            measure_number_ = ops::mul(&measure_number_, &measure_number(arg));
        } else if arg.is_cls(f.add_cls()) {
            count += 1;
            expr = Some(arg.clone());
        } else if extra_factor(arg) {
            extra_args.push(arg.clone());
        } else if matrix::is_matrix(arg) || !arg.is_a(Tag::Expr) {
            not_ported(format!("{:?}Mul with a {}", f, arg.class_name()));
        } else {
            measure_number_ = ops::mul(&measure_number_, arg);
        }
    }
    // Make sure incompatible types weren't multiplied
    if count > 1 {
        raise(ErrorKind::ValueError, "Invalid multiplication");
    } else if count == 0 {
        return crate::mul::mul_with(args, evaluate);
    }
    // Handle zero vector case
    if zeroflag {
        return f.zero();
    }
    let expr = expr.expect("counted");

    // If one of the args was a VectorAdd, return an
    // appropriate VectorAdd instance
    if expr.is_cls(f.add_cls()) {
        let newargs = expr
            .args()
            .iter()
            .map(|x| mul(f, vec![measure_number_.clone(), x.clone()]))
            .collect();
        return add(f, newargs);
    }

    let mut new = vec![measure_number_.clone(), expr.clone()];
    new.extend(extra_args);
    match assoc_new(true, new, evaluate) {
        New::Node(args, c) => {
            let attrs = vec![("_measure_number", AttrValue::Expr(measure_number_))];
            node(f.mul_cls(), args, attrs, Some(c))
        }
        // (`obj._base_instance = ...` on the base itself changes nothing)
        New::Other(e) if is_base(&e) => mark_commutative(&e),
        New::Other(e) if e.is_Number() || e.is_cls(C::ComplexInfinity) => {
            no_attribute(&e, "_base_instance")
        }
        New::Other(e) => not_ported(format!("{f:?}Mul that is a {}", e.class_name())),
    }
}

/// The components of the args, added up: the first part of
/// `BasisDependentAdd.__new__`.
fn sum_components(f: Family, args: Vec<Expr>) -> PyDict<Expr, Expr> {
    let mut sums: PyDict<Expr, Expr> = PyDict::new();
    // Check each arg and simultaneously learn the components
    for mut arg in args {
        if !f.has(&arg) {
            if arg.is_Mul() {
                arg = mul(f, arg.args().to_vec());
            } else if arg.is_Add() {
                arg = add(f, arg.args().to_vec());
            } else {
                raise(
                    ErrorKind::TypeError,
                    format!("{} cannot be interpreted correctly", arg.class_name()),
                );
            }
        }
        // If argument is zero, ignore
        if arg.is_cls(f.zero_cls()) {
            continue;
        }
        // Else, update components accordingly
        for (x, v) in components(&arg).iter() {
            let sum = match sums.get(x) {
                Some(sum) => ops::add(sum, v),
                None => ops::reflected::add(&s::zero(), v),
            };
            sums.insert(x.clone(), sum);
        }
    }
    sums.iter()
        .filter(|(_, v)| !py_eq(v, &s::zero()))
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect()
}

/// `VectorAdd(*args)` or `DyadicAdd(*args)`.
pub fn add(f: Family, args: Vec<Expr>) -> Expr {
    add_with(f, args, crate::ctx::evaluate())
}

/// `VectorAdd(*args, evaluate=evaluate)`: `BasisDependentAdd.__new__`.
pub fn add_with(f: Family, args: Vec<Expr>, evaluate: bool) -> Expr {
    let sums = sum_components(f, args);
    // Handle case of zero vector
    if sums.is_empty() {
        return f.zero();
    }
    // Build object
    let newargs = sums.iter().map(|(x, v)| ops::mul(x, v)).collect();
    match assoc_new(false, newargs, evaluate) {
        New::Node(args, c) => {
            let items = sums
                .iter()
                .map(|(k, v)| {
                    // (`x * 1` is x itself, now commutative)
                    let k = if v.is_cls(C::One) {
                        mark_commutative(k)
                    } else {
                        k.clone()
                    };
                    (AttrValue::Expr(k), AttrValue::Expr(v.clone()))
                })
                .collect();
            let attrs = vec![("_components", AttrValue::Dict(items))];
            node(f.add_cls(), args, attrs, Some(c))
        }
        New::Other(e) if e.is_cls(f.mul_cls()) => mul(f, e.args().to_vec()),
        New::Other(e) if is_base(&e) => mark_commutative(&e),
        New::Other(e) => not_ported(format!("{f:?}Add that is a {}", e.class_name())),
    }
}

// ---------------------------------------------------------------------------
// operators

/// `e._op_priority`, times ten.
fn op_priority(e: &Expr) -> i32 {
    match e.cls() {
        C::DyadicZero => 131,
        C::VectorZero => 121,
        C::AccumulationBounds => 110,
        _ => match Family::of(e) {
            Some(Family::Dyadic) => 130,
            Some(Family::Vector) => 120,
            None => 100,
        },
    }
}

/// `a <op> b` when one of the two is a vector or a dyadic; `None` if none
/// is, or if the operator is `Expr`'s.
pub(crate) fn binary(op: &str, a: &Expr, b: &Expr) -> Option<Expr> {
    if !(a.info().area || b.info().area) {
        return None;
    }
    let (fa, fb) = (Family::of(a), Family::of(b));
    if fa.is_none() && fb.is_none() || !(a.is_a(Tag::Expr) && b.is_a(Tag::Expr)) {
        return None;
    }
    if matrix::is_matrix(a) || matrix::is_matrix(b) {
        not_ported(format!("{op} of a matrix and a vector"));
    }
    // @call_highest_priority: `b.__r<op>__(a)`
    let reflected = op_priority(b) > op_priority(a);
    let f = if reflected { fb } else { fa }.expect("the higher priority");
    let (this, other) = if reflected { (b, a) } else { (a, b) };
    let zero = |what: &str| {
        if !is_zero(this) {
            return false;
        }
        if !f.has(other) {
            raise(
                ErrorKind::TypeError,
                format!("Invalid argument types for {what}"),
            );
        }
        true
    };
    Some(match op {
        "add" if zero("addition") => other.clone(),
        "add" => add(f, vec![a.clone(), b.clone()]),
        "sub" if zero("subtraction") => {
            if reflected {
                a.clone()
            } else {
                ops::neg(b)
            }
        }
        "sub" => add(f, vec![a.clone(), ops::neg(b)]),
        "mul" => mul(f, vec![a.clone(), b.clone()]),
        "truediv" if reflected && rsympy_num::fixes::on() => {
            raise(ErrorKind::TypeError, "Cannot divide by a vector")
        }
        "truediv" if reflected => {
            not_ported("the TypeError object that dividing by a vector returns")
        }
        "truediv" => div_helper(f, a, b),
        "mod" | "floordiv" => not_ported(format!("{op} of a {}", this.class_name())),
        _ => return None,
    })
}

/// `one._div_helper(other)`, `one` of the family `f`.
fn div_helper(f: Family, one: &Expr, other: &Expr) -> Expr {
    if f.has(other) {
        raise(
            ErrorKind::TypeError,
            format!("Cannot divide two {f:?}s").to_lowercase(),
        );
    }
    if f == Family::Vector && py_eq(other, &s::zero()) {
        raise(ErrorKind::ValueError, "Cannot divide a vector by zero");
    }
    let inverse = crate::power::pow(other, &s::negative_one());
    mul(f, vec![one.clone(), inverse])
}

/// `-e`, for a vector or a dyadic.
pub(crate) fn neg(e: &Expr) -> Option<Expr> {
    let f = Family::of(e)?;
    if is_zero(e) {
        return Some(e.clone());
    }
    Some(mul(f, vec![s::negative_one(), e.clone()]))
}

// ---------------------------------------------------------------------------
// methods

/// `self._add_func(*[g(v) * k for k, v in self.components.items()])`.
pub fn map_components(e: &Expr, g: impl Fn(&Expr) -> Expr) -> Expr {
    let f = Family::of(e).expect("a BasisDependent");
    let terms = components(e)
        .iter()
        .map(|(k, v)| ops::mul(&g(v), k))
        .collect();
    add(f, terms)
}

/// `BasisDependent.evalf(n, ...)`.
pub fn evalf(e: &Expr, n: i64, options: &crate::evalf::EvalfOptions) -> Expr {
    let mut vec = Family::of(e).expect("a BasisDependent").zero();
    for (k, v) in components(e).iter() {
        vec = ops::add(&vec, &ops::mul(&crate::evalf::evalf_with(v, n, options), k));
    }
    vec
}

/// `BasisDependent.simplify()`.
pub fn simplify(e: &Expr) -> Expr {
    map_components(e, deps::simplify)
}

/// `BasisDependent.simplify(**kwargs)`.
pub fn simplify_with(e: &Expr, options: &crate::simplify::SimplifyOptions) -> Expr {
    map_components(e, |v| crate::simplify::simplify_with(v, options))
}

/// `BasisDependent.trigsimp()`.
pub fn trigsimp(e: &Expr) -> Expr {
    map_components(e, deps::trigsimp)
}

/// `BasisDependent.factor()`.
pub fn factor(e: &Expr) -> Expr {
    map_components(e, deps::factor)
}

/// `BasisDependent._eval_Integral(*symbols)`: `Integral(e, *symbols)`.
pub fn eval_integral(e: &Expr, symbols: &[crate::concrete::Limit]) -> Expr {
    map_components(e, |v| crate::concrete::new(C::Integral, v, symbols))
}

/// `BasisDependent.as_coeff_add()`: the coefficient is the int 0.
pub fn as_coeff_add(e: &Expr) -> (Expr, Vec<Expr>) {
    let terms = components(e).iter().map(|(x, v)| ops::mul(x, v)).collect();
    (s::zero(), terms)
}

/// `BasisDependent.diff(*args)`.
pub fn diff(e: &Expr, args: &[Expr], options: crate::derivative::Options) -> Expr {
    if args.iter().any(|x| Family::of(x).is_some()) {
        raise(ErrorKind::TypeError, "Invalid arg for differentiation");
    }
    map_components(e, |v| crate::derivative::diff_function(v, args, options))
}

/// `BasisDependent.doit(**hints)`; `Cross.doit(**hints)`.
pub fn doit(e: &Expr, hints: &Hints) -> Expr {
    if e.is_cls(C::Cross) {
        return super::vector::cross_of(e.arg(0), e.arg(1));
    }
    map_components(e, |v| v.doit(hints))
}
