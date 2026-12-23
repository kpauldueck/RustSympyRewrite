//! `sympy.algebras.quaternion`: the `Quaternion` class.
//!
//! A quaternion is a node with the args `(a, b, c, d)`. The `real_field` and
//! `norm` it was made with are instance attributes that no comparison sees;
//! they are the node's [`QuaternionData`]. SymPy's `set_norm` changes an
//! object in place, which an immutable node cannot do: [`with_norm`] makes a
//! new one instead.

use std::hash::{Hash, Hasher};
use std::sync::Arc;

use rsympy_num::Int;

use crate::assume::{fuzzy_not, fuzzy_or};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::{Data, Expr};
use crate::functions::{call, im, log, re, sign, sqrt};
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::ops::{self, add, div, mul, neg, sub};
use crate::relational::is_eq;

/// `Quaternion._real_field` and `Quaternion._norm`. They are not part of
/// `_hashable_content`, so any two are equal here.
#[derive(Clone, Debug)]
pub struct QuaternionData {
    pub real_field: bool,
    pub norm: Option<Expr>,
}

impl PartialEq for QuaternionData {
    fn eq(&self, _: &QuaternionData) -> bool {
        true
    }
}

impl Eq for QuaternionData {}

impl Hash for QuaternionData {
    fn hash<H: Hasher>(&self, _: &mut H) {}
}

fn is_quaternion(e: &Expr) -> bool {
    e.is_cls(C::Quaternion)
}

fn data(q: &Expr) -> &QuaternionData {
    match q.data() {
        Data::Quaternion(d) => d,
        _ => unreachable!("a Quaternion has its attributes"),
    }
}

/// `q.real_field`.
pub fn real_field(q: &Expr) -> bool {
    data(q).real_field
}

/// `q._norm`.
pub fn fixed_norm(q: &Expr) -> Option<&Expr> {
    data(q).norm.as_ref()
}

fn parts(q: &Expr) -> (&Expr, &Expr, &Expr, &Expr) {
    (q.arg(0), q.arg(1), q.arg(2), q.arg(3))
}

fn value_error(msg: &str) -> ! {
    raise(ErrorKind::ValueError, msg)
}

fn two() -> Expr {
    Expr::integer(2)
}

fn sq(e: &Expr) -> Expr {
    e.powi(2)
}

/// `a + b + ...`, from the left.
fn sum(terms: &[&Expr]) -> Expr {
    let mut it = terms.iter();
    let first = (*it.next().expect("a term")).clone();
    it.fold(first, |x, y| add(&x, y))
}

/// `_check_norm(elements, norm)`.
fn check_norm(elements: &[Expr], norm: Option<&Expr>) {
    let Some(norm) = norm else { return };
    if !norm.is_number() {
        return;
    }
    if norm.is_positive() == Some(false) {
        value_error("Input norm must be positive.");
    }
    let numerical = elements
        .iter()
        .all(|i| i.is_number() && i.is_real() == Some(true));
    if numerical {
        let squares = elements
            .iter()
            .fold(s::zero(), |acc, i| add(&acc, &sq(i)));
        if is_eq(&sq(norm), &squares) == Some(false) {
            value_error("Incompatible value for norm.");
        }
    }
}

/// The node itself, as `Expr.__new__` and the two attributes make it.
fn node(args: Vec<Expr>, real_field: bool, norm: Option<Expr>) -> Expr {
    let d = QuaternionData { real_field, norm };
    Expr::make(C::Quaternion, Data::Quaternion(Arc::new(d)), args)
}

/// A node with these args and no checks, for encoded expressions.
pub(crate) fn raw(args: Vec<Expr>) -> Expr {
    node(args, true, None)
}

/// `Quaternion(a, b, c, d, real_field, norm)`, with sympified arguments.
pub fn new(args: [Expr; 4], real_field: bool, norm: Option<Expr>) -> Expr {
    if args.iter().any(|i| i.is_commutative() == Some(false)) {
        value_error("arguments have to be commutative");
    }
    check_norm(&args, norm.as_ref());
    node(args.to_vec(), real_field, norm)
}

/// `Quaternion(a, b, c, d)`.
pub fn quaternion(a: Expr, b: Expr, c: Expr, d: Expr) -> Expr {
    new([a, b, c, d], true, None)
}

/// `Quaternion(*args)`: the arguments left out are 0. The fifth and sixth,
/// `real_field` and `norm`, come from no node.
pub(crate) fn from_args(args: Vec<Expr>) -> Expr {
    if args.len() > 4 {
        not_ported("Quaternion(*args) of more than four expressions");
    }
    let mut it = args.into_iter();
    new(
        std::array::from_fn(|_| it.next().unwrap_or_else(s::zero)),
        true,
        None,
    )
}

/// `q` with the norm that `q.set_norm(norm)` would give it.
pub fn with_norm(q: &Expr, norm: Option<Expr>) -> Expr {
    check_norm(q.args(), norm.as_ref());
    node(q.args().to_vec(), real_field(q), norm)
}

/// `trigsimp(e)` for the sums and quotients made here.
fn trigsimp(e: &Expr) -> Expr {
    // futrig's rules, and the hyperbolic ones, leave alone whatever has none
    // of these functions in it.
    let trig = |e: &Expr| {
        e.is_a(Tag::TrigonometricFunction) || e.is_a(Tag::HyperbolicFunction)
    };
    if crate::traversal::preorder_traversal(e, crate::traversal::Keys::None).any(|x| trig(&x)) {
        not_ported("sympy.simplify.trigsimp.trigsimp");
    }
    e.clone()
}

/// `type(q1)` is `Quaternion` where the caller needs one.
fn check_quaternion(q: &Expr, method: &str) {
    if !is_quaternion(q) {
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute '{method}'", q.class_name()),
        );
    }
}

// ---------------------------------------------------------------------------
// matrices

/// The rows of a matrix.
pub type Rows = Vec<Vec<Expr>>;

/// The rows of `q.product_matrix_left`.
pub fn product_matrix_left(q: &Expr) -> Rows {
    let (a, b, c, d) = parts(q);
    let p = Expr::clone;
    vec![
        vec![p(a), neg(b), neg(c), neg(d)],
        vec![p(b), p(a), neg(d), p(c)],
        vec![p(c), p(d), p(a), neg(b)],
        vec![p(d), neg(c), p(b), p(a)],
    ]
}

/// The rows of `q.product_matrix_right`.
pub fn product_matrix_right(q: &Expr) -> Rows {
    let (a, b, c, d) = parts(q);
    let p = Expr::clone;
    vec![
        vec![p(a), neg(b), neg(c), neg(d)],
        vec![p(b), p(a), p(d), neg(c)],
        vec![p(c), neg(d), p(a), p(b)],
        vec![p(d), p(c), neg(b), p(a)],
    ]
}

/// `Quaternion.from_Matrix(elements)`, for the elements in their order.
pub fn from_matrix(elements: &[Expr]) -> Expr {
    let mut v = elements.to_vec();
    match v.len() {
        3 => v.insert(0, s::zero()),
        4 => {}
        n => value_error(&format!(
            "Input elements must have length 3 or 4, got {n} elements"
        )),
    }
    from_args(v)
}

/// `Matrix.det()` of a 3x3 matrix.
pub(crate) fn det3(m: &[Vec<Expr>]) -> Expr {
    let p = |a: (usize, usize), b: (usize, usize), c: (usize, usize)| {
        mul(&mul(&m[a.0][a.1], &m[b.0][b.1]), &m[c.0][c.1])
    };
    let t = add(&p((0, 0), (1, 1), (2, 2)), &p((0, 1), (1, 2), (2, 0)));
    let t = add(&t, &p((0, 2), (1, 0), (2, 1)));
    let t = sub(&t, &p((0, 2), (1, 1), (2, 0)));
    let t = sub(&t, &p((0, 0), (1, 2), (2, 1)));
    sub(&t, &p((0, 1), (1, 0), (2, 2)))
}

/// `Quaternion.from_rotation_matrix(M)`, for the rows of a 3x3 `M`.
pub fn from_rotation_matrix(m: &[Vec<Expr>]) -> Expr {
    let abs_q = ops::pow(&det3(m), &Expr::rational(1, 3));
    let half = |e: Expr| div(&sqrt(&e), &two());
    let (x, y, z) = (&m[0][0], &m[1][1], &m[2][2]);
    let a = half(add(&add(&add(&abs_q, x), y), z));
    let b = half(sub(&sub(&add(&abs_q, x), y), z));
    let c = half(sub(&add(&sub(&abs_q, x), y), z));
    let d = half(add(&sub(&sub(&abs_q, x), y), z));
    let b = mul(&b, &sign(&sub(&m[2][1], &m[1][2])));
    let c = mul(&c, &sign(&sub(&m[0][2], &m[2][0])));
    let d = mul(&d, &sign(&sub(&m[1][0], &m[0][1])));
    quaternion(a, b, c, d)
}

/// The rows of `q.to_rotation_matrix(v, homogeneous)`.
pub fn to_rotation_matrix(q: &Expr, v: Option<&[Expr; 3]>, homogeneous: bool) -> Rows {
    let (a, b, c, d) = parts(q);
    let st = norm(q).powi(-2);
    let s2 = || mul(&two(), &st);
    let (a2, b2, c2, d2) = (sq(a), sq(b), sq(c), sq(d));
    let (m00, m11, m22);
    if homogeneous {
        m00 = mul(&st, &sub(&sub(&add(&a2, &b2), &c2), &d2));
        m11 = mul(&st, &sub(&add(&sub(&a2, &b2), &c2), &d2));
        m22 = mul(&st, &add(&sub(&sub(&a2, &b2), &c2), &d2));
    } else {
        // 1 - 2*s*(...), with the int 1 on the left
        let f = |x: &Expr, y: &Expr| ops::reflected::sub(&s::one(), &mul(&s2(), &add(x, y)));
        m00 = f(&c2, &d2);
        m11 = f(&b2, &d2);
        m22 = f(&b2, &c2);
    }
    let minus = |x: &Expr, y: &Expr, z: &Expr, w: &Expr| mul(&s2(), &sub(&mul(x, y), &mul(z, w)));
    let plus = |x: &Expr, y: &Expr, z: &Expr, w: &Expr| mul(&s2(), &add(&mul(x, y), &mul(z, w)));
    let m01 = minus(b, c, d, a);
    let m02 = plus(b, d, c, a);
    let m10 = plus(b, c, d, a);
    let m12 = minus(c, d, b, a);
    let m20 = minus(b, d, c, a);
    let m21 = plus(c, d, b, a);
    let Some([x, y, z]) = v else {
        return vec![
            vec![m00, m01, m02],
            vec![m10, m11, m12],
            vec![m20, m21, m22],
        ];
    };
    let last = |p: &Expr, row: [&Expr; 3]| {
        sub(
            &sub(&sub(p, &mul(x, row[0])), &mul(y, row[1])),
            &mul(z, row[2]),
        )
    };
    let m03 = last(x, [&m00, &m01, &m02]);
    let m13 = last(y, [&m10, &m11, &m12]);
    let m23 = last(z, [&m20, &m21, &m22]);
    vec![
        vec![m00, m01, m02, m03],
        vec![m10, m11, m12, m13],
        vec![m20, m21, m22, m23],
        vec![s::zero(), s::zero(), s::zero(), s::one()],
    ]
}

// ---------------------------------------------------------------------------
// angles

/// `_is_extrinsic(seq)`, with the three axes as numbers from 0 to 2.
fn is_extrinsic(seq: &str) -> (bool, [usize; 3]) {
    let n = seq.chars().count();
    if n != 3 {
        value_error(&format!("Expected 3 axes, got `{seq}`."));
    }
    let cased = |up: fn(char) -> bool, other: fn(char) -> bool| {
        seq.chars().any(up) && !seq.chars().any(other)
    };
    let intrinsic = cased(char::is_uppercase, char::is_lowercase);
    let extrinsic = cased(char::is_lowercase, char::is_uppercase);
    if !(intrinsic || extrinsic) {
        value_error("seq must either be fully uppercase or fully lowercase");
    }
    let axes: Vec<char> = seq.to_lowercase().chars().collect();
    if axes.len() != 3 {
        value_error("too many values to unpack");
    }
    if axes[0] == axes[1] || axes[1] == axes[2] {
        value_error("Consecutive axes must be different");
    }
    let index = |c: char| {
        "xyz".find(c).unwrap_or_else(|| {
            value_error("Expected axes from `seq` to be from ['x', 'y', 'z'] or ['X', 'Y', 'Z']")
        })
    };
    (extrinsic, [index(axes[0]), index(axes[1]), index(axes[2])])
}

/// `Quaternion.from_euler(angles, seq)`.
pub fn from_euler(angles: &[Expr], seq: &str) -> Expr {
    if angles.len() != 3 {
        value_error("3 angles must be given.");
    }
    let (extrinsic, axes) = is_extrinsic(seq);
    let q: Vec<Expr> = (0..3)
        .map(|n| {
            // elementary basis vectors
            let e = std::array::from_fn(|i| if i == axes[n] { s::one() } else { s::zero() });
            from_axis_angle(&e, &angles[n])
        })
        .collect();
    let product = if extrinsic {
        generic_mul(&generic_mul(&q[2], &q[1]), &q[0])
    } else {
        generic_mul(&generic_mul(&q[0], &q[1]), &q[2])
    };
    trigsimp(&product)
}

fn atan2(y: &Expr, x: &Expr) -> Expr {
    call(C::Atan2, vec![y.clone(), x.clone()])
}

/// `q.to_euler(seq, angle_addition, avoid_square_root)`.
pub fn to_euler(q: &Expr, seq: &str, angle_addition: bool, avoid_square_root: bool) -> [Expr; 3] {
    if is_zero_quaternion(q) == Some(true) {
        value_error("Cannot convert a quaternion with norm 0.");
    }
    let (extrinsic, axes) = is_extrinsic(seq);
    // index corresponding to elementary basis vectors
    let [mut i, j, mut k] = axes.map(|n| n as i64 + 1);
    if !extrinsic {
        std::mem::swap(&mut i, &mut k);
    }
    // check if sequence is symmetric
    let symmetric = i == k;
    if symmetric {
        k = 6 - i - j;
    }
    // parity of the permutation
    let sign = ((i - j) * (j - k) * (k - i)).div_euclid(2);
    let sign = Expr::integer(sign);
    // permutate elements
    let mut a = q.arg(0).clone();
    let mut b = q.arg(i as usize).clone();
    let mut c = q.arg(j as usize).clone();
    let mut d = mul(q.arg(k as usize), &sign);
    if !symmetric {
        (a, b, c, d) = (sub(&a, &c), add(&b, &d), add(&c, &a), sub(&d, &b));
    }
    let square = |x: &Expr| mul(x, x);
    let mut angles = [s::zero(), s::zero(), s::zero()];
    if avoid_square_root {
        let n2 = sq(&norm(q));
        if symmetric {
            let t = sub(
                &sub(&add(&square(&a), &square(&b)), &square(&c)),
                &square(&d),
            );
            angles[1] = call(C::Acos, vec![div(&t, &n2)]);
        } else {
            let n2 = mul(&two(), &n2);
            let t = sub(
                &sub(&add(&square(&c), &square(&d)), &square(&a)),
                &square(&b),
            );
            angles[1] = call(C::Asin, vec![div(&t, &n2)]);
        }
    } else {
        let y = sqrt(&add(&square(&c), &square(&d)));
        let x = sqrt(&add(&square(&a), &square(&b)));
        angles[1] = mul(&two(), &atan2(&y, &x));
        if !symmetric {
            angles[1] = sub(&angles[1], &div(&s::pi(), &two()));
        }
    }
    // Check for singularities in numerical cases
    let zero = |x: &Expr| is_eq(x, &s::zero()) == Some(true);
    let mut case = 0;
    if zero(&c) && zero(&d) {
        case = 1;
    }
    if zero(&a) && zero(&b) {
        case = 2;
    }
    if case == 0 {
        if angle_addition {
            angles[0] = add(&atan2(&b, &a), &atan2(&d, &c));
            angles[2] = sub(&atan2(&b, &a), &atan2(&d, &c));
        } else {
            let (bc, ad, ac, bd) = (mul(&b, &c), mul(&a, &d), mul(&a, &c), mul(&b, &d));
            angles[0] = atan2(&add(&bc, &ad), &sub(&ac, &bd));
            angles[2] = atan2(&sub(&bc, &ad), &add(&ac, &bd));
        }
    } else {
        // any degenerate case
        angles[2 * usize::from(!extrinsic)] = s::zero();
        let n = 2 * usize::from(extrinsic);
        if case == 1 {
            angles[n] = mul(&two(), &atan2(&b, &a));
        } else {
            angles[n] = mul(&two(), &atan2(&d, &c));
            let by = Expr::integer(if extrinsic { -1 } else { 1 });
            angles[n] = mul(&angles[n], &by);
        }
    }
    // for Tait-Bryan angles
    if !symmetric {
        angles[0] = mul(&angles[0], &sign);
    }
    if extrinsic {
        angles.reverse();
    }
    angles
}

/// `Quaternion.from_axis_angle(vector, angle)`.
pub fn from_axis_angle(vector: &[Expr; 3], angle: &Expr) -> Expr {
    let [x, y, z] = vector;
    let norm = sqrt(&sum(&[&sq(x), &sq(y), &sq(z)]));
    from_unit_axis_angle(&[div(x, &norm), div(y, &norm), div(z, &norm)], angle)
}

/// The rest of `from_axis_angle`, once the vector is divided by its norm.
pub(crate) fn from_unit_axis_angle(unit: &[Expr; 3], angle: &Expr) -> Expr {
    let half = mul(angle, &s::half());
    let sine = call(C::Sin, vec![half.clone()]);
    let a = call(C::Cos, vec![half]);
    let [b, c, d] = unit.each_ref().map(|x| mul(x, &sine));
    quaternion(a, b, c, d)
}

// ---------------------------------------------------------------------------
// arithmetic

/// `Quaternion.add(q1, other)`.
pub fn quaternion_add(q1: &Expr, q2: &Expr) -> Expr {
    let (a, b, c, d) = parts(q1);
    if is_quaternion(q2) {
        let (a2, b2, c2, d2) = parts(q2);
        return quaternion(add(a, a2), add(b, b2), add(c, c2), add(d, d2));
    }
    check_expr(q2);
    if real_field(q1) && q2.is_complex() == Some(true) {
        quaternion(add(&re(q2), a), add(&im(q2), b), c.clone(), d.clone())
    } else if q2.is_commutative() == Some(true) {
        quaternion(add(a, q2), b.clone(), c.clone(), d.clone())
    } else {
        value_error("Only commutative expressions can be added with a Quaternion.")
    }
}

/// The operators take anything `sympify` does and then ask for `is_complex`
/// and `is_commutative`, which not every class has.
fn check_expr(e: &Expr) {
    if !e.is_a(Tag::Expr) {
        not_ported(format!("a Quaternion with a {}", e.class_name()));
    }
}

/// `Quaternion._generic_mul(q1, q2)`.
pub fn generic_mul(q1: &Expr, q2: &Expr) -> Expr {
    // None is a Quaternion:
    if !is_quaternion(q1) && !is_quaternion(q2) {
        return mul(q1, q2);
    }
    let other = |e: &Expr, q: &Expr, left: bool| {
        check_expr(e);
        if real_field(q) && e.is_complex() == Some(true) {
            let e = quaternion(re(e), im(e), s::zero(), s::zero());
            if left {
                generic_mul(&e, q)
            } else {
                generic_mul(q, &e)
            }
        } else if e.is_commutative() == Some(true) {
            let (a, b, c, d) = parts(q);
            quaternion(mul(e, a), mul(e, b), mul(e, c), mul(e, d))
        } else {
            value_error("Only commutative expressions can be multiplied with a Quaternion.")
        }
    };
    if !is_quaternion(q1) {
        return other(q1, q2, true);
    }
    if !is_quaternion(q2) {
        return other(q2, q1, false);
    }
    // If any of the quaternions has a fixed norm, pre-compute norm
    let n = if fixed_norm(q1).is_none() && fixed_norm(q2).is_none() {
        None
    } else {
        Some(mul(&norm(q1), &norm(q2)))
    };
    let (a1, b1, c1, d1) = parts(q1);
    let (a2, b2, c2, d2) = parts(q2);
    let m = mul;
    let minus = |x: &Expr, y: &Expr| mul(&neg(x), y);
    let a = add(
        &sub(&sub(&minus(b1, b2), &m(c1, c2)), &m(d1, d2)),
        &m(a1, a2),
    );
    let b = add(
        &sub(&add(&m(b1, a2), &m(c1, d2)), &m(d1, c2)),
        &m(a1, b2),
    );
    let c = add(
        &add(&add(&minus(b1, d2), &m(c1, a2)), &m(d1, b2)),
        &m(a1, c2),
    );
    let d = add(
        &add(&sub(&m(b1, c2), &m(c1, b2)), &m(d1, a2)),
        &m(a1, d2),
    );
    new([a, b, c, d], true, n)
}

/// `Quaternion.__neg__`.
pub fn quaternion_neg(q: &Expr) -> Expr {
    let (a, b, c, d) = parts(q);
    quaternion(neg(a), neg(b), neg(c), neg(d))
}

/// `a <op> b` where at least one is a Quaternion: its operators, which win
/// over those of other `Expr`s (`_op_priority` is 11).
pub(crate) fn binary(op: &str, a: &Expr, b: &Expr) -> Option<Expr> {
    if !is_quaternion(a) && !is_quaternion(b) {
        return None;
    }
    if [a, b].iter().any(|e| e.is_cls(C::AccumulationBounds)) {
        not_ported("a Quaternion with an AccumBounds");
    }
    Some(match op {
        "add" if is_quaternion(a) => quaternion_add(a, b),
        "add" => quaternion_add(b, a),
        "sub" if is_quaternion(a) => quaternion_add(a, &mul(b, &s::negative_one())),
        // Expr.__rsub__: Add(other, -self)
        "sub" => crate::add::add(vec![a.clone(), quaternion_neg(b)]),
        "mul" => generic_mul(a, b),
        "truediv" => generic_mul(a, &ops::pow(b, &s::negative_one())),
        "pow" if is_quaternion(a) => pow_op(a, b),
        // Expr.__rpow__, Mod and floor
        "pow" | "mod" | "floordiv" => return None,
        _ => not_ported(format!("{op} with a Quaternion")),
    })
}

/// `as_int(p)`, `None` for its `ValueError`.
fn as_int(p: &Expr) -> Option<Int> {
    if let Some(i) = p.as_int() {
        return Some(i.clone());
    }
    // Expr.__index__
    if p.is_a(Tag::Expr) && p.is_integer() == Some(true) && p.free_symbols().is_empty() {
        not_ported("as_int of an expression that is an integer");
    }
    None
}

/// `q ** p` as Python runs it: a `TypeError` where `Quaternion.__pow__`
/// returns `NotImplemented`.
fn pow_op(q: &Expr, p: &Expr) -> Expr {
    pow(q, p).unwrap_or_else(|| {
        raise(
            ErrorKind::TypeError,
            format!(
                "unsupported operand type(s) for ** or pow(): 'Quaternion' and '{}'",
                p.class_name()
            ),
        )
    })
}

/// `q.pow(p)`; `None` for `NotImplemented`.
pub fn pow(q: &Expr, p: &Expr) -> Option<Expr> {
    let mut p = as_int(p)?;
    let mut q = q.clone();
    if p.is_negative() {
        q = inverse(&q);
        p = -p;
    }
    if p == Int::ONE {
        return Some(q);
    }
    if p.bit_length() > 32 {
        not_ported("a Quaternion to a huge power");
    }
    let mut p = p.as_u64().expect("32 bits");
    let mut res = quaternion(s::one(), s::zero(), s::zero(), s::zero());
    while p > 0 {
        if p & 1 == 1 {
            res = generic_mul(&res, &q);
        }
        q = generic_mul(&q, &q);
        p >>= 1;
    }
    Some(res)
}

/// `q._eval_conjugate()`.
pub fn conjugate(q: &Expr) -> Expr {
    let (a, b, c, d) = parts(q);
    let args = [a.clone(), neg(b), neg(c), neg(d)];
    new(args, true, fixed_norm(q).cloned())
}

/// `q.norm()`.
pub fn norm(q: &Expr) -> Expr {
    if let Some(n) = fixed_norm(q) {
        return n.clone();
    }
    let (a, b, c, d) = parts(q);
    sqrt(&trigsimp(&sum(&[&sq(a), &sq(b), &sq(c), &sq(d)])))
}

/// `q.normalize()`.
pub fn normalize(q: &Expr) -> Expr {
    generic_mul(q, &div(&s::one(), &norm(q)))
}

/// `q.inverse()`.
pub fn inverse(q: &Expr) -> Expr {
    let n = norm(q);
    if !n.truthy() {
        value_error("Cannot compute inverse for a quaternion with zero norm");
    }
    generic_mul(&conjugate(q), &div(&s::one(), &sq(&n)))
}

/// `sqrt(q.b**2 + q.c**2 + q.d**2)`.
fn vector_norm(q: &Expr) -> Expr {
    let (_, b, c, d) = parts(q);
    sqrt(&sum(&[&sq(b), &sq(c), &sq(d)]))
}

/// `q.exp()`.
pub fn exp(q: &Expr) -> Expr {
    let (a, b, c, d) = parts(q);
    let vector_norm = vector_norm(q);
    let e = || crate::functions::exp(a);
    let sine = call(C::Sin, vec![vector_norm.clone()]);
    let part = |x: &Expr| div(&mul(&mul(&e(), &sine), x), &vector_norm);
    let real = mul(&e(), &call(C::Cos, vec![vector_norm.clone()]));
    quaternion(real, part(b), part(c), part(d))
}

/// `q.log()`.
pub fn quaternion_log(q: &Expr) -> Expr {
    let (a, b, c, d) = parts(q);
    let vector_norm = vector_norm(q);
    let q_norm = norm(q);
    let real = log(&q_norm);
    let angle = call(C::Acos, vec![div(a, &q_norm)]);
    let part = |x: &Expr| div(&mul(x, &angle), &vector_norm);
    quaternion(real, part(b), part(c), part(d))
}

/// `q._eval_subs(old, new)`.
pub(crate) fn eval_subs(q: &Expr, old: &Expr, new_: &Expr) -> Expr {
    let subs = |e: &Expr| {
        crate::basic::subs(
            e,
            crate::basic::SubsArgs::Pair(old.clone(), new_.clone()),
            false,
        )
    };
    let elements: [Expr; 4] = std::array::from_fn(|i| subs(q.arg(i)));
    new(elements, true, fixed_norm(q).map(subs))
}

/// `q._eval_evalf(prec)`.
pub(crate) fn eval_evalf(q: &Expr, prec: i64) -> Expr {
    let nprec = rsympy_mpf::prec_to_dps(prec);
    from_args(
        q.args()
            .iter()
            .map(|a| crate::evalf::evalf(a, nprec))
            .collect(),
    )
}

/// `q.diff(*symbols)`: the derivatives of the parts.
pub(crate) fn diff(q: &Expr, f: &dyn Fn(&Expr) -> Expr) -> Expr {
    from_args(q.args().iter().map(f).collect())
}

/// `q.pow_cos_sin(p)`.
pub fn pow_cos_sin(q: &Expr, p: &Expr) -> Expr {
    let (v, angle) = to_axis_angle(q);
    let q2 = from_axis_angle(&v, &mul(p, &angle));
    generic_mul(&q2, &ops::pow(&norm(q), p))
}

/// How `rotate_point` is told the rotation: `(vector, angle)` or a
/// quaternion.
pub enum Rotation<'a> {
    AxisAngle(&'a [Expr; 3], &'a Expr),
    Quaternion(&'a Expr),
}

/// `Quaternion.rotate_point(pin, r)`.
pub fn rotate_point(pin: &[Expr; 3], r: Rotation) -> [Expr; 3] {
    let q = match r {
        Rotation::AxisAngle(v, angle) => from_axis_angle(v, angle),
        Rotation::Quaternion(r) => {
            check_quaternion(r, "normalize");
            normalize(r)
        }
    };
    rotate_point_by(pin, &q)
}

/// The rest of `rotate_point`, once the rotation is a quaternion.
pub(crate) fn rotate_point_by(pin: &[Expr; 3], q: &Expr) -> [Expr; 3] {
    let [x, y, z] = pin.clone();
    let pout = generic_mul(
        &generic_mul(q, &quaternion(s::zero(), x, y, z)),
        &conjugate(q),
    );
    std::array::from_fn(|i| pout.arg(i + 1).clone())
}

/// `q.to_axis_angle()`: the vector and the angle.
pub fn to_axis_angle(q: &Expr) -> ([Expr; 3], Expr) {
    let mut q = q.clone();
    if q.arg(0).is_negative() == Some(true) {
        q = generic_mul(&q, &s::negative_one());
    }
    let q = normalize(&q);
    let (a, b, c, d) = parts(&q);
    let angle = trigsimp(&mul(&two(), &call(C::Acos, vec![a.clone()])));
    // Since quaternion is normalised, q.a is less than 1.
    let st = sqrt(&ops::reflected::sub(&s::one(), &mul(a, a)));
    let v = [b, c, d].map(|x| trigsimp(&div(x, &st)));
    (v, angle)
}

// ---------------------------------------------------------------------------
// geometry

/// `q.vector_part()`.
pub fn vector_part(q: &Expr) -> Expr {
    let (_, b, c, d) = parts(q);
    quaternion(s::zero(), b.clone(), c.clone(), d.clone())
}

/// `q.axis()`.
pub fn axis(q: &Expr) -> Expr {
    vector_part(&normalize(&vector_part(q)))
}

/// `q.is_pure()`.
pub fn is_pure(q: &Expr) -> Option<bool> {
    q.arg(0).is_zero()
}

/// `q.is_zero_quaternion()`.
pub fn is_zero_quaternion(q: &Expr) -> Option<bool> {
    norm(q).is_zero()
}

/// `q.angle()`.
pub fn angle(q: &Expr) -> Expr {
    mul(&two(), &atan2(&norm(&vector_part(q)), q.arg(0)))
}

/// `q.arc_coplanar(other)`.
pub fn arc_coplanar(q: &Expr, other: &Expr) -> Option<bool> {
    if is_zero_quaternion(q) == Some(true) || {
        check_quaternion(other, "is_zero_quaternion");
        is_zero_quaternion(other) == Some(true)
    } {
        value_error("Neither of the given quaternions can be 0");
    }
    let minus = ops::sub(&axis(q), &axis(other));
    let minus = is_zero_quaternion(&minus);
    let plus = ops::add(&axis(q), &axis(other));
    fuzzy_or([minus, is_zero_quaternion(&plus)])
}

/// `fuzzy_not(q.is_pure())` for any of them.
fn check_pure(qs: &[&Expr], msg: &str) {
    for q in qs {
        check_quaternion(q, "is_pure");
        if fuzzy_not(is_pure(q)) == Some(true) {
            value_error(msg);
        }
    }
}

/// `Quaternion.vector_coplanar(q1, q2, q3)`.
pub fn vector_coplanar(q1: &Expr, q2: &Expr, q3: &Expr) -> Option<bool> {
    check_pure(&[q1, q2, q3], "The given quaternions must be pure");
    det3(&[q1, q2, q3].map(|q| q.args()[1..].to_vec())).is_zero()
}

/// `q.parallel(other)`.
pub fn parallel(q: &Expr, other: &Expr) -> Option<bool> {
    check_pure(&[q, other], "The provided quaternions must be pure");
    is_zero_quaternion(&sub(&generic_mul(q, other), &generic_mul(other, q)))
}

/// `q.orthogonal(other)`.
pub fn orthogonal(q: &Expr, other: &Expr) -> Option<bool> {
    check_pure(&[q, other], "The given quaternions must be pure");
    is_zero_quaternion(&add(&generic_mul(q, other), &generic_mul(other, q)))
}

/// `q.index_vector()`.
pub fn index_vector(q: &Expr) -> Expr {
    mul(&norm(q), &axis(q))
}

/// `q.mensor()`.
pub fn mensor(q: &Expr) -> Expr {
    log(&norm(q))
}
