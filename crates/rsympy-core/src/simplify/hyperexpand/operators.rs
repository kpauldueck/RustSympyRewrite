//! The differential operators that move the parameters of a hypergeometric
//! or a Meijer G-function (`Operator` and its subclasses), and the
//! reduction of the order.

use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::mul::mul;
use crate::numbers::s;
use crate::ops;
use crate::polys::poly::Poly;
use crate::symbol::{dummy, dummy_with_index};

use super::deps::{poly_from_list, poly_of, poly_plus, simp_rational, subs_dict};
use super::functions::{GFunction, HyperFunction, is_zero, range_len, sort_by_default_key};
use super::matrix::Mat;

/// The module's `_x = Dummy('x')`, older than any Dummy a caller makes.
pub(super) fn x() -> Expr {
    dummy_with_index("x", 999_998, &[])
}

/// `_hyperexpand`'s default `z0=Dummy('z0')`.
pub(super) fn z0() -> Expr {
    dummy_with_index("z0", 999_999, &[])
}

/// What an operator is applied to: an expression or a row of coefficients.
#[doc(hidden)]
pub trait Operand: Clone {
    /// `c*self`.
    fn scaled(&self, c: &Expr) -> Self;
    /// `self + other`.
    fn plus(&self, other: &Self) -> Self;
}

impl Operand for Expr {
    fn scaled(&self, c: &Expr) -> Expr {
        ops::mul(c, self)
    }
    fn plus(&self, other: &Expr) -> Expr {
        ops::add(self, other)
    }
}

impl Operand for Mat {
    fn scaled(&self, c: &Expr) -> Mat {
        self.scale(c)
    }
    fn plus(&self, other: &Mat) -> Mat {
        Mat::plus(self, other)
    }
}

/// The class of an operator and what it was made from.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Kind {
    /// `MultOperator(p)`: multiply by a "constant".
    Mult(Expr),
    /// `ShiftA(ai)`: increment an upper index.
    ShiftA(Expr),
    /// `ShiftB(bi)`: decrement a lower index.
    ShiftB(Expr),
    /// `UnShiftA(ap, bq, i, z)`: decrement an upper index.
    UnShiftA(HyperParams),
    /// `UnShiftB(ap, bq, i, z)`: increment a lower index.
    UnShiftB(HyperParams),
    /// `MeijerShiftA(bi)`: increment an upper b index.
    MeijerShiftA(Expr),
    /// `MeijerShiftB(bi)`: decrement an upper a index.
    MeijerShiftB(Expr),
    /// `MeijerShiftC(bi)`: increment a lower b index.
    MeijerShiftC(Expr),
    /// `MeijerShiftD(bi)`: decrement a lower a index.
    MeijerShiftD(Expr),
    /// `MeijerUnShiftA(an, ap, bm, bq, i, z)`: decrement an upper b index.
    MeijerUnShiftA(MeijerParams),
    /// `MeijerUnShiftB(an, ap, bm, bq, i, z)`: increment an upper a index.
    MeijerUnShiftB(MeijerParams),
    /// `MeijerUnShiftC(an, ap, bm, bq, i, z)`: decrement a lower b index.
    MeijerUnShiftC(MeijerParams),
    /// `MeijerUnShiftD(an, ap, bm, bq, i, z)`: increment a lower a index.
    MeijerUnShiftD(MeijerParams),
    /// `ReduceOrder`: cancel an upper and a lower index (`_a`, `_b`); `p` is
    /// the operator's polynomial as an expression in `_x`. `plus` is for the
    /// ones of `meijer_plus`, which sets `_b` before `_a`.
    ReduceOrder {
        a: Expr,
        b: Expr,
        p: Expr,
        plus: bool,
    },
    /// An operator of `_meijergexpand` rewritten for `t = 1/z`.
    Inverted(Expr),
}

/// The arguments of `UnShiftA` and `UnShiftB`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HyperParams {
    pub ap: Vec<Expr>,
    pub bq: Vec<Expr>,
    pub i: usize,
    pub z: Expr,
}

/// The arguments of the `MeijerUnShift` operators.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MeijerParams {
    pub an: Vec<Expr>,
    pub ap: Vec<Expr>,
    pub bm: Vec<Expr>,
    pub bq: Vec<Expr>,
    pub i: usize,
    pub z: Expr,
}

/// `Operator`: a polynomial in `z*d/dz`, which acts to the right of all its
/// coefficients.
#[derive(Clone, Debug)]
pub struct Operator {
    pub kind: Kind,
    poly: Poly,
}

/// `l.pop(i)`: the item and the others (`IndexError` past the end).
fn popped(l: &[Expr], i: usize) -> (Expr, Vec<Expr>) {
    if i >= l.len() {
        raise(ErrorKind::IndexError, "pop index out of range");
    }
    let mut rest = l.to_vec();
    let x = rest.remove(i);
    (x, rest)
}

impl Operator {
    fn of(kind: Kind) -> Operator {
        let poly = make_poly(&kind);
        Operator { kind, poly }
    }

    /// `MultOperator(p)`.
    pub fn mult(p: &Expr) -> Operator {
        Operator::of(Kind::Mult(p.clone()))
    }

    /// `ShiftA(ai)`.
    pub fn shift_a(ai: &Expr) -> Operator {
        if is_zero(ai) {
            raise(ErrorKind::ValueError, "Cannot increment zero upper index.");
        }
        Operator::of(Kind::ShiftA(ai.clone()))
    }

    /// `ShiftB(bi)`.
    pub fn shift_b(bi: &Expr) -> Operator {
        if *bi == s::one() {
            raise(ErrorKind::ValueError, "Cannot decrement unit lower index.");
        }
        Operator::of(Kind::ShiftB(bi.clone()))
    }

    /// `UnShiftA(ap, bq, i, z)`.
    pub fn unshift_a(ap: &[Expr], bq: &[Expr], i: usize, z: &Expr) -> Operator {
        Operator::of(Kind::UnShiftA(HyperParams {
            ap: ap.to_vec(),
            bq: bq.to_vec(),
            i,
            z: z.clone(),
        }))
    }

    /// `UnShiftB(ap, bq, i, z)`.
    pub fn unshift_b(ap: &[Expr], bq: &[Expr], i: usize, z: &Expr) -> Operator {
        Operator::of(Kind::UnShiftB(HyperParams {
            ap: ap.to_vec(),
            bq: bq.to_vec(),
            i,
            z: z.clone(),
        }))
    }

    /// `MeijerShiftA(bi)`.
    pub fn meijer_shift_a(bi: &Expr) -> Operator {
        Operator::of(Kind::MeijerShiftA(bi.clone()))
    }

    /// `MeijerShiftB(bi)`.
    pub fn meijer_shift_b(bi: &Expr) -> Operator {
        Operator::of(Kind::MeijerShiftB(bi.clone()))
    }

    /// `MeijerShiftC(bi)`.
    pub fn meijer_shift_c(bi: &Expr) -> Operator {
        Operator::of(Kind::MeijerShiftC(bi.clone()))
    }

    /// `MeijerShiftD(bi)`.
    pub fn meijer_shift_d(bi: &Expr) -> Operator {
        Operator::of(Kind::MeijerShiftD(bi.clone()))
    }

    /// `MeijerUnShiftA(an, ap, bm, bq, i, z)`.
    pub fn meijer_unshift_a(p: MeijerParams) -> Operator {
        Operator::of(Kind::MeijerUnShiftA(p))
    }

    /// `MeijerUnShiftB(an, ap, bm, bq, i, z)`.
    pub fn meijer_unshift_b(p: MeijerParams) -> Operator {
        Operator::of(Kind::MeijerUnShiftB(p))
    }

    /// `MeijerUnShiftC(an, ap, bm, bq, i, z)`.
    pub fn meijer_unshift_c(p: MeijerParams) -> Operator {
        Operator::of(Kind::MeijerUnShiftC(p))
    }

    /// `MeijerUnShiftD(an, ap, bm, bq, i, z)`.
    pub fn meijer_unshift_d(p: MeijerParams) -> Operator {
        Operator::of(Kind::MeijerUnShiftD(p))
    }

    /// `ReduceOrder(ai, bj)`: `None` if the reduction is not possible.
    pub fn reduce_order(ai: &Expr, bj: &Expr) -> Option<Operator> {
        let n = ai - bj;
        if !n.is_Integer() || n.is_negative() == Some(true) {
            return None;
        }
        if bj.is_integer() == Some(true) && bj.is_nonpositive() == Some(true) {
            return None;
        }
        let x = x();
        let p = (0..range_len(&n)).fold(s::one(), |p, k| p * ((&x + bj + k) / (bj + k)));
        Some(Operator::of(Kind::ReduceOrder {
            a: ai.clone(),
            b: bj.clone(),
            p,
            plus: false,
        }))
    }

    /// `ReduceOrder._meijer(b, a, sign)`: cancels `b + sign*s` and
    /// `a + sign*s` in a Meijer G-function.
    fn reduce_meijer(b: &Expr, a: &Expr, sign: i64) -> Option<Operator> {
        let n = b - a;
        if n.is_negative() == Some(true) || !n.is_Integer() {
            return None;
        }
        let x = x();
        let p = (0..range_len(&n)).fold(s::one(), |p, k| p * (Expr::integer(sign) * &x + a + k));
        let shown = |e: &Expr| crate::add::add_with(vec![s::one(), e - 1], false);
        let (a, b) = if sign == -1 {
            (b.clone(), a.clone())
        } else {
            (shown(b), shown(a))
        };
        Some(Operator::of(Kind::ReduceOrder {
            a,
            b,
            p,
            plus: sign == 1,
        }))
    }

    /// `ReduceOrder.meijer_minus(b, a)`.
    pub fn meijer_minus(b: &Expr, a: &Expr) -> Option<Operator> {
        Operator::reduce_meijer(b, a, -1)
    }

    /// `ReduceOrder.meijer_plus(a, b)`.
    pub fn meijer_plus(a: &Expr, b: &Expr) -> Option<Operator> {
        let one = s::one();
        Operator::reduce_meijer(&(&one - a), &(&one - b), 1)
    }

    /// `self._poly = Poly(self._poly.subs({z: 1/t, _x: -_x}), _x)`.
    pub(super) fn inverted(&self, z: &Expr, t: &Expr) -> Operator {
        let x = x();
        let e = subs_dict(
            &self.poly().as_expr(),
            &[(z.clone(), s::one() / t), (x.clone(), -&x)],
        );
        Operator::of(Kind::Inverted(e))
    }

    /// `self._poly`.
    pub fn poly(&self) -> &Poly {
        &self.poly
    }

    /// `self.apply(obj, op)`: applies the operator to `obj`, with `op` as
    /// the generator.
    pub fn apply<T: Operand>(&self, obj: &T, op: &dyn Fn(&T) -> T) -> T {
        let mut coeffs = self.poly().all_coeffs();
        coeffs.reverse();
        let mut diffs = vec![obj.clone()];
        for _ in &coeffs[1..] {
            diffs.push(op(diffs.last().expect("not empty")));
        }
        let mut r = diffs[0].scaled(&coeffs[0]);
        for (c, d) in coeffs[1..].iter().zip(&diffs[1..]) {
            r = r.plus(&d.scaled(c));
        }
        r
    }
}

/// `Poly(Poly(n.all_coeffs()[:-1], A).as_expr().subs(A, new), _x)`.
fn shifted_down(n: &Poly, new: &Expr) -> Poly {
    let a = n.generator();
    let mut coeffs = n.all_coeffs();
    coeffs.pop();
    poly_of(&poly_from_list(&coeffs, a).as_expr().subs(a, new), &x())
}

/// `math.prod(Poly(f, gen) for f in factors)`: `None` for no factors.
fn prod(factors: impl IntoIterator<Item = Poly>) -> Option<Poly> {
    factors.into_iter().reduce(|acc, f| acc.mul(&f))
}

/// `start*prod(a)*prod(b)`.
fn times(start: Poly, products: [Option<Poly>; 2]) -> Poly {
    products
        .into_iter()
        .flatten()
        .fold(start, |acc, p| acc.mul(&p))
}

/// `Poly((m - n)/b0, _x)`.
fn quotient(m: &Poly, n: &Poly, b0: &Expr) -> Poly {
    poly_of(&(m.sub(n).as_expr() / b0), &x())
}

/// `n.nth(0)`; a `ValueError` when it is zero.
fn constant(n: &Poly, message: &str) -> Expr {
    let b0 = n.nth(&[0]);
    if is_zero(&b0) {
        raise(ErrorKind::ValueError, message);
    }
    b0
}

/// The `_poly` each class's `__init__` works out.
fn make_poly(kind: &Kind) -> Poly {
    let x = &x();
    let one = &s::one();
    match kind {
        Kind::Mult(p) | Kind::ReduceOrder { p, .. } | Kind::Inverted(p) => poly_of(p, x),
        Kind::ShiftA(ai) => poly_of(&(x / ai + 1), x),
        Kind::ShiftB(bi) => poly_of(&(x / (bi - 1) + 1), x),
        Kind::UnShiftA(HyperParams { ap, bq, i, z }) => {
            let (ai, ap) = popped(ap, *i);
            let ai = &(ai - 1);
            if is_zero(ai) {
                raise(ErrorKind::ValueError, "Cannot decrement unit upper index.");
            }
            let m = (ap.iter()).fold(poly_of(&(z * ai), x), |m, a| m.mul(&poly_of(&(x + a), x)));
            let a = &dummy(Some("A"), &[]);
            let d = poly_of(&(ai * a - ai), a);
            let n = (bq.iter()).fold(d.clone(), |n, b| n.mul(&d.add(&poly_of(&(b - 1), a))));
            let b0 = -constant(&n, "Cannot decrement upper index: cancels with lower");
            quotient(&shifted_down(&n, &(x / ai + 1)), &m, &b0)
        }
        Kind::UnShiftB(HyperParams { ap, bq, i, z }) => {
            let (bi, bq) = popped(bq, *i);
            let bi = &(bi + 1);
            if is_zero(bi) {
                raise(ErrorKind::ValueError, "Cannot increment -1 lower index.");
            }
            let m = (bq.iter()).fold(poly_of(&(x * (bi - 1)), x), |m, b| {
                m.mul(&poly_of(&(x + b - 1), x))
            });
            let b = &dummy(Some("B"), &[]);
            let d = poly_of(&((bi - 1) * b - bi + 1), b);
            let n = (ap.iter()).fold(poly_of(z, b), |n, a| n.mul(&d.add(&poly_of(a, b))));
            let b0 = constant(&n, "Cannot increment index: cancels with upper");
            quotient(&m, &shifted_down(&n, &(x / (bi - 1) + 1)), &b0)
        }
        Kind::MeijerShiftA(bi) => poly_of(&(bi - x), x),
        Kind::MeijerShiftB(bi) => poly_of(&(one - bi + x), x),
        Kind::MeijerShiftC(bi) => poly_of(&(-bi + x), x),
        Kind::MeijerShiftD(bi) => poly_of(&(bi - 1 - x), x),
        Kind::MeijerUnShiftA(p) => {
            let (bi, bm) = popped(&p.bm, p.i);
            let bi = &(bi - 1);
            let a = &dummy(Some("A"), &[]);
            let factors = [
                prod(bm.iter().map(|b| poly_of(&(b - x), x))),
                prod(p.bq.iter().map(|b| poly_of(&(x - b), x))),
            ];
            let m = times(poly_of(one, x), factors);
            let d = poly_of(&(bi - a), a);
            let factors = [
                prod(p.an.iter().map(|a| upper(&d, a))),
                prod(p.ap.iter().map(|a| lower(&d, a))),
            ];
            let n = times(poly_of(&p.z, a), factors);
            let b0 = constant(&n, "Cannot decrement upper b index (cancels)");
            quotient(&m, &shifted_down(&n, &(bi - x)), &b0)
        }
        Kind::MeijerUnShiftC(p) => {
            let (bi, bq) = popped(&p.bq, p.i);
            let bi = &(bi - 1);
            let m = (p.bm.iter().map(|b| b - x))
                .chain(bq.iter().map(|b| x - b))
                .fold(poly_of(one, x), |m, f| m.mul(&poly_of(&f, x)));
            let c = &dummy(Some("C"), &[]);
            let d = poly_of(&(bi + c), c);
            let n = (p.an.iter().map(|a| upper(&d, a)))
                .chain(p.ap.iter().map(|a| lower(&d, a)))
                .fold(poly_of(&p.z, c), |n, f| n.mul(&f));
            let b0 = constant(&n, "Cannot decrement lower b index (cancels)");
            quotient(&m, &shifted_down(&n, &(x - bi)), &b0)
        }
        Kind::MeijerUnShiftB(p) => {
            let (ai, an) = popped(&p.an, p.i);
            let ai = &(ai + 1);
            let b = dummy(Some("B"), &[]);
            let d = &b + ai - 1;
            let m = upper_poly(&p.z, &an, &p.ap);
            let n = upper_shift(p, &poly_of(&d, &b));
            let b0 = constant(&n, "Cannot increment upper a index (cancels)");
            quotient(&m, &shifted_down(&n, &(one - ai + x)), &b0)
        }
        Kind::MeijerUnShiftD(p) => {
            let (ai, ap) = popped(&p.ap, p.i);
            let ai = &(ai + 1);
            let b = dummy(Some("B"), &[]);
            let d = ai - 1 - &b;
            let m = upper_poly(&p.z, &p.an, &ap);
            let n = upper_shift(p, &poly_of(&d, &b));
            let b0 = constant(&n, "Cannot increment lower a index (cancels)");
            quotient(&m, &shifted_down(&n, &(ai - 1 - x)), &b0)
        }
    }
}

/// `D + 1 - a`.
fn upper(d: &Poly, a: &Expr) -> Poly {
    poly_minus(&poly_plus(d, &s::one()), a)
}

/// `-D + a - 1`.
fn lower(d: &Poly, a: &Expr) -> Poly {
    poly_minus(&poly_plus(&d.neg(), a), &s::one())
}

/// `f - e`.
fn poly_minus(f: &Poly, e: &Expr) -> Poly {
    f.sub(&poly_of(e, f.generator()))
}

/// `m` of `MeijerUnShiftB.__init__` and `MeijerUnShiftD.__init__` for the
/// upper parameters that are left.
fn upper_poly(z: &Expr, an: &[Expr], ap: &[Expr]) -> Poly {
    let x = &x();
    let one = &s::one();
    (an.iter().map(|a| one - a + x))
        .chain(ap.iter().map(|a| a - 1 - x))
        .fold(poly_of(z, x), |m, f| m.mul(&poly_of(&f, x)))
}

/// `n` there.
fn upper_shift(p: &MeijerParams, d: &Poly) -> Poly {
    (p.bm.iter().map(|b| poly_plus(&d.neg(), b)))
        .chain(p.bq.iter().map(|b| poly_minus(d, b)))
        .fold(poly_of(&s::one(), d.generator()), |n, f| n.mul(&f))
}

// ---------------------------------------------------------------------------
// the reduction of the order

/// `_reduce_order(ap, bq, gen, key)`.
fn reduce(
    ap: &[Expr],
    bq: &[Expr],
    generator: fn(&Expr, &Expr) -> Option<Operator>,
    key: impl Fn(&Expr) -> Expr + Copy,
) -> (Vec<Expr>, Vec<Expr>, Vec<Operator>) {
    let mut ap = ap.to_vec();
    let mut bq = bq.to_vec();
    sort_by_default_key(&mut ap, key);
    sort_by_default_key(&mut bq, key);

    let mut nap = Vec::new();
    // we will edit bq in place
    let mut operators = Vec::new();
    for a in ap {
        let found = (0..bq.len()).find_map(|i| Some((i, generator(&a, &bq[i])?)));
        match found {
            None => nap.push(a),
            Some((i, op)) => {
                bq.remove(i);
                operators.push(op);
            }
        }
    }
    (nap, bq, operators)
}

/// `reduce_order(func)`: the function of lower order, and the operators that
/// make `func` out of it.
pub fn reduce_order(func: &HyperFunction) -> (HyperFunction, Vec<Operator>) {
    let (nap, nbq, operators) = reduce(&func.ap, &func.bq, Operator::reduce_order, Expr::clone);
    (HyperFunction::new(&nap, &nbq), operators)
}

/// `reduce_order_meijer(func)`.
pub fn reduce_order_meijer(func: &GFunction) -> (GFunction, Vec<Operator>) {
    let (nan, nbq, mut ops1) = reduce(&func.an, &func.bq, Operator::meijer_plus, |x| -x);
    let (nbm, nap, ops2) = reduce(&func.bm, &func.ap, Operator::meijer_minus, Expr::clone);
    ops1.extend(ops2);
    (GFunction::new(&nan, &nap, &nbm, &nbq), ops1)
}

/// `make_derivative_operator(M, z)(C)`.
pub fn derivative_operator(m: &Mat, z: &Expr) -> impl Fn(&Mat) -> Mat {
    let (m, z) = (m.clone(), z.clone());
    move |c: &Mat| {
        let r = c.diff(&z).scale(&z).plus(&c.times(&m));
        r.applyfunc(|e| simp_rational(e, &z))
    }
}

/// `apply_operators(obj, ops, op)`.
pub fn apply_operators<T: Operand>(obj: &T, ops: &[Operator], op: &dyn Fn(&T) -> T) -> T {
    ops.iter()
        .rev()
        .fold(obj.clone(), |res, o| o.apply(&res, op))
}

/// `Mul(*[f(x) for x in l])`.
pub(super) fn product(l: &[Expr], f: impl Fn(&Expr) -> Expr) -> Expr {
    mul(l.iter().map(f).collect())
}
