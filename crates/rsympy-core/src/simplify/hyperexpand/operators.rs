//! The differential operators that move the parameters of a hypergeometric
//! or a Meijer G-function (`Operator` and its subclasses), and the
//! reduction of the order.

use std::cell::OnceCell;

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::Hints;
use crate::mul::mul;
use crate::numbers::s;
use crate::ops;
use crate::symbol::{dummy, dummy_with_index};

use super::deps::{Poly, simp_rational, subs_dict};
use super::functions::{GFunction, HyperFunction, range_len, sort_by_default_key};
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
    /// the operator's polynomial as an expression in `_x`.
    ReduceOrder { a: Expr, b: Expr, p: Expr },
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
/// coefficients. The polynomial is worked out when it is first needed.
#[derive(Clone, Debug)]
pub struct Operator {
    pub kind: Kind,
    poly: OnceCell<Poly>,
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

/// Whether a product of these factors is zero as a coefficient of a `Poly`.
/// The coefficients live in an integral domain, so it is when a factor is.
fn product_is_zero(factors: impl IntoIterator<Item = Expr>) -> bool {
    let mut undecided = false;
    for f in factors {
        let f = f.expand(true, &Hints::default());
        if super::functions::is_zero(&f) {
            return true;
        }
        undecided |= !(is_polynomial_form(&f) || f.is_zero() == Some(false));
    }
    if undecided {
        not_ported("Poly: whether a coefficient that is no polynomial is zero");
    }
    false
}

/// Whether an expanded expression is written as a polynomial with rational
/// coefficients in symbols and constants, so that it is zero only as `0`.
fn is_polynomial_form(e: &Expr) -> bool {
    e.is_Rational()
        || e.is_Symbol()
        || e.is_cls(crate::generated::ClassId::Pi)
        || (e.is_Add() || e.is_Mul()) && e.args().iter().all(is_polynomial_form)
        || e.is_Pow()
            && e.arg(1).is_Integer()
            && e.arg(1).is_positive() == Some(true)
            && is_polynomial_form(e.arg(0))
}

impl Operator {
    fn of(kind: Kind) -> Operator {
        Operator {
            kind,
            poly: OnceCell::new(),
        }
    }

    /// `MultOperator(p)`.
    pub fn mult(p: &Expr) -> Operator {
        Operator::of(Kind::Mult(p.clone()))
    }

    /// `ShiftA(ai)`.
    pub fn shift_a(ai: &Expr) -> Operator {
        if super::functions::is_zero(ai) {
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
        let ai = popped(ap, i).0 - 1;
        if super::functions::is_zero(&ai) {
            raise(ErrorKind::ValueError, "Cannot decrement unit upper index.");
        }
        // b0 = -n.nth(0) for n = D*prod(D + b - 1), D = ai*A - ai
        if product_is_zero(bq.iter().map(|b| b - 1 - &ai)) {
            raise(
                ErrorKind::ValueError,
                "Cannot decrement upper index: cancels with lower",
            );
        }
        Operator::of(Kind::UnShiftA(HyperParams {
            ap: ap.to_vec(),
            bq: bq.to_vec(),
            i,
            z: z.clone(),
        }))
    }

    /// `UnShiftB(ap, bq, i, z)`.
    pub fn unshift_b(ap: &[Expr], bq: &[Expr], i: usize, z: &Expr) -> Operator {
        let bi = popped(bq, i).0 + 1;
        if super::functions::is_zero(&bi) {
            raise(ErrorKind::ValueError, "Cannot increment -1 lower index.");
        }
        // b0 = n.nth(0) for n = z*prod(D + a), D = (bi - 1)*B - bi + 1
        if product_is_zero(ap.iter().map(|a| a - &bi + 1).chain([z.clone()])) {
            raise(
                ErrorKind::ValueError,
                "Cannot increment index: cancels with upper",
            );
        }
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
        let bi = popped(&p.bm, p.i).0 - 1;
        if lower_cancels(&p, &bi) {
            raise(
                ErrorKind::ValueError,
                "Cannot decrement upper b index (cancels)",
            );
        }
        Operator::of(Kind::MeijerUnShiftA(p))
    }

    /// `MeijerUnShiftB(an, ap, bm, bq, i, z)`.
    pub fn meijer_unshift_b(p: MeijerParams) -> Operator {
        let ai = popped(&p.an, p.i).0 + 1;
        if upper_cancels(&p, &ai) {
            raise(
                ErrorKind::ValueError,
                "Cannot increment upper a index (cancels)",
            );
        }
        Operator::of(Kind::MeijerUnShiftB(p))
    }

    /// `MeijerUnShiftC(an, ap, bm, bq, i, z)`.
    pub fn meijer_unshift_c(p: MeijerParams) -> Operator {
        let bi = popped(&p.bq, p.i).0 - 1;
        if lower_cancels(&p, &bi) {
            raise(
                ErrorKind::ValueError,
                "Cannot decrement lower b index (cancels)",
            );
        }
        Operator::of(Kind::MeijerUnShiftC(p))
    }

    /// `MeijerUnShiftD(an, ap, bm, bq, i, z)`.
    pub fn meijer_unshift_d(p: MeijerParams) -> Operator {
        let ai = popped(&p.ap, p.i).0 + 1;
        if upper_cancels(&p, &ai) {
            raise(
                ErrorKind::ValueError,
                "Cannot increment lower a index (cancels)",
            );
        }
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
        Some(Operator::of(Kind::ReduceOrder { a, b, p }))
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
    pub(super) fn poly(&self) -> &Poly {
        self.poly.get_or_init(|| make_poly(&self.kind))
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

/// `n.nth(0) == 0` in `MeijerUnShiftA` and `MeijerUnShiftC`: `n` is
/// `z*prod(D + 1 - a for a in an)*prod(-D + a - 1 for a in ap)`, and `D` is
/// `bi` there.
fn lower_cancels(p: &MeijerParams, bi: &Expr) -> bool {
    let factors = p.an.iter().chain(&p.ap).map(|a| bi + 1 - a);
    product_is_zero(factors.chain([p.z.clone()]))
}

/// `n.nth(0) == 0` in `MeijerUnShiftB` and `MeijerUnShiftD`: `n` is
/// `prod(-D + b for b in bm)*prod(D - b for b in bq)`, and `D` is `ai - 1`
/// there.
fn upper_cancels(p: &MeijerParams, ai: &Expr) -> bool {
    product_is_zero(p.bm.iter().chain(&p.bq).map(|b| ai - 1 - b))
}

/// The product of `Poly(f, gen)` over the factors, times `Poly(first, gen)`.
fn poly_product(first: &Expr, factors: impl IntoIterator<Item = Expr>, generator: &Expr) -> Poly {
    factors
        .into_iter()
        .fold(Poly::new(first, generator), |acc, f| {
            acc.times(&Poly::new(&f, generator))
        })
}

/// `Poly(Poly(n.all_coeffs()[:-1], A).as_expr().subs(A, new), _x)`.
fn shifted_down(n: &Poly, a: &Expr, new: &Expr) -> Poly {
    let mut coeffs = n.all_coeffs();
    coeffs.pop();
    let e = Poly::from_list(&coeffs, a).as_expr().subs(a, new);
    Poly::new(&e, &x())
}

/// The `_poly` each class's `__init__` works out.
fn make_poly(kind: &Kind) -> Poly {
    let x = &x();
    let one = &s::one();
    match kind {
        Kind::Mult(p) | Kind::ReduceOrder { p, .. } | Kind::Inverted(p) => Poly::new(p, x),
        Kind::ShiftA(ai) => Poly::new(&(x / ai + 1), x),
        Kind::ShiftB(bi) => Poly::new(&(x / (bi - 1) + 1), x),
        Kind::UnShiftA(HyperParams { ap, bq, i, z }) => {
            let (ai, ap) = popped(ap, *i);
            let ai = &(ai - 1);
            let m = poly_product(&(z * ai), ap.iter().map(|a| x + a), x);
            let a = dummy(Some("A"), &[]);
            let d = ai * &a - ai;
            let n = poly_product(&d, bq.iter().map(|b| &d + (b - 1)), &a);
            let b0 = -n.constant();
            let n = shifted_down(&n, &a, &(x / ai + 1));
            Poly::new(&n.minus_over(&m, &b0), x)
        }
        Kind::UnShiftB(HyperParams { ap, bq, i, z }) => {
            let (bi, bq) = popped(bq, *i);
            let bi = &(bi + 1);
            let m = poly_product(&(x * (bi - 1)), bq.iter().map(|b| x + b - 1), x);
            let b = dummy(Some("B"), &[]);
            let d = (bi - 1) * &b - bi + 1;
            let n = poly_product(z, ap.iter().map(|a| &d + a), &b);
            let b0 = n.constant();
            let n = shifted_down(&n, &b, &(x / (bi - 1) + 1));
            Poly::new(&m.minus_over(&n, &b0), x)
        }
        Kind::MeijerShiftA(bi) => Poly::new(&(bi - x), x),
        Kind::MeijerShiftB(bi) => Poly::new(&(one - bi + x), x),
        Kind::MeijerShiftC(bi) => Poly::new(&(-bi + x), x),
        Kind::MeijerShiftD(bi) => Poly::new(&(bi - 1 - x), x),
        Kind::MeijerUnShiftA(p) => {
            let (bi, bm) = popped(&p.bm, p.i);
            let bi = &(bi - 1);
            let factors = bm.iter().map(|b| b - x).chain(p.bq.iter().map(|b| x - b));
            let m = poly_product(one, factors, x);
            let a = dummy(Some("A"), &[]);
            let d = bi - &a;
            meijer_lower(p, &m, &a, &d, &(bi - x))
        }
        Kind::MeijerUnShiftC(p) => {
            let (bi, bq) = popped(&p.bq, p.i);
            let bi = &(bi - 1);
            let factors = p.bm.iter().map(|b| b - x).chain(bq.iter().map(|b| x - b));
            let m = poly_product(one, factors, x);
            let c = dummy(Some("C"), &[]);
            let d = bi + &c;
            meijer_lower(p, &m, &c, &d, &(x - bi))
        }
        Kind::MeijerUnShiftB(p) => {
            let (ai, an) = popped(&p.an, p.i);
            let ai = &(ai + 1);
            let b = dummy(Some("B"), &[]);
            let d = &b + ai - 1;
            meijer_upper(p, (&an, &p.ap), &b, &d, &(one - ai + x))
        }
        Kind::MeijerUnShiftD(p) => {
            let (ai, ap) = popped(&p.ap, p.i);
            let ai = &(ai + 1);
            let b = dummy(Some("B"), &[]);
            let d = ai - 1 - &b;
            meijer_upper(p, (&p.an, &ap), &b, &d, &(ai - 1 - x))
        }
    }
}

/// The end of `MeijerUnShiftA.__init__` and `MeijerUnShiftC.__init__`.
fn meijer_lower(p: &MeijerParams, m: &Poly, shift: &Expr, d: &Expr, back: &Expr) -> Poly {
    let factors =
        p.an.iter()
            .map(|a| d + 1 - a)
            .chain(p.ap.iter().map(|a| -d + a - 1));
    let n = poly_product(&p.z, factors, shift);
    let b0 = n.constant();
    let n = shifted_down(&n, shift, back);
    Poly::new(&m.minus_over(&n, &b0), &x())
}

/// `MeijerUnShiftB.__init__` and `MeijerUnShiftD.__init__` for the upper
/// parameters `(an, ap)` that are left.
fn meijer_upper(
    p: &MeijerParams,
    (an, ap): (&[Expr], &[Expr]),
    shift: &Expr,
    d: &Expr,
    back: &Expr,
) -> Poly {
    let x = &x();
    let one = &s::one();
    let factors = an
        .iter()
        .map(|a| one - a + x)
        .chain(ap.iter().map(|a| a - 1 - x));
    let m = poly_product(&p.z, factors, x);
    let factors =
        p.bm.iter()
            .map(|b| -d + b)
            .chain(p.bq.iter().map(|b| d - b));
    let n = poly_product(one, factors, shift);
    let b0 = n.constant();
    let n = shifted_down(&n, shift, back);
    Poly::new(&m.minus_over(&n, &b0), x)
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
