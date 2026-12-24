//! `sympy.polys.subresultants_qq_zz`: Sylvester's and Bezout's matrices, and
//! Euclidean, Sturmian and subresultant sequences of polynomials given as
//! expressions.
//!
//! The functions of SymPy are about signs and factors, written with Python's
//! operators on whatever their parts return. [`V`] is such a value; its
//! operators and the functions called on it are those of the evaluator.

use std::cell::RefCell;
use std::ops::{Add, Div, Mul, Neg, Sub};
use std::rc::Rc;

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::matrices::{Mat, MatClass};
use crate::numbers::s;
use crate::parsing::ast::Kind;
use crate::parsing::{Obj, dispatch, eval};

use super::poly::Poly;

// ----- values -----

/// A Python value with Python's operators.
#[derive(Clone)]
pub struct V(pub Obj);

macro_rules! operators {
    ($($trait:ident $method:ident $kind:ident),*) => {
        $(
            impl $trait<&V> for &V {
                type Output = V;
                fn $method(self, o: &V) -> V {
                    V(eval::binop(Kind::$kind, &self.0, &o.0))
                }
            }
            impl $trait<i64> for &V {
                type Output = V;
                fn $method(self, o: i64) -> V {
                    self.$method(&int(o))
                }
            }
        )*
    };
}

operators!(Add add Add, Sub sub Sub, Mul mul Mult, Div div Div);

impl Neg for &V {
    type Output = V;
    fn neg(self) -> V {
        V(eval::unary(Kind::USub, &self.0))
    }
}

/// A Python int.
fn int(n: i64) -> V {
    V(Obj::Int(n.into()))
}

fn expr(e: Expr) -> V {
    V(Obj::Expr(e))
}

impl V {
    fn pow(&self, n: &V) -> V {
        V(eval::binop(Kind::Pow, &self.0, &n.0))
    }

    fn is(&self, n: i64) -> bool {
        eval::py_eq(&self.0, &int(n).0)
    }

    fn compare(&self, op: Kind, n: i64) -> bool {
        // (the truth value of a relation that stays symbolic is a TypeError)
        let v = eval::compare_op(op, &self.0, &int(n).0);
        if let Obj::Expr(e) = &v
            && e.is_a(crate::generated::Tag::Relational)
        {
            raise(
                ErrorKind::TypeError,
                "cannot determine truth value of Relational",
            );
        }
        v.truthy()
    }

    fn is_negative(&self) -> bool {
        self.compare(Kind::Lt, 0)
    }

    fn is_positive(&self) -> bool {
        self.compare(Kind::Gt, 0)
    }

    /// `v == nan or v == 0`.
    fn is_nothing(&self) -> bool {
        matches!(&self.0, Obj::Expr(e) if *e == s::nan()) || self.is(0)
    }

    /// An int as an index; -oo and oo are no such number.
    fn small(&self) -> Option<i64> {
        eval::index(&self.0).and_then(|n| n.as_i64())
    }
}

/// `v` as an index: `range(-oo)` is a TypeError.
fn index(v: &V) -> i64 {
    v.small()
        .unwrap_or_else(|| raise(ErrorKind::TypeError, "an index is no integer"))
}

/// `name(*args, **kw)` for a function of SymPy.
fn call_with(name: &str, args: &[&V], kw: Vec<(String, Obj)>) -> V {
    let f = dispatch::object(name, false);
    let args = args.iter().map(|v| v.0.clone()).collect();
    V(dispatch::call(&f, args, kw))
}

fn polytools(name: &str, args: &[&V]) -> V {
    call_with(&format!("sympy.polys.polytools.{name}"), args, Vec::new())
}

fn degree(f: &V, x: &V) -> V {
    polytools("degree", &[f, x])
}

fn lc(f: &V, x: &V) -> V {
    polytools("LC", &[f, x])
}

fn over_qq() -> Vec<(String, Obj)> {
    vec![("domain".into(), Obj::Domain(rsympy_poly::Dom::QQ))]
}

/// `rem(f, g, domain=QQ)`.
fn rem_qq(f: &V, g: &V) -> V {
    call_with("sympy.polys.polytools.rem", &[f, g], over_qq())
}

fn simplify(v: &V) -> V {
    call_with("sympy.simplify.simplify.simplify", &[v], Vec::new())
}

fn class(name: &str, v: &V) -> V {
    let f = dispatch::object(name, true);
    V(dispatch::call(&f, vec![v.0.clone()], Vec::new()))
}

fn abs(v: &V) -> V {
    class("sympy.functions.elementary.complexes.Abs", v)
}

fn sign(v: &V) -> V {
    class("sympy.functions.elementary.complexes.sign", v)
}

/// `Poly(v, x, **kw)`.
fn poly_with(v: Obj, x: &V, kw: Vec<(String, Obj)>) -> V {
    let f = dispatch::object("sympy.polys.polytools.Poly", true);
    V(dispatch::call(&f, vec![v, x.0.clone()], kw))
}

fn poly(v: &V, x: &V) -> V {
    poly_with(v.0.clone(), x, Vec::new())
}

fn poly_of_coeffs(c: Vec<Expr>, x: &V) -> V {
    let c = c.into_iter().map(Obj::Expr).collect();
    poly_with(Obj::list(c), x, Vec::new())
}

fn method(v: &V, name: &str) -> V {
    V(dispatch::method(&v.0, name, Vec::new(), Vec::new()))
}

fn as_expr(v: &V) -> V {
    method(v, "as_expr")
}

fn all_coeffs(p: &V) -> Vec<Expr> {
    match &p.0 {
        Obj::Expr(e) => match Poly::of(e) {
            Some(p) => p.all_coeffs(),
            None => not_ported("all_coeffs of no Poly"),
        },
        _ => not_ported("all_coeffs of no Poly"),
    }
}

/// `(-1)**n`.
fn minus_one_to(n: &V) -> V {
    int(-1).pow(n)
}

// ----- matrices -----

/// A `Matrix` by its rows.
#[derive(Clone)]
pub struct M {
    pub rows: Vec<Vec<Expr>>,
    pub cols: usize,
}

impl M {
    fn zeros(rows: usize, cols: usize) -> M {
        M {
            rows: vec![vec![s::zero(); cols]; rows],
            cols,
        }
    }

    /// `Matrix([0])`.
    fn zero() -> M {
        M::zeros(1, 1)
    }

    pub fn of(m: &Mat) -> M {
        M {
            rows: (0..m.rows())
                .map(|i| (0..m.cols()).map(|j| m.get(i, j)).collect())
                .collect(),
            cols: m.cols(),
        }
    }

    pub fn to_mat(&self) -> Mat {
        let flat = self.rows.iter().flatten().cloned().collect();
        Mat::new(MatClass::Dense, self.rows.len(), self.cols, flat)
    }

    fn det(&self) -> V {
        let m = Obj::Matrix(Rc::new(RefCell::new(self.to_mat())));
        method(&V(m), "det")
    }

    /// `self[a:b, 0:k].det()`.
    fn left_det(&self, k: usize) -> V {
        M {
            rows: self.rows.iter().map(|r| r[..k].to_vec()).collect(),
            cols: k,
        }
        .det()
    }

    fn col_swap(&mut self, i: usize, j: usize) {
        for r in &mut self.rows {
            r.swap(i, j);
        }
    }

    /// `self[i, :] = row`.
    fn set_row(&mut self, i: i64, row: Vec<Expr>) {
        let n = self.rows.len() as i64;
        let at = if i < 0 { i + n } else { i };
        if at < 0 || at >= n {
            raise(ErrorKind::IndexError, format!("Index out of range: a[{i}]"));
        }
        if row.len() != self.cols {
            not_ported("a row of another length");
        }
        self.rows[at as usize] = row;
    }

    fn row_del(&mut self, i: i64) {
        if i < 0 || i >= self.rows.len() as i64 {
            not_ported("row_del with this index");
        }
        self.rows.remove(i as usize);
    }
}

/// What `sylvester` and `bezout` give without looking at the coefficients.
fn trivial_matrix(m: &V, n: &V) -> Option<M> {
    // (a degree is an integer or -oo)
    let (m, n) = (m.small().unwrap_or(-1), n.small().unwrap_or(-1));
    match (m, n) {
        (-1, -1) | (0, 0) | (0, -1) | (-1, 0) => Some(M::zeros(0, 0)),
        (-1, _) | (_, -1) => Some(M::zero()),
        _ => None,
    }
}

/// `sylvester(f, g, x, method)`.
pub fn sylvester(f: &V, g: &V, x: &V, method: i64) -> M {
    let (fp, gp) = (poly(f, x), poly(g, x));
    let (m, n) = (degree(&fp, x), degree(&gp, x));
    if let Some(m) = trivial_matrix(&m, &n) {
        return m;
    }
    let (m, n) = (index(&m) as usize, index(&n) as usize);
    let (mut fp, mut gp) = (all_coeffs(&fp), all_coeffs(&gp));
    let put = |r: &mut Vec<Expr>, at: usize, c: &[Expr]| r[at..at + c.len()].clone_from_slice(c);
    if method <= 1 {
        let mut a = M::zeros(m + n, m + n);
        for i in 0..n {
            put(&mut a.rows[i], i, &fp);
        }
        for i in 0..m {
            put(&mut a.rows[n + i], i, &gp);
        }
        return a;
    }
    let mx = m.max(n);
    for c in [&mut fp, &mut gp] {
        let missing = mx + 1 - c.len();
        c.splice(..0, vec![s::zero(); missing]);
    }
    let mut a = M::zeros(2 * mx, 2 * mx);
    for i in 0..mx {
        put(&mut a.rows[2 * i], i, &fp);
        put(&mut a.rows[2 * i + 1], i, &gp);
    }
    a
}

/// `backward_eye(n)`.
pub fn backward_eye(n: usize) -> M {
    let mut m = M::zeros(n, n);
    for i in 0..n {
        m.rows[i][n - 1 - i] = s::one();
    }
    m
}

/// `bezout(p, q, x, method)`; `prs` is whether the method is 'prs'.
pub fn bezout(p: &V, q: &V, x: &V, prs: bool) -> M {
    let (m, n) = (degree(&poly(p, x), x), degree(&poly(q, x), x));
    if let Some(m) = trivial_matrix(&m, &n) {
        return m;
    }
    let y = expr(crate::symbol::dummy(Some("y"), &[]));
    let at_y = |p: &V| {
        let args = vec![Obj::Dict(Rc::new(RefCell::new(vec![(
            x.0.clone(),
            y.0.clone(),
        )])))];
        V(dispatch::method(&p.0, "subs", args, Vec::new()))
    };
    let e = &(p * &at_y(q)) - &(&at_y(p) * q);
    let quotient = polytools("quo", &[&e, &(x - &y)]);
    let (Obj::Expr(quotient), Obj::Expr(x), Obj::Expr(y)) = (&quotient.0, &x.0, &y.0) else {
        not_ported("bezout of these objects");
    };
    let pol = Poly::with_gens(quotient, &[x.clone(), y.clone()]);
    let mx = index(&m).max(index(&n)) as usize;
    let mut b = M::zeros(mx, mx);
    for i in 0..mx {
        for j in 0..mx {
            let c = pol.nth(&[i as i64, j as i64]);
            if prs {
                b.rows[mx - 1 - i][mx - 1 - j] = c;
            } else {
                b.rows[i][j] = c;
            }
        }
    }
    b
}

// ----- sequences -----

/// `L.remove(L[i])`: removes the first element that is equal to it.
fn remove_equal(l: &mut Vec<V>, i: usize) {
    let at = l
        .iter()
        .position(|v| eval::py_eq(&v.0, &l[i].0))
        .expect("the element itself");
    l.remove(at);
}

/// `process_matrix_output(poly_seq, x)`.
pub fn process_matrix_output(seq: &[V], x: &V) -> Vec<V> {
    let mut l = seq.to_vec();
    let mut d = degree(&l[1], x);
    let mut i = 2;
    while i < l.len() {
        let d_i = degree(&l[i], x);
        if d_i.is_negative() {
            remove_equal(&mut l, i);
            i -= 1;
        }
        if eval::py_eq(&d.0, &d_i.0) {
            if i >= l.len() {
                raise(ErrorKind::IndexError, "list index out of range");
            }
            remove_equal(&mut l, i);
            i -= 1;
        }
        if !d_i.is_negative() {
            d = d_i;
        }
        i += 1;
    }
    l
}

/// The start that the functions share.
enum Start {
    /// There is nothing to do.
    Done(Vec<V>),
    /// The polynomials with their degrees, the greater one first.
    Go(V, V, V, V),
}

fn start(f: &V, g: &V, x: &V) -> Start {
    let done = |f: &V, g: &V| Start::Done(vec![f.clone(), g.clone()]);
    if f.is(0) || g.is(0) {
        return done(f, g);
    }
    let (n, m) = (degree(f, x), degree(g, x));
    if n.is(0) && m.is(0) {
        return done(f, g);
    }
    let less = less(&n, &m);
    let (f, g, n, m) = if less { (g, f, m, n) } else { (f, g, n, m) };
    if n.is_positive() && m.is(0) {
        return done(f, g);
    }
    Start::Go(f.clone(), g.clone(), n, m)
}

/// `m < n` for degrees.
fn less(m: &V, n: &V) -> bool {
    match (m.small(), n.small()) {
        (Some(m), Some(n)) => m < n,
        (None, Some(_)) => true,
        _ => false,
    }
}

/// `subresultants_sylv(f, g, x)`.
pub fn subresultants_sylv(f: &V, g: &V, x: &V) -> Vec<V> {
    let (f, g, n, m) = match start(f, g, x) {
        Start::Done(v) => return v,
        Start::Go(f, g, n, m) => (f, g, n, m),
    };
    let s = sylvester(&f, &g, x, 1);
    let mut seq = vec![f, g];
    let (n, m) = (index(&n) as usize, index(&m) as usize);
    for j in (1..m).rev() {
        let mut sp = s.clone();
        sp.rows.drain(m + n - j..);
        sp.rows.drain(m - j..m);
        seq.push(from_dets(&mut sp, j, x));
    }
    seq.push(s.det());
    process_matrix_output(&seq, x)
}

/// The polynomial of the determinants of the first k - 1 columns and one of
/// the others.
fn from_dets(sp: &mut M, j: usize, x: &V) -> V {
    let k = sp.rows.len();
    let mut coeffs = Vec::new();
    for l in 0..=j {
        coeffs.push(to_expr(&sp.left_det(k)));
        sp.col_swap(k - 1, k + l);
    }
    as_expr(&poly_of_coeffs(coeffs, x))
}

fn to_expr(v: &V) -> Expr {
    match &v.0 {
        Obj::Expr(e) => e.clone(),
        o => eval::sympify_expr(o),
    }
}

/// `modified_subresultants_sylv(f, g, x)`.
pub fn modified_subresultants_sylv(f: &V, g: &V, x: &V) -> Vec<V> {
    let (f, g, n, m) = match start(f, g, x) {
        Start::Done(v) => return v,
        Start::Go(f, g, n, m) => (f, g, n, m),
    };
    let s = sylvester(&f, &g, x, 2);
    let mut seq = vec![f, g];
    let (n, m) = (index(&n) as usize, index(&m) as usize);
    for j in (1..m).rev() {
        let mut sp = s.clone();
        sp.rows.truncate(2 * n - 2 * j);
        seq.push(from_dets(&mut sp, j, x));
    }
    seq.push(s.det());
    process_matrix_output(&seq, x)
}

/// `res(f, g, x)`.
pub fn res(f: &V, g: &V, x: &V) -> V {
    if f.is(0) || g.is(0) {
        super::polyutils::polynomial_error("The resultant of 0 is not defined");
    }
    sylvester(f, g, x, 1).det()
}

/// `res_q(f, g, x)`.
pub fn res_q(f: &V, g: &V, x: &V) -> V {
    let (m, n) = (degree(f, x), degree(g, x));
    let sgn = || minus_one_to(&(&m * &n));
    if less(&m, &n) {
        return &sgn() * &res_q(g, f, x);
    }
    if n.is(0) {
        return g.pow(&m);
    }
    let r = polytools("rem", &[f, g, x]);
    if r.is(0) {
        return int(0);
    }
    let s = degree(&r, x);
    let l = lc(g, x);
    &(&sgn() * &l.pow(&(&m - &s))) * &res_q(g, &r, x)
}

/// `res_z(f, g, x)`.
pub fn res_z(f: &V, g: &V, x: &V) -> V {
    let (m, n) = (degree(f, x), degree(g, x));
    let sgn = || minus_one_to(&(&m * &n));
    if less(&m, &n) {
        return &sgn() * &res_z(g, f, x);
    }
    if n.is(0) {
        return g.pow(&m);
    }
    let r = polytools("prem", &[f, g, x]);
    if r.is(0) {
        return int(0);
    }
    let delta = &(&m - &n) + 1;
    let w = &sgn() * &res_z(g, &r, x);
    let s = degree(&r, x);
    let l = lc(g, x);
    let k = &(&(&delta * &n) - &m) + &s;
    polytools("quo", &[&w, &l.pow(&k), x])
}

/// `sign_seq(poly_seq, x)`.
pub fn sign_seq(seq: &[V], x: &V) -> Vec<V> {
    seq.iter().map(|p| sign(&lc(p, x))).collect()
}

/// `subresultants_bezout(p, q, x)`, or `modified_subresultants_bezout`.
pub fn subresultants_bezout(p: &V, q: &V, x: &V, modified: bool) -> Vec<V> {
    let (f, g, n, m) = match start(p, q, x) {
        Start::Done(v) => return v,
        Start::Go(f, g, n, m) => (f, g, n, m),
    };
    let lcf = (!modified).then(|| lc(&f, x).pow(&(&n - &m)));
    let b = bezout(&f, &g, x, true);
    let mut seq = vec![f, g];
    let (n, m) = (index(&n) as usize, index(&m) as usize);
    for j in (if n > m { 2 } else { 1 })..=n {
        let mut a = b.clone();
        a.rows.truncate(j);
        let mut coeffs = Vec::new();
        for k in j - 1..n {
            coeffs.push(to_expr(&a.left_det(j)));
            if k + 1 < n {
                a.col_swap(j - 1, k + 1);
            }
        }
        let p = poly_of_coeffs(coeffs, x);
        seq.push(match &lcf {
            None => as_expr(&p),
            Some(lcf) => {
                let sgn = if j * (j - 1) / 2 % 2 == 0 { 1 } else { -1 };
                &int(sgn) * &as_expr(&(&p / lcf))
            }
        });
    }
    process_matrix_output(&seq, x)
}

/// Drops a last element that is nan or 0.
fn without_nothing(mut seq: Vec<V>) -> Vec<V> {
    if seq.last().is_some_and(V::is_nothing) {
        seq.pop();
    }
    seq
}

/// `sturm_pg(p, q, x, method)`.
pub fn sturm_pg(p: &V, q: &V, x: &V, method: i64) -> Vec<V> {
    let (p, q, d0, mut d1) = match start(p, q, x) {
        Start::Done(v) => return v,
        Start::Go(p, q, d0, d1) => (p, q, d0, d1),
    };
    let flag = lc(&p, x).is_negative();
    let (p, q) = if flag { (-&p, -&q) } else { (p, q) };
    let lcf = lc(&p, x).pow(&(&d0 - &d1));
    let scaled = |a: &V, factor: &V| {
        let a = if method == 0 { &lcf * a } else { a.clone() };
        simplify(&(&a * &abs(factor)))
    };
    let (mut a0, mut a1) = (p, q);
    let mut seq = vec![a0.clone(), a1.clone()];
    let mut del0;
    let mut del1 = &d0 - &d1;
    let mut rho1 = lc(&a1, x);
    let mut rho2: Option<V> = None;
    let mut diff_old = int(0);
    let mut factor = int(0);
    loop {
        let a2 = -&rem_qq(&a0, &a1);
        let rho3 = lc(&a2, x);
        let d2 = degree(&a2, x);
        del0 = del1;
        let diff_new = &(&d1 - 1) - &d2;
        del1 = &d1 - &d2;
        let expo = &(&del0 + &del1) - &diff_new;
        match rho2 {
            None => factor = rho1.pow(&expo),
            Some(r2) => {
                factor = &(&r2.pow(&expo) * &rho1.pow(&diff_old)) * &factor;
                rho1 = r2;
            }
        }
        rho2 = Some(rho3);
        diff_old = diff_new;
        seq.push(scaled(&a2, &factor));
        if !d2.is_positive() {
            break;
        }
        (a0, a1, d1) = (a1, a2, d2);
    }
    if flag {
        seq = seq.iter().map(|v| -v).collect();
    }
    without_nothing(seq)
}

/// `sturm_q(p, q, x)`, or `euclid_q` (without the minus signs).
pub fn sturm_q(p: &V, q: &V, x: &V, euclid: bool) -> Vec<V> {
    let (p, q) = match start(p, q, x) {
        Start::Done(v) => return v,
        Start::Go(p, q, ..) => (p, q),
    };
    let flag = lc(&p, x).is_negative();
    let (mut a0, mut a1) = if flag { (-&p, -&q) } else { (p, q) };
    let mut seq = vec![a0.clone(), a1.clone()];
    loop {
        let r = rem_qq(&a0, &a1);
        let a2 = if euclid { r } else { -&r };
        let d2 = degree(&a2, x);
        seq.push(a2.clone());
        if !d2.is_positive() {
            break;
        }
        (a0, a1) = (a1, a2);
    }
    if flag {
        seq = seq.iter().map(|v| -v).collect();
    }
    without_nothing(seq)
}

/// A Euclidean sequence from a Sturmian one, or back: from the third on, two
/// elements change the sign and two do not.
fn change_signs(seq: &[V]) -> Vec<V> {
    seq.iter()
        .enumerate()
        .map(|(i, v)| if i >= 2 && i % 4 >= 2 { -v } else { v.clone() })
        .collect()
}

/// `sturm_amv(p, q, x, method)`.
pub fn sturm_amv(p: &V, q: &V, x: &V, method: i64) -> Vec<V> {
    let prs = euclid_amv(p, q, x);
    if prs.len() == 2 {
        return prs;
    }
    let lcf = abs(&leading(&prs, x));
    let mut seq = change_signs(&prs);
    if method == 0 && lcf.compare(Kind::Gt, 1) {
        for v in &mut seq[2..] {
            *v = simplify(&(&*v * &lcf));
        }
    }
    seq
}

/// `LC(s[0])**(degree(s[0], x) - degree(s[1], x))`.
fn leading(seq: &[V], x: &V) -> V {
    let d = &degree(&seq[0], x) - &degree(&seq[1], x);
    polytools("LC", &[&seq[0]]).pow(&d)
}

/// `euclid_pg(p, q, x)`.
pub fn euclid_pg(p: &V, q: &V, x: &V) -> Vec<V> {
    let prs = sturm_pg(p, q, x, 1);
    if prs.len() == 2 {
        return prs;
    }
    change_signs(&prs)
}

/// The remainders of `euclid_amv` and `subresultants_amv`, which divide by
/// what is known to be a factor.
struct Amv<'a> {
    x: &'a V,
    a0: V,
    a1: V,
    deg_dif_p1: V,
    c: V,
}

impl<'a> Amv<'a> {
    fn new(a0: V, a1: V, x: &'a V) -> Amv<'a> {
        let deg_dif_p1 = &(&degree(&a0, x) - &degree(&a1, x)) + 1;
        Amv {
            x,
            a0,
            a1,
            deg_dif_p1,
            c: int(-1),
        }
    }

    /// The next remainder; `d2` is the degree of `a1`.
    fn next(&mut self, d2: Option<&V>) -> V {
        let Some(d2) = d2 else {
            let r = rem_z(&self.a0, &self.a1, self.x);
            return &r / &abs(&minus_one_to(&self.deg_dif_p1));
        };
        let sigma0 = -&polytools("LC", &[&self.a0]);
        let d = &self.deg_dif_p1;
        self.c = &sigma0.pow(&(d - 1)) / &self.c.pow(&(d - 2));
        self.deg_dif_p1 = &(&degree(&self.a0, self.x) - d2) + 1;
        let r = rem_z(&self.a0, &self.a1, self.x);
        &r / &abs(&(&self.c.pow(&(&self.deg_dif_p1 - 1)) * &sigma0))
    }

    fn shift(&mut self, a2: &V) {
        self.a0 = std::mem::replace(&mut self.a1, a2.clone());
    }
}

/// `euclid_amv(f, g, x)`.
pub fn euclid_amv(f: &V, g: &V, x: &V) -> Vec<V> {
    let (f, g) = match start(f, g, x) {
        Start::Done(v) => return v,
        Start::Go(f, g, ..) => (f, g),
    };
    let mut seq = vec![f.clone(), g.clone()];
    let mut state = Amv::new(f, g, x);
    let mut a2 = state.next(None);
    loop {
        seq.push(a2.clone());
        let d2 = degree(&a2, x);
        if !d2.compare(Kind::GtE, 1) {
            break;
        }
        state.shift(&a2);
        a2 = state.next(Some(&d2));
    }
    without_nothing(seq)
}

/// `modified_subresultants_pg(p, q, x)`.
pub fn modified_subresultants_pg(p: &V, q: &V, x: &V) -> Vec<V> {
    let (p, q, d0, mut d1) = match start(p, q, x) {
        Start::Done(v) => return v,
        Start::Go(p, q, d0, d1) => (p, q, d0, d1),
    };
    let (mut a0, mut a1) = (p.clone(), q.clone());
    let mut seq = vec![p.clone(), q];
    let mut del0;
    let mut del1 = &d0 - &d1;
    let degdif = del1.clone();
    let rho_1 = polytools("LC", &[&a0]);
    let first_sign = sign(&lc(&a0, x));
    let mut rho1 = lc(&a1, x);
    let mut signs = vec![sign(&rho1)];
    let mut p_list = vec![degdif.clone()];
    // (-1)**(1 + ... + p) for each p
    let triangle = |p: &V| &(p * &(p + 1)) / &expr(Expr::integer(2));
    let mut u_list = vec![triangle(&p_list[0])];
    let mut v = &int(0) + &p_list[0];
    let mut rho2: Option<V> = None;
    let mut diff_old = int(0);
    let mut factor = int(0);
    loop {
        let a2 = -&rem_qq(&a0, &a1);
        let rho3 = lc(&a2, x);
        let d2 = degree(&a2, x);
        del0 = del1;
        let diff_new = &(&d1 - 1) - &d2;
        del1 = &d1 - &d2;
        let expo = &(&del0 + &del1) - &diff_new;
        match rho2 {
            None => factor = rho1.pow(&expo),
            Some(r2) => {
                factor = &(&r2.pow(&expo) * &rho1.pow(&diff_old)) * &factor;
                rho1 = r2;
            }
        }
        rho2 = Some(rho3.clone());
        p_list.push(&int(1) + &diff_new);
        let num = u_list.iter().fold(int(1), |num, u| &num * &minus_one_to(u));
        let num = &num * &minus_one_to(&v);
        let last = signs.len() - 1;
        let regular = diff_new.is(0);
        let mut den = int(1);
        for (k, sgn) in signs.iter().enumerate() {
            if k < last || regular {
                den = &den * &sgn.pow(&(&p_list[k] + &p_list[k + 1]));
            }
        }
        den = &den * &first_sign;
        if !regular {
            let expo = &(&p_list[last] + &p_list[last + 1]) - &diff_new;
            den = &den * &signs[last].pow(&expo);
        }
        let value = simplify(&(&(&rho_1.pow(&degdif) * &a2) * &abs(&factor)));
        seq.push(if sign(&(&num / &den)).is_positive() {
            value
        } else {
            -&value
        });
        diff_old = diff_new;
        if !d2.is_positive() {
            break;
        }
        signs.push(sign(&rho3));
        let newest = &p_list[p_list.len() - 1];
        u_list.push(triangle(newest));
        v = &v + newest;
        (a0, a1, d1) = (a1, a2, d2);
    }
    let mut seq = without_nothing(seq);
    if polytools("LC", &[&p]).is_negative() {
        for v in &mut seq[2..] {
            *v = simplify(&(&*v * -1));
        }
    }
    seq
}

/// The signs of the determinants that a sequence belongs to: whether
/// `(-1)**(j*(j - 1)/2)` is negative.
fn determinant_signs(seq: &[V], x: &V) -> Vec<bool> {
    let degrees: Vec<V> = seq.iter().map(|p| degree(&poly(p, x), x)).collect();
    degrees[1..degrees.len() - 1]
        .iter()
        .map(|m| {
            let j = &degrees[0] - &(m - 1);
            let e = &(&j * &(&j - 1)) / &expr(Expr::integer(2));
            sign(&minus_one_to(&e)).is(-1)
        })
        .collect()
}

/// `subresultants_pg(p, q, x)`.
pub fn subresultants_pg(p: &V, q: &V, x: &V) -> Vec<V> {
    let mut seq = modified_subresultants_pg(p, q, x);
    if seq.len() == 2 {
        return seq;
    }
    let lcf = leading(&seq, x);
    let signs = determinant_signs(&seq, x);
    for (v, minus) in seq[2..].iter_mut().zip(signs) {
        *v = if minus { &-&*v / &lcf } else { &*v / &lcf };
    }
    seq
}

/// `modified_subresultants_amv(p, q, x)`.
pub fn modified_subresultants_amv(p: &V, q: &V, x: &V) -> Vec<V> {
    let mut seq = subresultants_amv(p, q, x);
    if seq.len() == 2 {
        return seq;
    }
    let lcf = leading(&seq, x);
    let signs = determinant_signs(&seq, x);
    for (v, minus) in seq[2..].iter_mut().zip(signs) {
        *v = simplify(&if minus { &-&*v * &lcf } else { &*v * &lcf });
    }
    seq
}

/// `v % 2 == 1` for a degree or a difference of degrees; -oo has no such
/// remainder.
fn is_odd(v: &V) -> bool {
    v.small().is_some_and(|n| n.rem_euclid(2) == 1)
}

/// `subresultants_amv_q(p, q, x)`.
pub fn subresultants_amv_q(p: &V, q: &V, x: &V) -> Vec<V> {
    let (p, q, d0, mut d1) = match start(p, q, x) {
        Start::Done(v) => return v,
        Start::Go(p, q, d0, d1) => (p, q, d0, d1),
    };
    let (mut a0, mut a1) = (p.clone(), q.clone());
    let mut seq = vec![p, q];
    let mut sigma1 = lc(&a1, x);
    let mut p0 = &d0 - &d1;
    let mut odd = i64::from(is_odd(&p0));
    let mut p_odd_index_sum = int(0);
    let mut factor = int(1);
    let mut i = 0;
    loop {
        i += 1;
        let a2 = rem_qq(&a0, &a1);
        let sigma2 = lc(&a2, x);
        let d2 = degree(&a2, x);
        let p1 = &d1 - &d2;
        let phi = expr(Expr::integer((odd + 1) / 2));
        let psi = &(&int(i) + &phi) + &p_odd_index_sum;
        factor = &sigma1.pow(&(&p0 + 1)) * &factor;
        let num = minus_one_to(&psi);
        let den = sign(&factor);
        let value = method(&(&a2 * &abs(&factor)), "expand");
        let value = simplify(&value);
        seq.push(if sign(&(&num / &den)).is_positive() {
            value
        } else {
            -&value
        });
        if (&p1 - 1).is_positive() {
            factor = &factor * &sigma1.pow(&(&p1 - 1));
        }
        if !d2.is_positive() {
            break;
        }
        (a0, a1, d1) = (a1, a2, d2);
        odd += i64::from(is_odd(&p1));
        if i % 2 == 1 {
            p_odd_index_sum = &p_odd_index_sum + &p1;
        }
        p0 = p1;
        sigma1 = sigma2;
    }
    without_nothing(seq)
}

/// `compute_sign(base, expo)`: the sign of `base**expo`.
pub fn compute_sign(base: &V, expo: &V) -> V {
    let sb = sign(base);
    if sb.is(1) {
        return int(1);
    }
    let pe = V(eval::binop(Kind::Mod, &expo.0, &int(2).0));
    if pe.is(0) { -&sb } else { sb }
}

/// Whether `p` and `q` are univariate polynomials in the same symbol.
fn same_univariate(p: &V, q: &V) -> bool {
    let of = |p: &V| match method(p, "as_poly").0 {
        Obj::Expr(e) if Poly::of(&e).is_some() => Poly::of(&e).expect("a Poly").clone(),
        _ => raise(
            ErrorKind::AttributeError,
            "'NoneType' object has no attribute 'is_univariate'",
        ),
    };
    let p = of(p);
    p.gens.len() == 1 && {
        let q = of(q);
        q.gens.len() == 1 && p.gens == q.gens
    }
}

/// `f` times the power of `Abs(LC(q, x))` that lets `q` divide it over ZZ.
fn prepared(p: &V, q: &V, x: &V) -> V {
    let delta = &(&degree(p, x) - &degree(q, x)) + 1;
    &abs(&lc(q, x)).pow(&delta) * p
}

/// `rem_z(p, q, x)`.
pub fn rem_z(p: &V, q: &V, x: &V) -> V {
    if same_univariate(p, q) {
        polytools("rem", &[&prepared(p, q, x), q, x])
    } else {
        polytools("prem", &[p, q, x])
    }
}

/// `quo_z(p, q, x)`.
pub fn quo_z(p: &V, q: &V, x: &V) -> V {
    if same_univariate(p, q) {
        polytools("quo", &[&prepared(p, q, x), q, x])
    } else {
        polytools("pquo", &[p, q, x])
    }
}

/// `subresultants_amv(f, g, x)`.
pub fn subresultants_amv(f: &V, g: &V, x: &V) -> Vec<V> {
    let (f, g, mut d1) = match start(f, g, x) {
        Start::Done(v) => return v,
        Start::Go(f, g, _, d1) => (f, g, d1),
    };
    let mut seq = vec![f.clone(), g.clone()];
    let mut state = Amv::new(f, g, x);
    let mut sigma1 = lc(&state.a1, x);
    let mut p0 = &state.deg_dif_p1 - 1;
    let mut odd = i64::from(is_odd(&p0));
    let mut p_odd_index_sum = int(0);
    let mut sgn_den: Option<V> = None;
    let mut i = 1;
    let mut a2 = state.next(None);
    loop {
        let phi = expr(Expr::integer((odd + 1) / 2));
        let sigma2 = lc(&a2, x);
        let d2 = degree(&a2, x);
        let p1 = &d1 - &d2;
        let new = compute_sign(&sigma1, &(&p0 + 1));
        let mut den = match &sgn_den {
            None => new,
            Some(old) => &new * old,
        };
        let psi = &(&int(i) + &phi) + &p_odd_index_sum;
        let num = minus_one_to(&psi);
        seq.push(if sign(&(&num / &den)).is_positive() {
            a2.clone()
        } else {
            -&a2
        });
        odd += i64::from(is_odd(&p1));
        if (&p1 - 1).is_positive() {
            den = &den * &compute_sign(&sigma1, &(&p1 - 1));
        }
        if !d2.compare(Kind::GtE, 1) {
            break;
        }
        sgn_den = Some(den);
        if i % 2 == 1 {
            p_odd_index_sum = &p_odd_index_sum + &p1;
        }
        state.shift(&a2);
        i += 1;
        a2 = state.next(Some(&d2));
        d1 = d2;
        p0 = p1;
        sigma1 = sigma2;
    }
    without_nothing(seq)
}

/// `correct_sign(deg_f, deg_g, s1, rdel, cdel)`.
pub fn correct_sign(deg_f: i64, s1: &M, rdel: i64, cdel: i64) -> V {
    let mut m = s1.clone();
    let rows = m.rows.len() as i64;
    for i in (rows - deg_f - rdel..rows - deg_f).rev() {
        m.row_del(i);
    }
    let rows = m.rows.len() as i64;
    for i in (rows - rdel..rows).rev() {
        m.row_del(i);
    }
    let rows = m.rows.len();
    for _ in 0..cdel {
        if rows == 0 || rows > m.cols {
            not_ported("col_del with this index");
        }
        for r in &mut m.rows {
            r.remove(rows - 1);
        }
        m.cols -= 1;
    }
    let k = rows.min(m.cols);
    m.left_det(k)
}

/// `subresultants_rem(p, q, x)`.
pub fn subresultants_rem(p: &V, q: &V, x: &V) -> Vec<V> {
    let (f, g, n, mut deg_g) = match start(p, q, x) {
        Start::Done(v) => return v,
        Start::Go(f, g, n, m) => (f, g, n, m),
    };
    let s1 = sylvester(&f, &g, x, 1);
    let mut seq = vec![f, g];
    // (not the exchanged ones)
    let (mut p, mut q) = (p.clone(), q.clone());
    while deg_g.is_positive() {
        let r = polytools("rem", &[&p, &q, x]);
        let d = degree(&r, x);
        if d.is_negative() {
            return seq;
        }
        let exp_deg = index(&deg_g) - 1;
        let sign_value = correct_sign(index(&n), &s1, exp_deg, exp_deg - index(&d));
        let r = simplify(&(&(&r / &lc(&r, x)) * &sign_value));
        seq.push(r.clone());
        deg_g = d;
        (p, q) = (q, r);
    }
    without_nothing(seq)
}

/// `pivot(M, i, j)`.
pub fn pivot(m: &M, i: usize, j: usize) -> M {
    let mut a = m.clone();
    if i >= a.rows.len() || j >= a.cols {
        not_ported("pivot out of the matrix");
    }
    let of = |e: &Expr| expr(e.clone());
    for r in i + 1..a.rows.len() {
        if a.rows[r][j] == s::zero() {
            continue;
        }
        for c in j + 1..a.cols {
            let x = &of(&a.rows[i][j]) * &of(&a.rows[r][c]);
            let y = &of(&a.rows[i][c]) * &of(&a.rows[r][j]);
            a.rows[r][c] = to_expr(&(&x - &y));
        }
        a.rows[r][j] = s::zero();
    }
    a
}

/// `rotate_r(L, k)` of the items of a list or of a matrix.
pub fn rotate_r<T: Clone>(l: &[T], k: i64) -> Vec<T> {
    let mut l = l.to_vec();
    if !l.is_empty() {
        let n = k.max(0) as usize % l.len();
        l.rotate_right(n);
    }
    l
}

/// `rotate_l(L, k)`; the first item goes before the last one, not behind it.
pub fn rotate_l<T: Clone>(l: &[T], k: i64) -> Vec<T> {
    let mut l = l.to_vec();
    for _ in 0..k {
        if l.is_empty() {
            break;
        }
        let first = l.remove(0);
        l.insert(l.len().saturating_sub(1), first);
    }
    l
}

/// `row2poly(row, deg, x)`.
pub fn row2poly(row: &[Expr], deg: i64, x: &V) -> V {
    let out = || -> ! { raise(ErrorKind::IndexError, "Index out of range") };
    let Some(k) = row.iter().position(|e| *e != s::zero()) else {
        out()
    };
    let mut coeffs = Vec::new();
    for j in 0..=deg {
        let at = k + j as usize;
        if at <= row.len() {
            coeffs.push(row.get(at).cloned().unwrap_or_else(|| out()));
        }
    }
    poly_of_coeffs(coeffs, x)
}

/// `create_ma(deg_f, deg_g, row1, row2, col_num)` for `deg_f >= deg_g`.
pub fn create_ma(deg_f: i64, deg_g: i64, row1: &[Expr], row2: &[Expr], cols: usize) -> M {
    if deg_g > deg_f {
        not_ported("create_ma with reversed degrees, which prints");
    }
    let mut m = M::zeros((deg_f - deg_g + 2) as usize, cols);
    for i in 0..=deg_f - deg_g {
        m.set_row(i, rotate_r(row1, i));
    }
    m.set_row(deg_f - deg_g + 1, row2.to_vec());
    m
}

/// `find_degree(M, deg_f)`.
pub fn find_degree(m: &M, deg_f: i64) -> Option<i64> {
    let last = m.rows.last().expect("a row");
    let zeros = last.iter().position(|e| *e != s::zero())?;
    Some((deg_f - zeros as i64).max(0))
}

/// `Poly(f, x, domain=QQ).all_coeffs()` with zeros behind.
fn first_row(f: &V, x: &V, cols: usize) -> Vec<Expr> {
    let mut row = all_coeffs(&poly_with(f.0.clone(), x, over_qq()));
    if row.len() < cols {
        row.resize(cols, s::zero());
    }
    row
}

/// `subresultants_vv(p, q, x, method)`; a method other than 0 prints a
/// matrix.
pub fn subresultants_vv(p: &V, q: &V, x: &V, method: i64) -> Vec<V> {
    let (f, g, n, m) = match start(p, q, x) {
        Start::Done(v) => return v,
        Start::Go(f, g, n, m) => (f, g, n, m),
    };
    if method != 0 {
        not_ported("subresultants_vv that prints the matrix");
    }
    let (n, m) = (index(&n), index(&m));
    let (mut deg_f, mut deg_g) = (n, m);
    let s1 = sylvester(&f, &g, x, 1);
    // (only the rows of this one that are set could tell)
    let mut s2 = sylvester(&f, &g, x, 2);
    let cols = 2 * n as usize;
    let mut row0 = first_row(&f, x, cols);
    let mut row1 = first_row(&g, x, cols);
    let mut seq = vec![f, g];
    let mut r = 2;
    let gap = deg_f - deg_g;
    if gap > 1 {
        r = 1;
        for i in 0..gap - 1 {
            s2.set_row(r + i, rotate_r(&row0, i + 1));
        }
        r += gap - 1;
        for i in 0..gap {
            s2.set_row(r + i, rotate_r(&row1, r + i));
        }
        r += gap;
    }
    if gap == 0 {
        r = 0;
    }
    while deg_g > 0 {
        let mut a = create_ma(deg_f, deg_g, &row1, &row0, cols);
        for i in 0..=(deg_f - deg_g) as usize {
            a = pivot(&a, i, i);
        }
        let Some(d) = find_degree(&a, deg_f) else {
            break;
        };
        let last = a.rows.last().expect("a row").clone();
        let exp_deg = deg_g - 1;
        let sign_value = correct_sign(n, &s1, exp_deg, exp_deg - d);
        let p = row2poly(&last, d, x);
        let temp2 = lc(&p, x);
        let p = simplify(&(&(&p / &temp2) * &sign_value));
        row0 = a.rows[0].clone();
        for i in 0..deg_g - d {
            s2.set_row(r + i, rotate_r(&row0, r + i));
        }
        r += deg_g - d;
        row1 = rotate_l(&last, deg_f - d)
            .iter()
            .map(|e| to_expr(&(&(&expr(e.clone()) / &temp2) * &sign_value)))
            .collect();
        for i in 0..deg_g - d {
            s2.set_row(r + i, rotate_r(&row1, r + i));
        }
        r += deg_g - d;
        (deg_f, deg_g) = (deg_g, d);
        seq.push(p);
    }
    seq
}

/// `subresultants_vv_2(p, q, x)`.
pub fn subresultants_vv_2(p: &V, q: &V, x: &V) -> Vec<V> {
    let (f, g, n, m) = match start(p, q, x) {
        Start::Done(v) => return v,
        Start::Go(f, g, n, m) => (f, g, n, m),
    };
    let (n, m) = (index(&n), index(&m));
    let (mut deg_f, mut deg_g) = (n, m);
    let s1 = sylvester(&f, &g, x, 1);
    let cols = 2 * n as usize;
    let mut row0 = first_row(&f, x, cols);
    let mut row1 = first_row(&g, x, cols);
    let mut seq = vec![f, g];
    while deg_g > 0 {
        let mut a = create_ma(deg_f, deg_g, &row1, &row0, cols);
        for i in 0..=(deg_f - deg_g) as usize {
            a = pivot(&a, i, i);
        }
        let Some(d) = find_degree(&a, deg_f) else {
            return seq;
        };
        let exp_deg = deg_g - 1;
        let sign_value = correct_sign(n, &s1, exp_deg, exp_deg - d);
        let p = row2poly(a.rows.last().expect("a row"), d, x);
        let p = simplify(&(&(&p / &lc(&p, x)) * &sign_value));
        seq.push(p.clone());
        (deg_f, deg_g) = (deg_g, d);
        row0 = std::mem::replace(&mut row1, first_row(&p, x, cols));
    }
    seq
}
