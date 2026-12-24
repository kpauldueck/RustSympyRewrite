//! `sympy.core.numbers.AlgebraicNumber`: a number as a polynomial in the
//! root of a minimal polynomial.
//!
//! The node's args are `(root, Tuple(*coeffs))` and the alias, if there is
//! one. What they leave out is in [`AlgebraicNumber`].

use std::sync::{Arc, OnceLock};

use rsympy_num::Rational;
use rsympy_poly::densebasic::dup_strip;
use rsympy_poly::{Dom, El};

use crate::containers::tuple;
use crate::error::{ErrorKind, raise};
use crate::expr::{Data, Expr};
use crate::functions::Hints;
use crate::generated::ClassId as C;
use crate::symbol::{dummy, symbol};

use super::dmp::DMP;
use super::domains::{from_sympy, to_sympy};
use super::numberfields::{minimal_poly, same_root};
use super::poly::Poly;
use super::rootoftools::{Which, get_roots};

/// The attributes of an `AlgebraicNumber` that its args do not give.
#[derive(Clone, Debug)]
pub struct AlgebraicNumber {
    /// The number as a polynomial in the root.
    pub rep: DMP,
    /// The minimal polynomial of the root.
    pub minpoly: Poly,
    /// The minimal polynomial of the number itself, once it is known.
    pub own_minpoly: OnceLock<Poly>,
}

// (`==` looks at the args only)
impl PartialEq for AlgebraicNumber {
    fn eq(&self, _: &AlgebraicNumber) -> bool {
        true
    }
}

impl Eq for AlgebraicNumber {}

impl std::hash::Hash for AlgebraicNumber {
    fn hash<H: std::hash::Hasher>(&self, _: &mut H) {}
}

/// The first argument of `AlgebraicNumber(expr, coeffs, alias)`.
pub enum Source<'a> {
    Expr(&'a Expr),
    /// `(minpoly, root)`.
    Pair(&'a Poly, &'a Expr),
}

/// The second argument.
pub enum Coeffs<'a> {
    None,
    Exprs(&'a [Expr]),
    /// An `ANP`.
    Anp(&'a [El]),
}

/// `minimal_polynomial(e, polys=True)`.
pub fn pure_minpoly(e: &Expr) -> Poly {
    let x = dummy(Some("x"), &[]);
    let p = minimal_poly(e, &x, true, None);
    Poly { pure: true, ..p }
}

fn one_zero() -> Vec<El> {
    let q = |n: i64| El::Rat(Rational::from_int(n.into()));
    vec![q(1), q(0)]
}

/// `AlgebraicNumber(expr, coeffs, alias, gen=gen)`.
pub fn new(expr: Source, coeffs: Coeffs, alias: Option<&Expr>, gen_: Option<&Expr>) -> Expr {
    let mut rep0 = None;
    let mut alias0 = None;
    let (minpoly, root) = match expr {
        Source::Pair(p, root) => (p.clone(), root.clone()),
        Source::Expr(e) => match of(e) {
            Some(a) => {
                rep0 = Some(&a.rep);
                alias0 = e.args().get(2);
                (a.minpoly.clone(), e.arg(0).clone())
            }
            None => {
                let p = match gen_ {
                    Some(x) => minimal_poly(e, x, true, None),
                    None => pure_minpoly(e),
                };
                (p, e.clone())
            }
        },
    };
    let dom = minpoly.dom().clone();
    let dmp = |v: Vec<El>| DMP::new(dup_strip(v), &dom, 0);
    let (mut rep, mut scoeffs) = match coeffs {
        Coeffs::None => {
            let v = one_zero();
            let v = v.iter().map(|c| dom.convert(c, &Dom::QQ)).collect();
            (dmp(v), vec![Expr::integer(1), Expr::integer(0)])
        }
        Coeffs::Exprs(v) => (
            dmp(v.iter().map(|c| from_sympy(&dom, c)).collect()),
            v.to_vec(),
        ),
        Coeffs::Anp(v) => (
            dmp(v.iter().map(|c| dom.convert(c, &Dom::QQ)).collect()),
            v.iter().map(|c| to_sympy(&Dom::QQ, c)).collect(),
        ),
    };
    if let Some(rep0) = rep0 {
        rep = rep.compose(rep0);
        if dom.is_composite() && !rep.rep.is_empty() {
            // (`Tuple(*rep.to_list())` does not sympify such elements)
            raise(
                ErrorKind::SympifyError,
                to_sympy(&dom, &rep.rep[0]).to_string(),
            );
        }
        scoeffs = rep.rep.iter().map(|c| to_sympy(&dom, c)).collect();
    }
    if rep.degree(0) >= minpoly.rep.degree(0) {
        rep = rep.rem(&minpoly.rep);
    }
    make(rep, minpoly, root, scoeffs, alias.or(alias0).cloned())
}

/// `AlgebraicNumber(root, coeffs)` with these coefficients in the powers of
/// `root` itself, whatever that is.
pub(crate) fn plain(root: &Expr, coeffs: &[Expr]) -> Expr {
    let p = pure_minpoly(root);
    new(Source::Pair(&p, root), Coeffs::Exprs(coeffs), None, None)
}

fn make(rep: DMP, minpoly: Poly, root: Expr, coeffs: Vec<Expr>, alias: Option<Expr>) -> Expr {
    let mut args = vec![root, tuple(coeffs)];
    args.extend(alias);
    let a = AlgebraicNumber {
        rep,
        minpoly,
        own_minpoly: OnceLock::new(),
    };
    with_args(a, args)
}

/// The number with these args.
pub(crate) fn with_args(a: AlgebraicNumber, args: Vec<Expr>) -> Expr {
    Expr::make(C::AlgebraicNumber, Data::Algebraic(Arc::new(a)), args)
}

/// The alias as a symbol, which may be given by its name.
pub fn alias_symbol(e: &Expr) -> Expr {
    match e.name() {
        Some(name) if !e.is_Symbol() => symbol(name),
        _ => e.clone(),
    }
}

/// `AlgebraicNumber(*args)`, for a node's own args.
pub fn from_args(args: &[Expr]) -> Expr {
    let coeffs = match args.get(1) {
        Some(v) => Coeffs::Exprs(v.args()),
        None => Coeffs::None,
    };
    let Some(first) = args.first() else {
        raise(
            ErrorKind::TypeError,
            "AlgebraicNumber.__new__() missing 1 required positional argument: 'expr'",
        )
    };
    new(Source::Expr(first), coeffs, args.get(2), None)
}

/// The attributes of the number that a node is.
pub fn of(e: &Expr) -> Option<&AlgebraicNumber> {
    match e.data() {
        Data::Algebraic(a) => Some(a),
        _ => None,
    }
}

/// An `AlgebraicNumber` with its node.
#[derive(Clone, Copy)]
pub struct Number<'a> {
    pub node: &'a Expr,
    pub data: &'a AlgebraicNumber,
}

/// The `AlgebraicNumber` that a node is.
pub fn number(e: &Expr) -> Option<Number<'_>> {
    of(e).map(|data| Number { node: e, data })
}

/// `e` as an `AlgebraicNumber`, made one if it is none.
fn given(e: &Expr) -> Expr {
    match of(e) {
        Some(_) => e.clone(),
        None => new(Source::Expr(e), Coeffs::None, None, None),
    }
}

fn num(e: &Expr) -> Number<'_> {
    number(e).expect("an AlgebraicNumber")
}

impl Number<'_> {
    pub fn root(&self) -> &Expr {
        self.node.arg(0)
    }

    pub fn alias(&self) -> Option<&Expr> {
        self.node.args().get(2)
    }

    /// `a.as_poly(x)`.
    pub fn as_poly(&self, x: Option<&Expr>) -> Poly {
        let rep = self.data.rep.clone();
        match x.or(self.alias()) {
            Some(x) => Poly::new(rep, vec![x.clone()]),
            None => Poly {
                pure: true,
                ..Poly::new(rep, vec![dummy(Some("x"), &[])])
            },
        }
    }

    /// `a.as_expr(x)`.
    pub fn as_expr(&self, x: Option<&Expr>) -> Expr {
        let e = self.as_poly(Some(x.unwrap_or(self.root()))).as_expr();
        e.expand(true, &Hints::default())
    }

    /// What the printers print.
    pub fn printed(&self) -> Expr {
        match self.alias() {
            Some(_) => self.as_poly(None).as_expr(),
            None => self.as_expr(None),
        }
    }

    pub fn coeffs(&self) -> Vec<Expr> {
        let v = self.data.rep.rep.iter();
        let mut v: Vec<Expr> = v.map(|c| to_sympy(&self.data.rep.dom, c)).collect();
        if v.is_empty() {
            v.push(Expr::integer(0));
        }
        v
    }

    pub fn native_coeffs(&self) -> Vec<El> {
        match self.data.rep.rep.is_empty() {
            true => vec![self.data.rep.dom.zero()],
            false => self.data.rep.rep.clone(),
        }
    }

    pub fn is_primitive_element(&self) -> bool {
        let c = self.coeffs();
        // Second case occurs if self.minpoly is linear
        c == [Expr::integer(1), Expr::integer(0)] || c == [self.root().clone()]
    }

    /// `a.field_element(coeffs)`.
    pub fn field_element(&self, coeffs: Coeffs) -> Expr {
        let of = Source::Pair(&self.data.minpoly, self.root());
        new(of, coeffs, self.alias(), None)
    }

    pub fn primitive_element(&self) -> Expr {
        match self.is_primitive_element() {
            true => self.node.clone(),
            false => self.field_element(Coeffs::Exprs(&[Expr::integer(1), Expr::integer(0)])),
        }
    }

    pub fn minpoly_of_element(&self) -> Poly {
        let own = self.data.own_minpoly.get_or_init(|| {
            if self.is_primitive_element() {
                return self.data.minpoly.clone();
            }
            pure_minpoly(&self.as_expr(Some(&self.primitive_element())))
        });
        own.clone()
    }

    /// `a.to_root(radicals, minpoly)`; `None` where no root is found.
    pub fn to_root(&self, radicals: bool, minpoly: Option<&Poly>) -> Option<Expr> {
        if self.is_primitive_element() && of(self.root()).is_none() {
            return Some(self.root().clone());
        }
        let m = minpoly
            .cloned()
            .unwrap_or_else(|| self.minpoly_of_element());
        let roots = get_roots(Which::All, &m, radicals);
        if let [r] = roots.as_slice() {
            return Some(r.clone());
        }
        let e = self.as_expr(None);
        roots.into_iter().find(|b| same_root(&m, b, &e))
    }

    pub fn to_primitive_element(&self, radicals: bool) -> Expr {
        if self.is_primitive_element() {
            return self.node.clone();
        }
        let m = self.minpoly_of_element();
        let Some(r) = self.to_root(radicals, None) else {
            // `sympify(None)` as the root
            crate::error::not_ported("AlgebraicNumber.to_primitive_element without a root")
        };
        new(Source::Pair(&m, &r), Coeffs::None, None, None)
    }

    pub fn to_algebraic_integer(&self) -> Expr {
        let f = &self.data.minpoly;
        let lc = f.lc();
        if lc == Expr::integer(1) {
            return self.node.clone();
        }
        let n = f.degree(0).unwrap_or(0);
        let coeff = crate::ops::pow(&lc, &Expr::integer(n - 1));
        let x = f.generator();
        let scaled = Poly::from_basic(&(x / &lc), &super::options::Options::default());
        let poly = f.compose(&scaled);
        let minpoly = poly.mul_ground_expr(&coeff);
        let root = &lc * self.root();
        let coeffs = self.coeffs();
        new(
            Source::Pair(&minpoly, &root),
            Coeffs::Exprs(&coeffs),
            None,
            None,
        )
    }

    /// `a._eval_simplify(measure=measure, ratio=ratio)`; `simpler` tells
    /// whether its first argument is simpler than the second.
    pub fn eval_simplify(&self, simpler: impl Fn(&Expr, &Expr) -> bool) -> Expr {
        for r in get_roots(Which::All, &self.data.minpoly, true) {
            if r.is_cls(C::ComplexRootOf) {
                continue;
            }
            let x = dummy(Some("x"), &[]);
            let m = super::numberfields::minimal_polynomial(&(self.root() - &r), &x, true, None);
            // use the matching root if it's simpler
            if m.is_Symbol() && simpler(&r, self.root()) {
                return new(Source::Expr(&r), Coeffs::None, None, None);
            }
        }
        self.node.clone()
    }

    /// Whether `AlgebraicNumber(root, coeffs)` makes the same number, all
    /// attributes included.
    pub(crate) fn is_plain(&self) -> bool {
        let m = &self.data.minpoly;
        let integral = |c: &El| matches!(c, El::Rat(q) if q.is_integer());
        self.alias().is_none()
            && self.data.own_minpoly.get().is_none()
            && self.node.arg(1).args() == self.coeffs()
            && m.pure
            && m.generator().is_Dummy()
            && m.dom().is_qq()
            && m.rep.rep.iter().all(integral)
            && m.rep.is_primitive()
            && matches!(m.rep.lc(), El::Rat(q) if q.numer().is_positive())
    }
}

// ---------------------------------------------------------------------------
// sympy.polys.numberfields.subfield

/// `is_isomorphism_possible(a, b)`.
pub fn is_isomorphism_possible(a: &Expr, b: &Expr) -> bool {
    use rsympy_num::Int;
    let (f, g) = (&num(a).data.minpoly, &num(b).data.minpoly);
    let n = f.degree(0).unwrap_or(0);
    let m = g.degree(0).unwrap_or(0);
    if m % n != 0 {
        return false;
    }
    if n == m {
        return true;
    }
    let discriminant = |f: &Poly| {
        let d = f.discriminant().as_expr();
        d.as_int().cloned().unwrap_or_else(|| {
            crate::error::not_ported("is_isomorphism_possible: a discriminant that is no integer")
        })
    };
    let (da, db) = (discriminant(f), discriminant(g));
    let k = m / n;
    let modulo = |a: &Int, m: &Int| a.div_mod(m).expect("a prime power").1;
    let half = db.div_mod(&Int::from(2)).expect("two").0;
    let mut p = Int::from(2);
    loop {
        let power = p.pow(k as u64);
        if power > half {
            return true;
        }
        let odd = !modulo(&modulo(&da, &p), &Int::from(2)).is_zero();
        if odd && modulo(&db, &power).is_zero() {
            return false;
        }
        p = rsympy_ntheory::nextprime(&p);
    }
}

/// `field_isomorphism_pslq(a, b)`: `b`'s coefficients of `a`.
pub fn field_isomorphism_pslq(a: &Expr, b: &Expr) -> Option<Vec<Expr>> {
    use rsympy_mpf::ctx::{self, Value};
    let (a, b) = (num(a), num(b));
    let real = |e: &Expr| e.is_real() == Some(true);
    if !real(a.root()) || !real(b.root()) {
        raise(
            ErrorKind::NotImplementedError,
            "PSLQ doesn't support complex coefficients",
        );
    }
    let f = &a.data.minpoly;
    let g = b
        .data
        .minpoly
        .replace(b.data.minpoly.generator(), f.generator());
    let m = g.degree(0).unwrap_or(0);
    let mut n = 100;
    let mut previous = None;
    for _ in 1..5 {
        let value = |e: &Expr| crate::evalf::evalf(e, n);
        let (x, y) = (value(a.root()), value(b.root()));
        let mut basis = vec![Expr::integer(1), y.clone()];
        basis.extend((2..m).map(|i| crate::ops::pow(&y, &Expr::integer(i))));
        basis.push(-x);
        let coeffs = ctx::workdps(n, || {
            let v: Vec<Value> = basis
                .iter()
                .map(|e| match e.as_float() {
                    Some((m, _)) => Value::Mpf(m.clone()),
                    None => match e.as_int() {
                        Some(n) => ctx::convert_int(n),
                        None => crate::error::not_ported("a root that evalf leaves"),
                    },
                })
                .collect();
            rsympy_mpf::identification::pslq(&v, None, 10_i64.pow(10), 1000)
                .unwrap_or_else(|e| crate::error::raise_ctx(e))
        });
        // PSLQ can't find an integer linear combination, or increasing
        // precision didn't produce anything new. Give up.
        let coeffs = coeffs.filter(|c| previous.as_ref() != Some(c))?;
        previous = Some(coeffs.clone());
        // c0 + c1*B + c2*B^2 + ... + cm-1*B^(m-1) - cm*A ~ 0
        let (last, first) = coeffs.split_last().expect("two at least");
        let mut row: Vec<Expr> = first
            .iter()
            .map(|c| Expr::rational(c.clone(), last.clone()))
            .collect();
        // Throw away leading zeros.
        while row.last().is_some_and(|c| !c.truthy()) {
            row.pop();
        }
        row.reverse();
        let rep = row.iter().map(|c| from_sympy(&Dom::QQ, c)).collect();
        let h = Poly::new(DMP::new(rep, &Dom::QQ, 0), vec![f.generator().clone()]);
        // We only have A ~ h(B). We must check whether the relation is exact.
        let zero = f.set_domain(&Dom::QQ).compose(&h).rem(&g, true);
        if zero.rep.is_zero() {
            return Some(row);
        }
        n *= 2;
    }
    None
}

/// `field_isomorphism(a, b, fast=fast)`: `b`'s coefficients of `a`, if `a`
/// is in the field that `b` generates.
pub fn field_isomorphism(a: &Expr, b: &Expr, fast: bool) -> Option<Vec<Expr>> {
    let a = num(&given(a)).to_primitive_element(true);
    let b = num(&given(b)).to_primitive_element(true);
    if a == b {
        return Some(num(&a).coeffs());
    }
    let (f, g) = (num(&a), num(&b));
    let n = f.data.minpoly.degree(0).unwrap_or(0);
    let m = g.data.minpoly.degree(0).unwrap_or(0);
    if n == 1 {
        return Some(vec![f.root().clone()]);
    }
    if m % n != 0 {
        return None;
    }
    if fast
        && f.root().is_real() == Some(true)
        && g.root().is_real() == Some(true)
        && let Some(v) = field_isomorphism_pslq(&a, &b)
    {
        return Some(v);
    }
    field_isomorphism_factor(&a, &b)
}

/// `field_isomorphism_factor(a, b)`.
pub fn field_isomorphism_factor(a: &Expr, b: &Expr) -> Option<Vec<Expr>> {
    let f = &num(a).data.minpoly;
    let k = super::domains::algebraic_field(std::slice::from_ref(b));
    super::numberfields::linear_factor(f, &k, num(b).root(), a)
        .map(|c| c.iter().map(|q| to_sympy(&Dom::QQ, q)).collect())
}

/// `to_number_field(extension, theta, gen=gen, alias=alias)`.
pub fn to_number_field(
    extension: &[Expr],
    theta: Option<&Expr>,
    gen_: Option<&Expr>,
    alias: Option<&Expr>,
) -> Expr {
    let (minpoly, root) = super::numberfields::to_number_field(extension, gen_);
    let Some(theta) = theta else {
        return new(Source::Pair(&minpoly, &root), Coeffs::None, alias, None);
    };
    let theta = match of(theta) {
        Some(_) => theta.clone(),
        None => new(Source::Expr(theta), Coeffs::None, alias, gen_),
    };
    match field_isomorphism(&root, &theta, true) {
        Some(v) => new(Source::Expr(&theta), Coeffs::Exprs(&v), alias, None),
        None => raise(
            ErrorKind::IsomorphismFailed,
            format!("{root} is not in a subfield of {}", num(&theta).root()),
        ),
    }
}
