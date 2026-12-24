//! `AlgebraicNumber` of `sympy/core/numbers.py`: an element of a number
//! field `QQ(theta)`, and `to_number_field` and the isomorphisms of
//! `polys/numberfields/subfield.py`, which work on such numbers.

use std::sync::{Arc, OnceLock};

use rsympy_mpf as mp;
use rsympy_num::{Int, Rational};
use rsympy_poly::{Dom, El};

use super::dmp::DMP;
use super::domains::{from_sympy, to_sympy};
use super::numberfields::{minimal_poly, minimal_polynomial, primitive_element, same_root};
use super::poly::{Poly, PolyOr};
use crate::add::add;
use crate::containers::tuple;
use crate::error::{ErrorKind, catch_any, raise};
use crate::evalf::evalf;
use crate::expr::{Data, Expr};
use crate::functions::Hints;
use crate::generated::ClassId as C;
use crate::ops;
use crate::symbol::dummy;

/// The attributes of an `AlgebraicNumber`. Its args are the root, the
/// coefficients as they were given and the alias, if it has one.
#[derive(Clone, Debug)]
pub struct AlgebraicNumber {
    /// The number as a polynomial in `root`.
    pub rep: DMP,
    /// The primitive element of the field.
    pub root: Expr,
    /// The name of `root` in the printed number.
    pub alias: Option<Expr>,
    pub minpoly: Poly,
    /// The second arg.
    coeffs: Vec<Expr>,
    own_minpoly: OnceLock<Poly>,
}

// Two nodes are compared by their args alone (`Basic.__eq__`).
impl PartialEq for AlgebraicNumber {
    fn eq(&self, _: &AlgebraicNumber) -> bool {
        true
    }
}

impl Eq for AlgebraicNumber {}

impl std::hash::Hash for AlgebraicNumber {
    fn hash<H: std::hash::Hasher>(&self, _: &mut H) {}
}

/// The first parameter of `AlgebraicNumber`.
#[derive(Clone)]
pub enum Source {
    /// `(minpoly, root)`.
    Pair(Poly, Expr),
    Number(AlgebraicNumber),
    /// Any other number, and `gen`.
    Expr(Expr, Option<Expr>),
}

impl Source {
    /// `sympify(expr)`: a pair, an AlgebraicNumber, or another expression.
    pub fn new(e: &Expr, gen_: Option<&Expr>) -> Source {
        if e.is_cls(C::Tuple) {
            let [minpoly, root] = e.args() else {
                let what = if e.args().len() < 2 {
                    "not enough"
                } else {
                    "too many"
                };
                raise(ErrorKind::ValueError, format!("{what} values to unpack"))
            };
            let minpoly = Poly::of(minpoly)
                .cloned()
                .unwrap_or_else(|| Poly::with_gens(minpoly, &[]));
            return Source::Pair(minpoly, root.clone());
        }
        match AlgebraicNumber::of(e) {
            Some(a) => Source::Number(a.clone()),
            None => Source::Expr(e.clone(), gen_.cloned()),
        }
    }
}

/// `coeffs` of `AlgebraicNumber`.
pub enum Coeffs {
    /// `None`: the primitive element itself.
    Root,
    List(Vec<Expr>),
    /// The coefficients of an `ANP`.
    Anp(Vec<El>),
}

fn el_dom(c: &El) -> Dom {
    match c {
        El::Int(_) => Dom::ZZ,
        _ => Dom::QQ,
    }
}

fn exprs(v: &[El]) -> Vec<Expr> {
    v.iter().map(|c| to_sympy(&el_dom(c), c)).collect()
}

/// `minimal_polynomial(e, gen, polys=True)`.
pub fn minpoly_of(e: &Expr, gen_: Option<&Expr>) -> Poly {
    match gen_ {
        Some(x) => minimal_poly(e, x, true, None),
        None => Poly {
            pure: true,
            ..minimal_poly(e, &dummy(Some("x"), &[]), true, None)
        },
    }
}

impl AlgebraicNumber {
    /// `AlgebraicNumber(expr, coeffs, alias)`.
    pub fn new(source: Source, coeffs: Coeffs, alias: Option<Expr>) -> AlgebraicNumber {
        let (minpoly, root, rep0, alias0) = match source {
            Source::Pair(minpoly, root) => (minpoly, root, None, None),
            Source::Number(a) => (a.minpoly, a.root, Some(a.rep), a.alias),
            Source::Expr(e, gen_) => (minpoly_of(&e, gen_.as_ref()), e, None, None),
        };
        let dom = minpoly.dom().clone();
        let strip = rsympy_poly::densebasic::dup_strip;
        let (mut rep, mut scoeffs) = match coeffs {
            Coeffs::List(v) => {
                let rep = v.iter().map(|c| from_sympy(&dom, c)).collect();
                (DMP::new(strip(rep), &dom, 0), v)
            }
            Coeffs::Anp(v) => {
                let rep = v.iter().map(|c| dom.convert(c, &el_dom(c))).collect();
                (DMP::new(strip(rep), &dom, 0), exprs(&v))
            }
            Coeffs::Root => (
                DMP::new(vec![dom.one(), dom.zero()], &dom, 0),
                vec![Expr::integer(1), Expr::integer(0)],
            ),
        };
        if let Some(rep0) = rep0 {
            rep = rep.compose(&rep0);
            scoeffs = exprs(&rep.rep);
        }
        if rep.degree(0) >= minpoly.rep.degree(0) {
            rep = rep.rem(&minpoly.rep);
        }
        AlgebraicNumber {
            rep,
            root,
            alias: alias.or(alias0),
            minpoly,
            coeffs: scoeffs,
            own_minpoly: OnceLock::new(),
        }
    }

    /// `AlgebraicNumber(e)`, or `e` if it is one.
    pub fn from_expr(e: &Expr) -> AlgebraicNumber {
        match AlgebraicNumber::of(e) {
            Some(a) => a.clone(),
            None => AlgebraicNumber::new(Source::Expr(e.clone(), None), Coeffs::Root, None),
        }
    }

    /// An object with the attributes given.
    pub fn with_state(
        args: &[Expr],
        rep: DMP,
        minpoly: Poly,
        alias: Option<Expr>,
    ) -> AlgebraicNumber {
        AlgebraicNumber {
            rep,
            root: args[0].clone(),
            alias,
            minpoly,
            coeffs: args[1].args().to_vec(),
            own_minpoly: OnceLock::new(),
        }
    }

    pub fn expr(&self) -> Expr {
        let mut args = vec![self.root.clone(), tuple(self.coeffs.clone())];
        args.extend(self.alias.clone());
        let data = Data::Algebraic(Arc::new(self.clone()));
        Expr::make_commuting(C::AlgebraicNumber, data, args)
    }

    /// The attributes of a node.
    pub fn of(e: &Expr) -> Option<&AlgebraicNumber> {
        match e.data() {
            Data::Algebraic(a) => Some(a),
            _ => None,
        }
    }

    /// `self.as_poly(x)`.
    pub fn as_poly(&self, x: Option<&Expr>) -> Poly {
        let gen_ = x.or(self.alias.as_ref());
        Poly {
            rep: self.rep.clone(),
            gens: vec![gen_.cloned().unwrap_or_else(|| dummy(Some("x"), &[]))],
            pure: gen_.is_none(),
        }
    }

    /// `self.as_expr(x)`.
    pub fn as_expr(&self, x: Option<&Expr>) -> Expr {
        let p = self.as_poly(Some(x.unwrap_or(&self.root)));
        p.as_expr().expand(true, &Hints::default())
    }

    /// The expression that the printers show.
    pub fn printed(&self) -> Expr {
        match &self.alias {
            Some(_) => self.as_poly(None).as_expr(),
            None => self.as_expr(None),
        }
    }

    /// `self.native_coeffs()`.
    pub fn native_coeffs(&self) -> Vec<El> {
        if self.rep.rep.is_empty() {
            return vec![self.rep.dom.zero()];
        }
        self.rep.rep.clone()
    }

    /// `self.coeffs()`.
    pub fn coeffs(&self) -> Vec<Expr> {
        let dom = &self.rep.dom;
        (self.native_coeffs().iter())
            .map(|c| to_sympy(dom, c))
            .collect()
    }

    /// `self.to_algebraic_integer()`.
    pub fn to_algebraic_integer(&self) -> AlgebraicNumber {
        let f = &self.minpoly;
        let lc = f.lc();
        if lc == Expr::integer(1) {
            return self.clone();
        }
        let n = f.degree(0).unwrap_or(-1);
        let coeff = ops::pow(&lc, &Expr::integer(n - 1));
        let x = f.generator();
        let minpoly = f.compose(&Poly::with_gens(&(x / &lc), &[]));
        let minpoly = minpoly.mul(&Poly::with_gens(&coeff, std::slice::from_ref(x)));
        AlgebraicNumber::new(
            Source::Pair(minpoly, &lc * &self.root),
            Coeffs::List(self.coeffs()),
            None,
        )
    }

    /// `self.field_element(coeffs)`.
    pub fn field_element(&self, coeffs: Coeffs) -> AlgebraicNumber {
        let source = Source::Pair(self.minpoly.clone(), self.root.clone());
        AlgebraicNumber::new(source, coeffs, self.alias.clone())
    }

    /// `self.is_primitive_element`.
    pub fn is_primitive_element(&self) -> bool {
        match self.coeffs().as_slice() {
            [a, b] => *a == Expr::integer(1) && *b == Expr::integer(0),
            // if self.minpoly is linear
            [a] => *a == self.root,
            _ => false,
        }
    }

    /// `self.primitive_element()`.
    pub fn primitive_element(&self) -> AlgebraicNumber {
        if self.is_primitive_element() {
            return self.clone();
        }
        self.field_element(Coeffs::Root)
    }

    /// `self.to_primitive_element(radicals)`.
    pub fn to_primitive_element(&self, radicals: bool) -> AlgebraicNumber {
        if self.is_primitive_element() {
            return self.clone();
        }
        let m = self.minpoly_of_element();
        // (`to_root` finds one of the roots of its own minimal polynomial)
        let r = (self.to_root(radicals, None)).expect("a root of the minimal polynomial");
        AlgebraicNumber::new(Source::Pair(m, r), Coeffs::Root, None)
    }

    /// `self.minpoly_of_element()`.
    pub fn minpoly_of_element(&self) -> Poly {
        let find = || {
            if self.is_primitive_element() {
                return self.minpoly.clone();
            }
            let theta = self.primitive_element().expr();
            minpoly_of(&self.as_expr(Some(&theta)), None)
        };
        self.own_minpoly.get_or_init(find).clone()
    }

    /// `self.to_root(radicals, minpoly)`.
    pub fn to_root(&self, radicals: bool, minpoly: Option<&Poly>) -> Option<Expr> {
        if self.is_primitive_element() && AlgebraicNumber::of(&self.root).is_none() {
            return Some(self.root.clone());
        }
        let m = minpoly
            .cloned()
            .unwrap_or_else(|| self.minpoly_of_element());
        let roots = m.all_roots(radicals);
        if let [r] = roots.as_slice() {
            return Some(r.clone());
        }
        let ex = self.as_expr(None);
        roots.into_iter().find(|b| same_root(&m, b, &ex))
    }

    /// `self._eval_simplify(measure=..., ratio=...)`, where `better(a, b)` is
    /// `measure(a) < ratio*measure(b)`.
    pub fn eval_simplify(&self, better: &dyn Fn(&Expr, &Expr) -> bool) -> Option<Expr> {
        let roots = self.minpoly.all_roots(true);
        for r in roots.iter().filter(|r| !r.is_cls(C::ComplexRootOf)) {
            let x = dummy(Some("x"), &[]);
            let m = minimal_polynomial(&(&self.root - r), &x, true, None);
            // use the matching root if it's simpler
            if m.is_Symbol() && better(r, &self.root) {
                return Some(AlgebraicNumber::from_expr(r).expr());
            }
        }
        None
    }
}

/// `is_isomorphism_possible(a, b)`: necessary but not sufficient test for
/// isomorphism.
pub fn is_isomorphism_possible(a: &AlgebraicNumber, b: &AlgebraicNumber) -> bool {
    let degree = |p: &Poly| p.degree(0).unwrap_or(-1);
    let (n, m) = (degree(&a.minpoly), degree(&b.minpoly));
    if m.checked_rem_euclid(n).unwrap_or_else(|| {
        raise(
            ErrorKind::ZeroDivisionError,
            "integer modulo by zero".to_string(),
        )
    }) != 0
    {
        return false;
    }
    if n == m {
        return true;
    }
    let discriminant = |p: &Poly| match p.discriminant() {
        PolyOr::Expr(e) => e,
        PolyOr::Poly(p) => p.as_expr(),
    };
    let (da, db) = (discriminant(&a.minpoly), discriminant(&b.minpoly));
    let (k, half) = (Expr::integer(m / n), ops::floordiv(&db, &Expr::integer(2)));
    let odd = Expr::integer(2);
    // (`sieve[1]` is 2)
    let mut p = Int::ONE;
    loop {
        p = rsympy_ntheory::nextprime(&p);
        let p = Expr::integer(p.clone());
        let power = ops::pow(&p, &k);
        if ops::gt(&power, &half).truthy() {
            return true;
        }
        let residue = ops::rem(&ops::rem(&da, &p), &odd);
        if residue.truthy() && !ops::rem(&db, &power).truthy() {
            return false;
        }
    }
}

/// `field_isomorphism_pslq(a, b)`: a field isomorphism by the PSLQ
/// algorithm.
pub fn field_isomorphism_pslq(a: &AlgebraicNumber, b: &AlgebraicNumber) -> Option<Vec<Expr>> {
    if a.root.is_real() != Some(true) || b.root.is_real() != Some(true) {
        raise(
            ErrorKind::NotImplementedError,
            "PSLQ doesn't support complex coefficients",
        );
    }
    let f = &a.minpoly;
    let gen_ = f.generator();
    let g = b.minpoly.replace(b.minpoly.generator(), gen_);
    let m = b.minpoly.degree(0).unwrap_or(-1);
    let mut dps = 100;
    let mut prev: Option<Vec<Int>> = None;
    for _ in 1..5 {
        let (x, y) = (evalf(&a.root, dps), evalf(&b.root, dps));
        let mut basis = vec![Expr::integer(1), y.clone()];
        basis.extend((2..m).map(|i| ops::pow(&y, &Expr::integer(i))));
        basis.push(-x);
        let prec = mp::dps_to_prec(dps);
        let basis: Vec<mp::Mpf> = basis
            .iter()
            .map(|e| match e.as_float() {
                Some((m, _)) => m.clone(),
                None => crate::numbers::as_mpf_val(e, prec),
            })
            .collect();
        let tol = mp::mpf_shift(&mp::from_i64(1), -(prec * 3 / 4));
        let most = Int::from(10_000_000_000i64);
        // None: PSLQ can't find an integer linear combination. Give up.
        let coeffs = crate::geometry::identify::pslq_at(&basis, &tol, prec, &most, 1000)?;
        if prev.as_ref() == Some(&coeffs) {
            // Increasing precision didn't produce anything new. Give up.
            return None;
        }
        // We have c0 + c1*B + ... + cm-1*B^(m-1) - cm*A ~ 0. So bring cm*A to
        // the other side, and divide through by cm.
        let (last, rest) = coeffs.split_last().expect("not empty");
        let quotients = rest.iter().map(|c| {
            Rational::new(c.clone(), last.clone())
                .unwrap_or_else(|_| raise(ErrorKind::ZeroDivisionError, "division by zero"))
        });
        let mut v: Vec<Expr> = quotients.map(|q| Expr::from_rational(&q)).collect();
        prev = Some(coeffs);
        // Throw away leading zeros.
        while v.last().is_some_and(|c| !c.truthy()) {
            v.pop();
        }
        v.reverse();
        let rep = v.iter().map(|c| from_sympy(&Dom::QQ, c)).collect();
        let h = Poly::new(DMP::new(rep, &Dom::QQ, 0), vec![gen_.clone()]);
        // We only have A ~ h(B). We must check whether the relation is exact.
        if f.compose(&h).rem(&g, true).rep.is_zero() {
            return Some(v);
        }
        dps *= 2;
    }
    None
}

/// `field_isomorphism_factor(a, b)`: a field isomorphism via factorization.
pub fn field_isomorphism_factor(a: &AlgebraicNumber, b: &AlgebraicNumber) -> Option<Vec<Expr>> {
    let k = super::domains::algebraic_field(std::slice::from_ref(&b.expr()));
    for (g, _) in a.minpoly.set_domain(&k).factor_list().1 {
        if g.degree(0) != Some(1) {
            continue;
        }
        // Any linear factor f(x) represents some conjugate of a in QQ(b).
        // We want to know whether this linear factor represents a itself.
        let El::Alg(c) = k.neg(&k.truediv(&g.rep.tc(), &g.rep.lc())) else {
            unreachable!("an element of K")
        };
        // Write c as polynomial in b
        let coeffs = exprs(&c);
        let d = coeffs.len() as i64 - 1;
        let term = |(i, c): (i64, &Expr)| c * ops::pow(&b.root, &Expr::integer(d - i));
        let r = add((0..).zip(&coeffs).map(term).collect());
        // Check whether we got the number a
        if same_root(&a.minpoly, &r, &a.expr()) {
            return Some(coeffs);
        }
    }
    // If none of the linear factors represented a in QQ(b), then in fact a is
    // not an element of QQ(b).
    None
}

/// `field_isomorphism(a, b, fast=fast)`.
pub fn field_isomorphism(a: &Expr, b: &Expr, fast: bool) -> Option<Vec<Expr>> {
    let a = AlgebraicNumber::from_expr(a);
    let b = AlgebraicNumber::from_expr(b);
    let a = a.to_primitive_element(true);
    let b = b.to_primitive_element(true);
    if a.expr() == b.expr() {
        return Some(a.coeffs());
    }
    let n = a.minpoly.degree(0).unwrap_or(-1);
    let m = b.minpoly.degree(0).unwrap_or(-1);
    if n == 1 {
        return Some(vec![a.root]);
    }
    if m % n != 0 {
        return None;
    }
    if fast
        && let Ok(Some(v)) = catch_any(&[ErrorKind::NotImplementedError], || {
            field_isomorphism_pslq(&a, &b)
        })
    {
        return Some(v);
    }
    field_isomorphism_factor(&a, &b)
}

/// The sum of `coeff*ext` over the elements of `extension`: the primitive
/// element that `primitive_element` finds, and its minimal polynomial.
fn primitive(extension: &[Expr], gen_: Option<&Expr>) -> (Poly, Expr) {
    let x = gen_.cloned().unwrap_or_else(|| dummy(Some("x"), &[]));
    let (minpoly, coeffs) = primitive_element(extension, &x);
    let minpoly = Poly {
        pure: gen_.is_none(),
        ..minpoly
    };
    let terms = coeffs.iter().zip(extension);
    let root = terms.fold(Expr::integer(0), |t, (c, e)| t + Expr::integer(*c) * e);
    (minpoly, root)
}

/// `to_number_field(extension, theta, gen=gen, alias=alias)`.
pub fn to_number_field(
    extension: &[Expr],
    theta: Option<&Expr>,
    gen_: Option<&Expr>,
    alias: Option<Expr>,
) -> AlgebraicNumber {
    let (minpoly, root) = primitive(extension, gen_);
    let Some(theta) = theta else {
        return AlgebraicNumber::new(Source::Pair(minpoly, root), Coeffs::Root, alias);
    };
    let theta = match AlgebraicNumber::of(theta) {
        Some(a) => a.clone(),
        None => AlgebraicNumber::new(
            Source::Expr(theta.clone(), gen_.cloned()),
            Coeffs::Root,
            alias.clone(),
        ),
    };
    let Some(coeffs) = field_isomorphism(&root, &theta.expr(), true) else {
        raise(
            ErrorKind::IsomorphismFailed,
            format!("{root} is not in a subfield of {}", theta.root),
        )
    };
    AlgebraicNumber::new(Source::Number(theta), Coeffs::List(coeffs), alias)
}
