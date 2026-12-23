//! `DifferentialExtension` and the helpers that everything of the Risch
//! algorithm works with.

use std::cell::Cell;

use crate::error::{ErrorKind, catch_any, raise};
use crate::expr::Expr;
use crate::numbers::s;
use crate::ops;
use crate::parsing::Obj;
use crate::polys::options::Options;
use crate::polys::poly::Poly;
use crate::polys::polytools::cancel;
use crate::symbol::dummy;

/// A tower of differential extensions `C(x, t0, ..., tn-1)`.
///
/// The attributes that follow from the level (`DE.t`, `DE.d`, `DE.case`)
/// are methods. The level can be changed through a shared reference: every
/// function that lowers it raises it again before it returns.
#[allow(non_snake_case)]
#[derive(Clone, Debug)]
pub struct DifferentialExtension {
    /// The integrand, as far as it was rewritten.
    pub f: Option<Expr>,
    /// The variable of integration.
    pub x: Expr,
    /// The variables, `x` first.
    pub T: Vec<Expr>,
    /// Their derivatives.
    pub D: Vec<Poly>,
    pub fa: Option<Poly>,
    pub fd: Option<Poly>,
    /// The functions of `x` that `T[1:]` stand for: `Lambda`s or classes.
    pub tfuncs: Option<Vec<Obj>>,
    /// `(new, old)` pairs to put back in the answer.
    pub backsubs: Option<Vec<(Expr, Expr)>>,
    /// `None`, `'exp'` or `'log'` for each variable.
    pub exts: Option<Vec<Option<String>>>,
    /// The arguments of those functions.
    pub extargs: Option<Vec<Option<Expr>>>,
    pub cases: Vec<&'static str>,
    pub newf: Option<Expr>,
    pub(super) level: Cell<i64>,
    /// How many names `self.ts` gave.
    pub(super) ts: usize,
    pub dummy: bool,
}

impl DifferentialExtension {
    /// `DifferentialExtension(extension={'D': D})`.
    pub fn from_derivations(d: Vec<Poly>) -> DifferentialExtension {
        DifferentialExtension::from_extension(DifferentialExtension::blank(d))
    }

    /// An object with only `D`, for [`Self::from_extension`]. An empty `T`
    /// stands for one that is not given; `x` is always filled in.
    pub fn blank(d: Vec<Poly>) -> DifferentialExtension {
        DifferentialExtension {
            f: None,
            x: s::zero(),
            T: vec![],
            D: d,
            fa: None,
            fd: None,
            tfuncs: None,
            backsubs: None,
            exts: None,
            extargs: None,
            cases: vec![],
            newf: None,
            level: Cell::new(-1),
            ts: 0,
            dummy: false,
        }
    }

    /// `DifferentialExtension(extension=extension)` for the attributes that
    /// `de` has, with `T` and `x` from `D` if they are missing.
    pub fn from_extension(mut de: DifferentialExtension) -> DifferentialExtension {
        if de.T.is_empty() {
            de.T = de.D.iter().map(|i| i.gens[0].clone()).collect();
        }
        if de.x == s::zero() {
            de.x = index(&de.T, 0).clone();
        }
        de.set_cases();
        de
    }

    /// `self._auto_attrs()`, once `T` and `x` are known.
    pub(super) fn set_cases(&mut self) {
        let pairs = self.D.iter().zip(&self.T);
        self.cases = pairs.map(|(d, t)| get_case(d, t)).collect();
        self.level.set(-1);
        self.t();
    }

    pub fn level(&self) -> i64 {
        self.level.get()
    }

    /// `DE.t`.
    pub fn t(&self) -> &Expr {
        self.gen_at(self.level())
    }

    /// `DE.d`.
    pub fn d(&self) -> &Poly {
        index(&self.D, self.level())
    }

    /// `DE.case`.
    pub fn case(&self) -> &'static str {
        index(&self.cases, self.level())
    }

    /// `DE.T[i]`, where a negative `i` counts from the end.
    pub fn gen_at(&self, i: i64) -> &Expr {
        index(&self.T, i)
    }

    /// `DE.T[:DE.level]`.
    pub fn below(&self) -> &[Expr] {
        &self.T[..upto(self.T.len(), self.level())]
    }

    /// `DE.T[:len(DE.T) + DE.level + 1]`: the variables up to the level.
    #[allow(non_snake_case)]
    pub fn levelled_T(&self) -> &[Expr] {
        let n = self.T.len();
        &self.T[..upto(n, n as i64 + self.level() + 1)]
    }

    /// `DE.D[:len(DE.D) + DE.level + 1]`.
    #[allow(non_snake_case)]
    pub fn levelled_D(&self) -> &[Poly] {
        let n = self.D.len();
        &self.D[..upto(n, n as i64 + self.level() + 1)]
    }

    /// `DE.indices(extension)`.
    pub fn indices(&self, extension: &str) -> Vec<usize> {
        let exts = self.exts.as_deref().unwrap_or_else(|| {
            raise(ErrorKind::TypeError, "'NoneType' object is not iterable");
        });
        (0..exts.len())
            .filter(|i| exts[*i].as_deref() == Some(extension))
            .collect()
    }

    pub fn increment_level(&self) {
        if self.level() >= -1 {
            raise(
                ErrorKind::ValueError,
                "The level of the differential extension cannot be incremented any further.",
            );
        }
        self.level.set(self.level() + 1);
    }

    pub fn decrement_level(&self) {
        if self.level() <= -(self.T.len() as i64) {
            raise(
                ErrorKind::ValueError,
                "The level of the differential extension cannot be decremented any further.",
            );
        }
        self.level.set(self.level() - 1);
    }

    /// `with DecrementLevel(DE): f()`. The level comes back when `f` raises,
    /// too.
    pub fn decremented<R>(&self, f: impl FnOnce() -> R) -> R {
        struct Exit<'a>(&'a DifferentialExtension);
        impl Drop for Exit<'_> {
            fn drop(&mut self) {
                self.0.level.set(self.0.level() + 1);
            }
        }
        self.decrement_level();
        let _exit = Exit(self);
        f()
    }

    /// `next(self.ts)`.
    pub(super) fn next_t(&mut self) -> Expr {
        let name = format!("t{}", self.ts);
        self.ts += 1;
        if self.dummy {
            dummy(Some(&name), &[])
        } else {
            crate::symbol::symbol(&name)
        }
    }
}

/// `v[i]` in Python.
fn index<T>(v: &[T], i: i64) -> &T {
    let j = if i < 0 { i + v.len() as i64 } else { i };
    usize::try_from(j)
        .ok()
        .and_then(|j| v.get(j))
        .unwrap_or_else(|| raise(ErrorKind::IndexError, "list index out of range"))
}

/// The end of `v[:i]` for a list of length `n`.
fn upto(n: usize, i: i64) -> usize {
    let j = if i < 0 { i + n as i64 } else { i };
    j.clamp(0, n as i64) as usize
}

// ---------------------------------------------------------------------------
// polynomials

/// A `Poly` or an expression, where the functions take both.
pub trait PolyLike {
    /// `p.as_expr()`.
    fn to_expr(&self) -> Expr;
    /// `Poly(p, opt)`.
    fn make_poly(&self, opt: &Options) -> Poly;
}

impl PolyLike for Expr {
    fn to_expr(&self) -> Expr {
        match Poly::of(self) {
            Some(p) => p.as_expr(),
            None => self.clone(),
        }
    }

    fn make_poly(&self, opt: &Options) -> Poly {
        Poly::from_basic(self, opt)
    }
}

impl PolyLike for Poly {
    fn to_expr(&self) -> Expr {
        self.as_expr()
    }

    fn make_poly(&self, opt: &Options) -> Poly {
        let p = Poly {
            pure: false,
            ..self.clone()
        };
        Poly::from_poly(&p, opt)
    }
}

/// `p.as_poly(*gens)`: `None` if `p` is no polynomial in them.
pub fn as_poly<P: PolyLike>(p: &P, gens: &[Expr]) -> Option<Poly> {
    as_poly_with(p, &Options::with_gens(gens))
}

/// `p.as_poly(*gens, **args)`.
pub fn as_poly_with<P: PolyLike>(p: &P, opt: &Options) -> Option<Poly> {
    let kinds = [ErrorKind::PolynomialError, ErrorKind::GeneratorsNeeded];
    catch_any(&kinds, || p.make_poly(opt)).ok()
}

/// `p.as_poly(*gens)` where SymPy uses the result without a check.
pub fn must_poly<P: PolyLike>(p: &P, gens: &[Expr]) -> Poly {
    as_poly(p, gens).unwrap_or_else(|| no_poly())
}

/// What becomes of `None` where a polynomial should be.
pub(super) fn no_poly() -> ! {
    raise(
        ErrorKind::AttributeError,
        "'NoneType' object has no attribute of a Poly",
    )
}

/// `Poly(p, *gens)`.
pub fn poly_in<P: PolyLike>(p: &P, gens: &[Expr]) -> Poly {
    p.make_poly(&Options::with_gens(gens))
}

/// `Poly(p, t)`.
pub fn poly_of<P: PolyLike>(p: &P, t: &Expr) -> Poly {
    poly_in(p, std::slice::from_ref(t))
}

/// `Poly(n, t)` for a number.
pub fn poly_int(n: i64, t: &Expr) -> Poly {
    poly_of(&Expr::integer(n), t)
}

/// `p.expr.has(t)`.
pub fn poly_has(p: &Poly, t: &Expr) -> bool {
    p.as_expr().has(t)
}

/// `f` of `frac_in(f, t)`: an expression, a polynomial or a pair of those.
pub trait Fraction {
    fn quotient(&self) -> Expr;
}

impl Fraction for Expr {
    fn quotient(&self) -> Expr {
        self.to_expr()
    }
}

impl Fraction for Poly {
    fn quotient(&self) -> Expr {
        self.as_expr()
    }
}

impl Fraction for (Poly, Poly) {
    fn quotient(&self) -> Expr {
        ops::div(&self.0.as_expr(), &self.1.as_expr())
    }
}

impl<A: PolyLike, B: PolyLike> Fraction for (&A, &B) {
    fn quotient(&self) -> Expr {
        ops::div(&self.0.to_expr(), &self.1.to_expr())
    }
}

/// `frac_in(f, t)`: `f` as a fraction of polynomials in `t`.
pub fn frac_in<F: Fraction>(f: &F, t: &Expr) -> (Poly, Poly) {
    frac_in_with(f, t, false, &Options::default())
}

/// `frac_in(f, t, cancel=True)`.
pub fn frac_in_cancel<F: Fraction>(f: &F, t: &Expr) -> (Poly, Poly) {
    frac_in_with(f, t, true, &Options::default())
}

/// `frac_in(f, t, field=True)`.
pub fn frac_in_field<F: Fraction>(f: &F, t: &Expr) -> (Poly, Poly) {
    let opt = Options {
        field: Some(true),
        ..Options::default()
    };
    frac_in_with(f, t, false, &opt)
}

/// `frac_in(f, t, cancel=cancel, **args)`.
pub fn frac_in_with<F: Fraction>(f: &F, t: &Expr, cancel: bool, args: &Options) -> (Poly, Poly) {
    let opt = Options {
        gens: vec![t.clone()],
        ..args.clone()
    }
    .done();
    let f = f.quotient();
    let (fa, fd) = f.as_numer_denom();
    match (as_poly_with(&fa, &opt), as_poly_with(&fd, &opt)) {
        (Some(fa), Some(fd)) if cancel => fa.cancel_include(&fd),
        (Some(fa), Some(fd)) => (fa, fd),
        (None, _) if cancel => no_poly(),
        _ => raise(
            ErrorKind::ValueError,
            format!("Could not turn {f} into a fraction in {t}."),
        ),
    }
}

/// `as_poly_1t(p, t, z)`: `p` of `K[t, 1/t]` in `K[t, z]`.
pub fn as_poly_1t<F: Fraction>(p: &F, t: &Expr, z: &Expr) -> Poly {
    let (pa, pd) = frac_in_cancel(p, t);
    if !pd.rep.is_monomial() {
        raise(
            ErrorKind::PolynomialError,
            format!("{} is not an element of K[{t}, 1/{t}].", p.quotient()),
        );
    }
    let (t_part, remainder) = pa.div(&pd, true);

    let opt = Options {
        expand: Some(false),
        ..Options::with_gens(&[t.clone(), z.clone()])
    };
    let mut ans = as_poly_with(&t_part, &opt).unwrap_or_else(|| no_poly());

    if !remainder.rep.is_zero() {
        let one = remainder.per(remainder.rep.ground_new(remainder.dom().one()));
        let tp = crate::polys::poly::binary('*', &one, t, true);
        let tp = Poly::of(&tp).unwrap_or_else(|| no_poly()).clone();
        let r = degree(&pd) - degree(&remainder);
        let z_part = remainder.transform(&one, &tp).mul(&tp.pow(r));
        let z_part = quo_ground(&z_part.replace(t, z).to_field(), &pd.lc());
        ans = ans.add(&as_poly_with(&z_part, &opt).unwrap_or_else(|| no_poly()));
    }
    ans
}

/// `p.degree()` of a polynomial that is not zero.
pub(super) fn degree(p: &Poly) -> i64 {
    p.degree(0).unwrap_or_else(|| {
        raise(
            ErrorKind::TypeError,
            "'NegativeInfinity' object cannot be interpreted as an integer",
        )
    })
}

/// `p.quo_ground(coeff)`.
pub fn quo_ground(p: &Poly, coeff: &Expr) -> Poly {
    let c = crate::polys::domains::convert_expr(p.dom(), coeff);
    p.per(p.rep.quo_ground(&c))
}

/// `derivation(p, DE)`.
pub fn derivation<P: PolyLike>(p: &P, de: &DifferentialExtension) -> Poly {
    derivation_with(p, de, false)
}

/// `with DecrementLevel(DE)` for a derivation of coefficients: `None` at
/// the bottom, where there is nothing to do.
fn at_level<R>(
    de: &DifferentialExtension,
    coefficient_d: bool,
    f: impl FnOnce() -> R,
) -> Option<R> {
    if !coefficient_d {
        return Some(f());
    }
    if de.level() <= -(de.T.len() as i64) {
        // 'base' case, the answer is 0.
        return None;
    }
    Some(de.decremented(f))
}

/// `derivation(p, DE, coefficientD=coefficient_d)`.
pub fn derivation_with<P: PolyLike>(
    p: &P,
    de: &DifferentialExtension,
    coefficient_d: bool,
) -> Poly {
    let t = de.t().clone();
    let zero = poly_int(0, &t);
    let sum = at_level(de, coefficient_d, || {
        let mut r = zero.clone();
        for (d, v) in de.levelled_D().iter().zip(de.levelled_T()) {
            let dp = match as_poly(p, std::slice::from_ref(v)) {
                Some(pv) => pv.diff(&[]).as_expr(),
                None => p.to_expr().diff(v),
            };
            let term = ops::mul(&d.as_expr(), &dp);
            r = r.add(
                &as_poly(&term, std::slice::from_ref(&t)).unwrap_or_else(|| {
                    raise(
                        ErrorKind::TypeError,
                        "unsupported operand type(s) for +: 'Poly' and 'NoneType'",
                    )
                }),
            );
        }
        r
    });
    sum.unwrap_or(zero)
}

/// `derivation(p, DE, basic=True)`.
pub fn derivation_basic<P: PolyLike>(p: &P, de: &DifferentialExtension) -> Expr {
    derivation_basic_with(p, de, false)
}

/// `derivation(p, DE, coefficientD=coefficient_d, basic=True)`.
pub fn derivation_basic_with<P: PolyLike>(
    p: &P,
    de: &DifferentialExtension,
    coefficient_d: bool,
) -> Expr {
    let p = p.to_expr();
    let sum = at_level(de, coefficient_d, || {
        let mut r = s::zero();
        for (d, v) in de.levelled_D().iter().zip(de.levelled_T()) {
            r = ops::add(&r, &ops::mul(&d.as_expr(), &p.diff(v)));
        }
        cancel(&r)
    });
    sum.unwrap_or_else(s::zero)
}

/// `get_case(d, t)`: the type of the derivation `d`.
pub fn get_case(d: &Poly, t: &Expr) -> &'static str {
    if !poly_has(d, t) {
        return if d.rep.is_one() { "base" } else { "primitive" };
    }
    if d.rem(&poly_of(t, t), true).rep.is_zero() {
        return "exp";
    }
    let square = ops::add(&s::one(), &ops::pow(t, &Expr::integer(2)));
    if d.rem(&poly_of(&square, t), true).rep.is_zero() {
        return "tan";
    }
    if d.degree(d.level_of(t)).is_some_and(|n| n > 1) {
        return "other_nonlinear";
    }
    "other_linear"
}

/// `[1/x for x in DE.T[:DE.level]]`.
pub(super) fn inverses(de: &DifferentialExtension) -> Vec<Expr> {
    (de.below().iter())
        .map(|x| ops::pow(x, &s::negative_one()))
        .collect()
}

/// `gcdex_diophantine(a, b, c)`: `(s, t)` with `s*a + t*b == c`.
pub fn gcdex_diophantine(a: &Poly, b: &Poly, c: &Poly) -> (Poly, Poly) {
    let (mut s, g) = a.half_gcdex(b, true);
    s = s.mul(&c.exquo(&g, true)); // Inexact division means c is not in (a, b)
    if !s.rep.is_zero() && s.degree(0) >= b.degree(0) {
        s = s.div(b, true).1;
    }
    let t = c.sub(&s.mul(a)).exquo(b, true);
    (s, t)
}

/// `splitfactor(p, DE)`: `p = p_n*p_s`, `p_s` special and each square
/// factor of `p_n` normal.
pub fn splitfactor(p: &Poly, de: &DifferentialExtension) -> (Poly, Poly) {
    splitfactor_with(p, de, false, None)
}

/// `splitfactor(p, DE, coefficientD=coefficient_d, z=z)`.
pub fn splitfactor_with(
    p: &Poly,
    de: &DifferentialExtension,
    coefficient_d: bool,
    z: Option<&Expr>,
) -> (Poly, Poly) {
    let t = de.t();
    let mut kinv = inverses(de);
    kinv.extend(z.cloned());

    let one = Poly::with_domain(&s::one(), std::slice::from_ref(t), p.dom());
    let dp = derivation_with(p, de, coefficient_d);
    // XXX: Is this right?
    if p.rep.is_zero() {
        return (p.clone(), one);
    }
    if !poly_has(p, t) {
        let s = must_poly(p, &kinv).gcd(&must_poly(&dp, &kinv));
        let s = must_poly(&s, std::slice::from_ref(t));
        let n = p.exquo(&s, true);
        return (n, s);
    }
    if dp.rep.is_zero() {
        return (p.clone(), one);
    }
    let h = p.gcd(&dp).to_field();
    let g = p.gcd(&p.diff(&[(p.level_of(t), 1)])).to_field();
    let s = h.exquo(&g, true);
    if s.degree(s.level_of(t)) == Some(0) {
        return (p.clone(), one);
    }
    let q_split = splitfactor_with(&p.exquo(&s, true), de, coefficient_d, None);
    (q_split.0, q_split.1.mul(&s))
}
