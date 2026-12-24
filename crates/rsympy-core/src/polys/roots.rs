//! `Poly`'s methods about its roots: Sturm sequences, counting, isolating,
//! symbolic and numerical roots.

use rsympy_mpf::ctx;
use rsympy_mpf::polynomials::polyroots;
use rsympy_mpf::pynum::{self, N};
use rsympy_num::{Int, Rational};
use rsympy_poly::rootisolation as iso;
use rsympy_poly::{Dom, El};

use super::dmp::DMP;
use super::domains::{convert_expr, name, to_sympy};
use super::options::Options;
use super::poly::{Poly, PolyOr};
use super::polyutils::polynomial_error;
use super::rootoftools::{Which, get_roots};
use crate::error::{ErrorKind, catch_any, raise};
use crate::evalf::{EvalfOptions, evalf_with, from_mpmath};
use crate::expr::Expr;
use crate::numbers::{as_mpf_val, s};
use crate::ops;
use crate::py::PyDict;

/// `QQ.convert(e)`.
pub fn to_qq(e: &Expr) -> Rational {
    match convert_expr(&Dom::QQ, e) {
        El::Rat(q) => q,
        _ => unreachable!("an element of QQ"),
    }
}

/// A corner of the rectangle roots are counted in.
enum Corner {
    None,
    Real(Rational),
    Complex(iso::Pair),
}

impl Corner {
    /// The bound `e` of `count_roots`; `None` and `infinity` stand for no
    /// bound.
    fn new(e: Option<&Expr>, infinity: &Expr) -> Corner {
        let Some(e) = e.filter(|e| *e != infinity) else {
            return Corner::None;
        };
        let (re, im) = e.as_real_imag();
        if im.truthy() {
            Corner::Complex((to_qq(&re), to_qq(&im)))
        } else {
            Corner::Real(to_qq(e))
        }
    }

    fn real(self) -> Option<El> {
        match self {
            Corner::Real(q) => Some(El::Rat(q)),
            _ => None,
        }
    }

    fn pair(self) -> Option<iso::Pair> {
        match self {
            Corner::None => None,
            Corner::Real(q) => Some((q, Rational::from_int(Int::ZERO))),
            Corner::Complex(p) => Some(p),
        }
    }
}

impl Poly {
    fn multivariate_error(&self, what: &str) -> ! {
        raise(ErrorKind::MultivariatePolynomialError, what)
    }

    /// `f.sturm(auto)`.
    pub fn sturm(&self, auto: bool) -> Vec<Poly> {
        let f = if auto { self.to_field() } else { self.clone() };
        if f.rep.lev > 0 {
            raise(ErrorKind::ValueError, "univariate polynomial expected");
        }
        iso::dup_sturm(&f.rep.rep, f.dom())
            .into_iter()
            .map(|g| f.per(DMP::new(g, f.dom(), 0)))
            .collect()
    }

    /// `f.count_roots(inf, sup)`; a complex bound is the corner of a
    /// rectangle.
    pub fn count_roots(&self, inf: Option<&Expr>, sup: Option<&Expr>) -> i64 {
        let inf = Corner::new(inf, &s::negative_infinity());
        let sup = Corner::new(sup, &s::infinity());
        let (f, k) = (&self.rep.rep, self.dom());
        if self.rep.lev > 0 && !self.rep.is_ground() {
            // (it takes the coefficients, which are polynomials, for numbers)
            match k {
                Dom::Alg(_) => raise(ErrorKind::AttributeError, "no attribute 'convert'"),
                _ => raise(ErrorKind::TypeError, "requires numeric or string argument"),
            }
        }
        if matches!(
            (&inf, &sup),
            (Corner::Complex(_), _) | (_, Corner::Complex(_))
        ) {
            let (inf, sup) = (inf.pair(), sup.pair());
            return iso::dup_count_complex_roots(
                f,
                k,
                inf.as_ref(),
                sup.as_ref(),
                &iso::Exclude::Nothing,
            );
        }
        iso::dup_count_real_roots(f, k, inf.real().as_ref(), sup.real().as_ref())
    }

    /// `f.refine_root(s, t, eps, steps, fast, check_sqf)`.
    pub fn refine_root(
        &self,
        (s, t): &iso::Pair,
        eps: Option<Rational>,
        steps: Option<i64>,
        fast: bool,
        check_sqf: bool,
    ) -> iso::Pair {
        if check_sqf && !self.rep.is_sqf() {
            polynomial_error("only square-free polynomials supported");
        }
        check_eps(eps.as_ref());
        let steps = steps.or(if eps.is_none() { Some(1) } else { None });
        if self.rep.lev > 0 {
            polynomial_error("Cannot refine a root of a multivariate polynomial");
        }
        let o = iso::Refine {
            eps,
            steps,
            disjoint: None,
            fast,
        };
        iso::dup_refine_real_root(&self.rep.rep, s, t, self.dom(), &o)
    }

    /// `f.real_roots(radicals=radicals)`.
    pub fn real_roots(&self, radicals: bool) -> Vec<Expr> {
        get_roots(Which::Real, self, radicals)
    }

    /// `f.all_roots(radicals=radicals)`.
    pub fn all_roots(&self, radicals: bool) -> Vec<Expr> {
        get_roots(Which::All, self, radicals)
    }

    /// `f.which_real_roots(candidates)`: the real roots of a square-free
    /// `f`, among candidates that include them all.
    pub fn which_real_roots(&self, candidates: &[Expr]) -> Vec<Expr> {
        if !self.is_univariate() {
            self.multivariate_error("Must be a univariate polynomial");
        }
        if !matches!(self.dom(), Dom::ZZ | Dom::QQ | Dom::Alg(_)) {
            raise(
                ErrorKind::NotImplementedError,
                format!("root counting not supported over {}", name(self.dom())),
            );
        }
        self.which_roots(candidates, self.count_roots(None, None))
    }

    /// `f.which_all_roots(candidates)`.
    pub fn which_all_roots(&self, candidates: &[Expr]) -> Vec<Expr> {
        if !self.is_univariate() {
            self.multivariate_error("Must be a univariate polynomial");
        }
        self.which_roots(candidates, self.degree(0).unwrap_or(-1))
    }

    fn which_roots(&self, candidates: &[Expr], count: i64) -> Vec<Expr> {
        let mut prec = 10;
        // using Counter bc its like an ordered set
        let mut left: PyDict<Expr, ()> = candidates.iter().map(|r| (r.clone(), ())).collect();
        while left.len() as i64 > count {
            for r in left.keys().cloned().collect::<Vec<_>>() {
                // If f(r) != 0 then f(r).evalf() gives a float/complex with precision.
                let v = match self.eval(0, &r) {
                    PolyOr::Expr(e) => e,
                    PolyOr::Poly(_) => unreachable!("univariate"),
                };
                let o = EvalfOptions {
                    maxn: 2 * prec,
                    ..EvalfOptions::default()
                };
                let size = ops::abs(&evalf_with(&v, prec, &o));
                match size.as_float() {
                    Some((_, p)) if p >= 2 => {
                        left.remove(&r);
                    }
                    Some(_) => (),
                    // (Integer._prec is -1)
                    None if size.is_Rational() => (),
                    None => raise(
                        ErrorKind::AttributeError,
                        format!("'{}' object has no attribute '_prec'", size.class_name()),
                    ),
                }
            }
            prec *= 2;
        }
        left.keys().cloned().collect()
    }

    /// `f.nroots(n, maxsteps, cleanup)`: numerical approximations of all the
    /// roots, real ones first.
    pub fn nroots(&self, n: i64, maxsteps: i64, cleanup: bool) -> Vec<Expr> {
        if !self.is_univariate() {
            self.multivariate_error(&format!(
                "Cannot compute numerical roots of {}",
                self.expr()
            ));
        }
        let degree = match self.degree(0) {
            Some(d) if d > 0 => d,
            _ => return vec![],
        };
        // For integer and rational coefficients, convert them to integers only
        // (for accuracy). Otherwise just try to convert the coefficients to
        // mpmath.mpc and raise an exception if the conversion fails.
        let list = &self.rep.rep;
        let coeffs: Vec<N> = match self.dom() {
            Dom::ZZ | Dom::QQ => {
                let rat = |c: &El| match c {
                    El::Int(n) => Rational::from_int(n.clone()),
                    El::Rat(q) => q.clone(),
                    _ => unreachable!("a number"),
                };
                let coeffs: Vec<Rational> = list.iter().map(rat).collect();
                let fac = coeffs.iter().fold(Int::ONE, |a, c| a.lcm(c.denom()));
                let scale = |c: &Rational| N::from(c.numer() * &fac.div_exact(c.denom()));
                coeffs.iter().map(scale).collect()
            }
            k => ctx::workdps(n, || {
                let part = |e: &Expr| -> N {
                    if !e.is_Number() {
                        raise(
                            ErrorKind::DomainError,
                            format!("Numerical domain expected, got {}", name(k)),
                        );
                    }
                    N::from(as_mpf_val(e, ctx::prec()))
                };
                let coeff = |c: &El| {
                    let e = crate::evalf::evalf(&to_sympy(k, c), n);
                    let (re, im) = e.as_real_imag();
                    N::from((part(&re).raw_mpf(), part(&im).raw_mpf()))
                };
                list.iter().map(coeff).collect()
            }),
        };
        ctx::workdps(n, || {
            // We need to add extra precision to guard against losing accuracy.
            // 10 times the degree of the polynomial seems to work well.
            let found = [10, 15].iter().find_map(|extra| {
                pynum::unless_no_convergence(|| {
                    let mut roots = polyroots(&coeffs, maxsteps, cleanup, degree * extra);
                    // Mpmath puts real roots first, then complex ones (as does all_roots)
                    // so we make sure this convention holds here, too.
                    let key = |r: &N| {
                        let im = r.im();
                        let sign = if im < 0 { -1 } else { i64::from(im > 0) };
                        let kind = N::from(i64::from(im.truthy()));
                        [kind, r.re(), im.abs(), N::from(sign)]
                    };
                    roots.sort_by(|a, b| {
                        let (a, b) = (key(a), key(b));
                        let differ = a.iter().zip(&b).find(|(a, b)| a != b);
                        match differ {
                            Some((a, b)) if a < b => std::cmp::Ordering::Less,
                            Some(_) => std::cmp::Ordering::Greater,
                            None => std::cmp::Ordering::Equal,
                        }
                    });
                    roots
                })
            });
            let Some(roots) = found else {
                raise(
                    ErrorKind::NoConvergence,
                    format!("convergence to root failed; try n < {n} or maxsteps > {maxsteps}"),
                );
            };
            let prec = ctx::prec();
            roots
                .iter()
                .map(|r| from_mpmath(&r.value(), prec))
                .collect()
        })
    }
}

/// `eps` of `intervals` and `refine_root` must be positive.
pub fn check_eps(eps: Option<&Rational>) {
    if eps.is_some_and(|e| e.signum() <= 0) {
        raise(ErrorKind::ValueError, "'eps' must be a positive rational");
    }
}

/// `real_roots(f)` of an expression.
pub fn real_roots(f: &Expr) -> Vec<Expr> {
    let opt = Options {
        greedy: Some(false),
        ..Options::default()
    };
    let p = catch_any(&[ErrorKind::GeneratorsNeeded], || Poly::from_basic(f, &opt));
    let Ok(p) = p else {
        polynomial_error(format!(
            "Cannot compute real roots of {f}, not a polynomial"
        ));
    };
    if Poly::of(f).is_none() && !p.generator().is_Symbol() {
        polynomial_error("generator must be a Symbol");
    }
    p.real_roots(true)
}
