//! What `systems` needs besides [`crate::need`]: thin wrappers with the
//! arguments and the names of SymPy's functions.

use rsympy_core::compare::py_sort_by;
use rsympy_core::concrete::{self, Limit};
use rsympy_core::containers::tuple;
use rsympy_core::error::{ErrorKind, catch, not_ported, raise, reraise};
use rsympy_core::evalf::evalf;
use rsympy_core::expr::Expr;
use rsympy_core::ops;
use rsympy_core::parsing::eval::sympify_expr;
use rsympy_core::parsing::{Obj, dispatch};
use rsympy_core::polys::domains;
use rsympy_core::polys::options::{self, Options};
use rsympy_core::polys::poly::{self, PolyOr};
use rsympy_core::polys::polyroots::{self, RootsOptions};
use rsympy_core::polys::polytools::{self, Polified};
use rsympy_core::py::PyDict;
use rsympy_core::s;
use rsympy_poly::{Dom, El};

use crate::solvers::{self, Eqs, Flags, Solution, Syms};

pub(crate) use crate::need::*;
pub(crate) use crate::solveset::solvify;
pub(crate) use rsympy_core::matrices::special::casoratian;
pub(crate) use rsympy_core::radsimp::rcollect;

// ---------------------------------------------------------------------------
// For inequalities, polysys, recurr and simplex.

/// A `Poly` (or `PurePoly`), which is a `Basic` object. The methods have
/// SymPy's names.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Poly(pub(crate) Expr);

/// A domain of `sympy.polys.domains`.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Domain(Dom);

/// `poly.rep.to_list()`: lists nested as deep as there are generators.
#[derive(Clone, Debug)]
pub(crate) enum Rep {
    List(Vec<Rep>),
    Element(Dom, El),
}

/// The `Options` that `parallel_poly_from_expr` returns.
#[derive(Clone, Debug)]
pub(crate) struct PolyOptions {
    pub(crate) gens: Vec<Expr>,
    pub(crate) domain: Domain,
}

/// Keyword arguments that go on to polys unread (`domain=`, `extension=`,
/// `gaussian=`, ...).
pub(crate) type PolyArgs = [(String, Obj)];

fn roots_with_multiplicity(o: &Obj) -> Vec<(Expr, usize)> {
    let one = |o: &Obj| {
        let p = dispatch::iterate(o);
        let k = sympify_expr(&p[1]).as_int().and_then(|k| k.as_i64());
        (sympify_expr(&p[0]), k.expect("a multiplicity") as usize)
    };
    dispatch::iterate(o).iter().map(one).collect()
}

#[allow(non_snake_case)]
impl Poly {
    fn of(p: poly::Poly) -> Poly {
        Poly(p.expr())
    }

    fn poly(&self) -> &poly::Poly {
        poly::Poly::of(&self.0).expect("a Poly")
    }

    /// `Poly(e, *gens)`
    pub(crate) fn new(e: &Expr, gens: &[Expr]) -> Poly {
        Poly::of(poly::Poly::with_gens(e, gens))
    }

    /// `Poly(p, *gens, expand=False)` of a Poly `p`
    pub(crate) fn new_unexpanded(p: &Poly, gens: &[Expr]) -> Poly {
        let opt = Options {
            expand: Some(false),
            ..Options::with_gens(gens)
        };
        Poly::of(poly::Poly::from_basic(&p.0, &opt))
    }

    /// `Poly(e, *gens, domain=domain)`
    pub(crate) fn with_domain(e: &Expr, gens: &[Expr], domain: &Domain) -> Poly {
        Poly::of(poly::Poly::with_domain(e, gens, &domain.0))
    }

    /// `e.as_poly(gen)`
    pub(crate) fn as_poly(e: &Expr, gen_: &Expr) -> Option<Poly> {
        match catch(|| Poly::new(e, std::slice::from_ref(gen_))) {
            Ok(p) => Some(p),
            Err(e)
                if e.kind.is_subclass_of(ErrorKind::PolynomialError)
                    || e.kind.is_subclass_of(ErrorKind::GeneratorsNeeded) =>
            {
                None
            }
            Err(e) => reraise(e),
        }
    }

    pub(crate) fn as_expr(&self) -> Expr {
        self.poly().as_expr()
    }

    /// `p.as_expr({gen: value})`
    pub(crate) fn as_expr_with(&self, gen_: &Expr, value: &Expr) -> Expr {
        let mut gens = self.gens();
        let i = self.poly().level_of(gen_);
        gens[i] = value.clone();
        self.poly().as_expr_in(&gens)
    }

    pub(crate) fn gens(&self) -> Vec<Expr> {
        self.poly().gens.clone()
    }

    /// `p.domain`, `p.get_domain()`
    pub(crate) fn domain(&self) -> Domain {
        Domain(self.poly().dom().clone())
    }

    /// `p.degree()`; None is `-oo`, the degree of 0.
    pub(crate) fn degree(&self) -> Option<i64> {
        self.poly().degree(0)
    }

    /// `p.degree(gen)`
    pub(crate) fn degree_of(&self, gen_: &Expr) -> Option<i64> {
        self.poly().degree(self.poly().level_of(gen_))
    }

    /// `p.degree_list()`; None is `-oo`.
    pub(crate) fn degree_list(&self) -> Vec<Option<i64>> {
        let d = self.poly().rep.degree_list();
        d.into_iter().map(|d| (d >= 0).then_some(d)).collect()
    }

    pub(crate) fn LC(&self) -> Expr {
        self.poly().lc()
    }

    /// `p.LT()`: the exponents and the coefficient.
    pub(crate) fn LT(&self) -> (Vec<i64>, Expr) {
        self.poly().terms(None).remove(0)
    }

    /// `p.nth(n)`
    pub(crate) fn nth(&self, n: i64) -> Expr {
        self.poly().nth(&[n])
    }

    pub(crate) fn monoms(&self) -> Vec<Vec<i64>> {
        self.poly().monoms(None)
    }

    pub(crate) fn is_ground(&self) -> bool {
        self.poly().rep.is_ground()
    }

    pub(crate) fn is_zero(&self) -> bool {
        self.poly().rep.is_zero()
    }

    fn method(&self, name: &str, kw: &[(&str, bool)]) -> Obj {
        let kw = kw.iter().map(|(k, v)| (k.to_string(), Obj::Bool(*v)));
        dispatch::method(&Obj::Expr(self.0.clone()), name, vec![], kw.collect())
    }

    /// `p.real_roots(multiple=False)`
    pub(crate) fn real_roots(&self) -> Vec<(Expr, usize)> {
        roots_with_multiplicity(&self.method("real_roots", &[("multiple", false)]))
    }

    /// `p.all_roots(multiple=False, radicals=False)`
    pub(crate) fn all_roots(&self) -> Vec<(Expr, usize)> {
        let kw = [("multiple", false), ("radicals", false)];
        roots_with_multiplicity(&self.method("all_roots", &kw))
    }

    /// `list(p.ground_roots().keys())`
    pub(crate) fn ground_roots(&self) -> Vec<Expr> {
        let d = dispatch::iterate(&self.method("ground_roots", &[]));
        d.iter().map(sympify_expr).collect()
    }

    pub(crate) fn gcd(&self, other: &Poly) -> Poly {
        Poly::of(self.poly().gcd(other.poly()))
    }

    /// `p.ltrim(gen)`
    pub(crate) fn ltrim(&self, gen_: &Expr) -> Poly {
        Poly::of(self.poly().ltrim(self.poly().level_of(gen_)))
    }

    pub(crate) fn set_domain(&self, domain: &Domain) -> Poly {
        Poly::of(self.poly().set_domain(&domain.0))
    }

    pub(crate) fn to_exact(&self) -> Poly {
        Poly::of(self.poly().to_exact())
    }

    /// `p.has_only_gens(*gens)`
    pub(crate) fn has_only_gens(&self, gens: &[Expr]) -> bool {
        self.poly().has_only_gens(gens)
    }

    /// `p.eval({gen: value, ...})`, where a generator is left.
    pub(crate) fn eval(&self, mapping: &[(Expr, Expr)]) -> Poly {
        let mut f = self.poly().clone();
        for (gen_, value) in mapping {
            f = match f.eval(f.level_of(gen_), value) {
                PolyOr::Poly(p) => p,
                PolyOr::Expr(_) => unreachable!("a generator is left"),
            };
        }
        Poly::of(f)
    }

    /// `p.factor_list()`
    pub(crate) fn factor_list(&self) -> (Expr, Vec<(Poly, usize)>) {
        let (c, v) = self.poly().factor_list();
        let v = v.into_iter().map(|(p, k)| (Poly::of(p), k as usize));
        (c, v.collect())
    }

    /// `p.rep.to_list()`
    pub(crate) fn rep_to_list(&self) -> Rep {
        fn list(v: &[El], dom: &Dom) -> Rep {
            let item = |e: &El| match e {
                El::List(v) => list(v, dom),
                e => Rep::Element(dom.clone(), e.clone()),
            };
            Rep::List(v.iter().map(item).collect())
        }
        list(&self.poly().rep.rep, self.poly().dom())
    }

    /// `p + other`
    pub(crate) fn add(&self, other: &Poly) -> Poly {
        Poly::of(self.poly().add(other.poly()))
    }

    /// `p * other`
    pub(crate) fn mul(&self, other: &Poly) -> Poly {
        Poly::of(self.poly().mul(other.poly()))
    }
}

#[allow(non_snake_case)]
impl Domain {
    /// The domain given as `domain=obj`.
    pub(crate) fn from_obj(o: &Obj) -> Domain {
        Domain(options::domain(o))
    }

    /// `ZZ`
    pub(crate) fn zz() -> Domain {
        Domain(Dom::ZZ)
    }

    pub(crate) fn is_Exact(&self) -> bool {
        self.0.is_exact()
    }

    pub(crate) fn is_ZZ(&self) -> bool {
        self.0.is_zz()
    }

    pub(crate) fn is_QQ(&self) -> bool {
        self.0.is_qq()
    }

    pub(crate) fn is_FF(&self) -> bool {
        self.0.is_ff()
    }

    pub(crate) fn is_Numerical(&self) -> bool {
        self.0.is_numerical()
    }

    pub(crate) fn get_exact(&self) -> Domain {
        Domain(self.0.get_exact())
    }

    pub(crate) fn unify(&self, other: &Domain) -> Domain {
        Domain(self.0.unify(&other.0))
    }

    /// `dom.algebraic_field(ext)`
    pub(crate) fn algebraic_field(&self, ext: &Expr) -> Domain {
        match &self.0 {
            Dom::ZZ | Dom::QQ => Domain(domains::algebraic_field(std::slice::from_ref(ext))),
            // AlgebraicField(self.dom, *((self.ext,) + extension))
            Dom::Alg(a) => Domain(domains::algebraic_field(&[
                domains::unwrap(&a.ext),
                ext.clone(),
            ])),
            d => raise(
                ErrorKind::DomainError,
                format!("Cannot create algebraic field over {}", domains::name(d)),
            ),
        }
    }

    /// `a in dom`
    pub(crate) fn contains(&self, a: &Expr) -> bool {
        domains::contains_expr(&self.0, a)
    }
}

/// `a == b` of two coefficients of polynomials over one domain.
pub(crate) fn element_eq(a: &El, b: &El) -> bool {
    a == b
}

/// `a < b` of two elements of `dom`.
pub(crate) fn element_lt(dom: &Dom, a: &El, b: &El) -> bool {
    dom.cmp(a, b).is_lt()
}

/// `parallel_poly_from_expr(exprs, *gens, **args)`
pub(crate) fn parallel_poly_from_expr(
    exprs: &[Expr],
    gens: &[Expr],
    args: &PolyArgs,
) -> (Vec<Poly>, PolyOptions) {
    let gens: Vec<Obj> = gens.iter().cloned().map(Obj::Expr).collect();
    let opt = Options::build(&gens, &args.to_vec());
    match polytools::parallel_poly_from_expr(exprs, &opt) {
        Ok((polys, opt)) => {
            let options = PolyOptions {
                domain: Domain(opt.dom().clone()),
                gens: opt.gens,
            };
            (polys.into_iter().map(Poly::of).collect(), options)
        }
        Err(e) => e.raise(),
    }
}

/// `list(groebner(F, *gens, polys=True))`; the items of `F` may be Polys.
/// (`groebner` returns a `GroebnerBasis`, whose items are Polys when `F`
/// had one.)
pub(crate) fn groebner(f: &[Expr], gens: &[Expr]) -> Vec<Poly> {
    let mut args = vec![Obj::list(f.iter().cloned().map(Obj::Expr).collect())];
    args.extend(gens.iter().cloned().map(Obj::Expr));
    let g = dispatch::object("sympy.polys.polytools.groebner", false);
    let kw = vec![("polys".to_string(), Obj::Bool(true))];
    let basis = dispatch::iterate(&dispatch::call(&g, args, kw));
    basis.iter().map(|p| Poly(sympify_expr(p))).collect()
}

/// `list(roots(f, *gens, filter='Z', predicate=lambda r: r >= 0).keys())`
pub(crate) fn nonnegative_integer_roots(f: &Expr, gens: &[Expr]) -> Vec<Expr> {
    let gens: Vec<Obj> = gens.iter().cloned().map(Obj::Expr).collect();
    let predicate = |r: &Expr| ops::ge(r, &s::zero()).truthy();
    let options = RootsOptions {
        filter: Some("Z".to_string()),
        predicate: Some(&predicate),
        ..RootsOptions::default()
    };
    polyroots::roots(f, &gens, &options)
        .keys()
        .cloned()
        .collect()
}

fn computed<T>(name: &str, r: Polified<T>) -> T {
    r.unwrap_or_else(|e| e.computation_failed(name))
}

/// `sqf_part(f)`
pub(crate) fn sqf_part(f: &Expr) -> Expr {
    let r = polytools::poly_from_expr(f, &Options::default());
    computed("sqf_part", r).0.sqf_part().as_expr()
}

/// `quo(f, g, *gens)`
pub(crate) fn quo(f: &Expr, g: &Expr, gens: &[Expr]) -> Expr {
    let r = polytools::pair_from_expr(f, g, &options(gens, &[]));
    let (f, g, opt) = computed("quo", r);
    f.quo(&g, opt.auto()).as_expr()
}

/// `gcd(f, g, *gens)`
pub(crate) fn gcd_gens(f: &Expr, g: &Expr, gens: &[Expr]) -> Expr {
    polytools::gcd(f, g, &options(gens, &[])).0.as_expr()
}

/// `lcm(f, g, *gens)`
pub(crate) fn lcm_gens(f: &Expr, g: &Expr, gens: &[Expr]) -> Expr {
    polytools::lcm(f, g, &options(gens, &[])).0.as_expr()
}

/// `resultant(f, g, *gens)`
pub(crate) fn resultant(f: &Expr, g: &Expr, gens: &[Expr]) -> Expr {
    let r = polytools::pair_from_expr(f, g, &options(gens, &[]));
    let (f, g, _) = computed("resultant", r);
    f.resultant(&g).as_expr()
}

/// `sympy.polys.polyutils._nsort(roots)`
pub(crate) fn nsort(roots: &[Expr]) -> Vec<Expr> {
    nsort_keyed(roots).into_iter().map(|(_, r)| r).collect()
}

/// `_nsort(roots, separated=True)`: the real and the other roots.
pub(crate) fn nsort_separated(roots: &[Expr]) -> (Vec<Expr>, Vec<Expr>) {
    let (i, r): (Vec<_>, Vec<_>) = nsort_keyed(roots).into_iter().partition(|(k, _)| k.0);
    let bare = |v: Vec<(RootKey, Expr)>| v.into_iter().map(|(_, r)| r).collect();
    (bare(r), bare(i))
}

/// `(1 if im else 0, re, im)` of a root.
type RootKey = (bool, Expr, Expr);

fn nsort_keyed(roots: &[Expr]) -> Vec<(RootKey, Expr)> {
    if !roots.iter().all(Expr::is_number) {
        raise(ErrorKind::NotImplementedError, "");
    }
    // get the real part of the evaluated real and imaginary parts of each root
    let part = |e: &Expr| evalf(e, 2).as_real_imag().0;
    let mut keyed: Vec<(RootKey, Expr)> = roots
        .iter()
        .map(|root| {
            let (re, im) = root.as_real_imag();
            let (re, im) = (part(&re), part(&im));
            ((im.truthy(), re, im), root.clone())
        })
        .collect();
    // make sure the parts were computed with precision
    if roots.len() > 1 {
        for ((_, re, im), _) in &keyed {
            if [re, im].iter().any(|i| precision(i) == 1) {
                raise(
                    ErrorKind::NotImplementedError,
                    "could not compute root with precision",
                );
            }
        }
    }
    // tuples: decided by the first items that differ
    let lt = |a: &Expr, b: &Expr| ops::lt(a, b).truthy();
    let same = rsympy_core::numbers::py_eq;
    py_sort_by(&mut keyed, |((i, a, b), r), ((j, c, d), q)| {
        if i != j {
            j > i
        } else if !same(a, c) {
            lt(a, c)
        } else if !same(b, d) {
            lt(b, d)
        } else {
            !same(r, q) && lt(r, q)
        }
    });
    keyed
}

/// `i._prec`: -1 for the Numbers that are no Floats.
fn precision(e: &Expr) -> i64 {
    match e.as_float() {
        Some((_, p)) => p,
        None if e.is_Number() => -1,
        None => raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute '_prec'", e.class_name()),
        ),
    }
}

/// `product(f, (k, a, b))`
pub(crate) fn product(f: &Expr, k: &Expr, a: &Expr, b: &Expr) -> Expr {
    let limits = tuple(vec![k.clone(), a.clone(), b.clone()]);
    concrete::products::product(f, &[Limit::Expr(limits)])
}

/// `sympy.calculus.util.periodicity(f, symbol)`
pub(crate) fn periodicity(f: &Expr, symbol: &Expr) -> Option<Expr> {
    match call_by_name("sympy.calculus.util.periodicity", &[f, symbol], vec![]) {
        Obj::None => None,
        o => Some(sympify_expr(&o)),
    }
}

/// `sympy.calculus.util.function_range(f, symbol, domain)`
pub(crate) fn function_range(f: &Expr, symbol: &Expr, domain: &Expr) -> Expr {
    by_name("sympy.calculus.util.function_range", &[f, symbol, domain])
}

/// `sympy.calculus.util.continuous_domain(f, symbol, domain)`
pub(crate) fn continuous_domain(f: &Expr, symbol: &Expr, domain: &Expr) -> Expr {
    by_name(
        "sympy.calculus.util.continuous_domain",
        &[f, symbol, domain],
    )
}

/// `sympy.solvers.solveset.solveset(f, symbol, domain)`
pub(crate) fn solveset(f: &Expr, symbol: &Expr, domain: &Expr) -> Expr {
    crate::solveset::solveset(f, Some(symbol), domain)
}

/// `sympy.solvers.solvers.denoms(eq, *symbols)`, a set
pub(crate) fn denoms(eq: &Expr, symbols: &[Expr]) -> Vec<Expr> {
    solvers::denoms(eq, (!symbols.is_empty()).then_some(symbols))
}

/// The dict of a linear system's solution; `[]` is an empty one.
fn solution_dict(s: Solution) -> PyDict<Expr, Expr> {
    match s {
        Solution::Dict(d) => d,
        s if s.is_empty() => PyDict::new(),
        _ => not_ported("a recurrence whose equations have several solutions"),
    }
}

/// `solve_undetermined_coeffs(equ, coeffs, *syms)`; `[]` is an empty dict.
pub(crate) fn solve_undetermined_coeffs(
    equ: &Expr,
    coeffs: &[Expr],
    syms: &[Expr],
) -> Option<PyDict<Expr, Expr>> {
    solvers::solve_undetermined_coeffs(equ, coeffs, Some(syms), Flags::default())
        .map(solution_dict)
}

/// `solve(equations, *symbols)` for equations linear in the symbols: the
/// dict SymPy returns, or an empty one for `[]`.
pub(crate) fn solve_linear_equations(equations: &[Expr], symbols: &[Expr]) -> PyDict<Expr, Expr> {
    solution_dict(solvers::solve(
        Eqs::Many(equations.to_vec()),
        Syms::Seq(symbols.to_vec()),
        Flags::default(),
    ))
}
