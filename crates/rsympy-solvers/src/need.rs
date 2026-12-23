//! What the solvers call in packages that other people are porting: polys,
//! matrices, simplify, integrals, series.
//!
//! Every function here is a placeholder that raises `NotPortedYet`, with the
//! arguments of SymPy's function. When the real one lands, its body becomes
//! a call to it (or the callers are changed over and it goes away). No
//! algorithm is implemented here.

use rsympy_core::error::not_ported;
use rsympy_core::expr::Expr;
use rsympy_core::py::PyDict;

/// Hints or options, as `(name, value)`.
pub(crate) type Opts<'a> = &'a [(&'a str, bool)];

/// `simplify(e)`
pub(crate) fn simplify(e: &Expr) -> Expr {
    let _ = e;
    not_ported("simplify")
}

/// `together(e)`
pub(crate) fn together(e: &Expr) -> Expr {
    let _ = e;
    not_ported("together")
}

/// `cancel(e)`
pub(crate) fn cancel(e: &Expr) -> Expr {
    let _ = e;
    not_ported("cancel")
}

/// `factor(e)`
pub(crate) fn factor(e: &Expr) -> Expr {
    let _ = e;
    not_ported("factor")
}

/// `radsimp(e)`
pub(crate) fn radsimp(e: &Expr) -> Expr {
    let _ = e;
    not_ported("radsimp")
}

/// `ratsimp(e)`
pub(crate) fn ratsimp(e: &Expr) -> Expr {
    let _ = e;
    not_ported("ratsimp")
}

/// `nsimplify(e)`
pub(crate) fn nsimplify(e: &Expr) -> Expr {
    let _ = e;
    not_ported("nsimplify")
}

/// `sqrtdenest(e)`
pub(crate) fn sqrtdenest(e: &Expr) -> Expr {
    let _ = e;
    not_ported("sqrtdenest")
}

/// `besselsimp(e)`
pub(crate) fn besselsimp(e: &Expr) -> Expr {
    let _ = e;
    not_ported("besselsimp")
}

/// `hyperexpand(e)`
pub(crate) fn hyperexpand(e: &Expr) -> Expr {
    let _ = e;
    not_ported("hyperexpand")
}

/// `trigsimp(e)`
pub(crate) fn trigsimp(e: &Expr) -> Expr {
    let _ = e;
    not_ported("trigsimp")
}

/// `TR1(e)`
pub(crate) fn tr1(e: &Expr) -> Expr {
    let _ = e;
    not_ported("TR1")
}

/// `TR2i(e)`
pub(crate) fn tr2i(e: &Expr) -> Expr {
    let _ = e;
    not_ported("TR2i")
}

/// `TR10(e)`
pub(crate) fn tr10(e: &Expr) -> Expr {
    let _ = e;
    not_ported("TR10")
}

/// `TR11(e)`
pub(crate) fn tr11(e: &Expr) -> Expr {
    let _ = e;
    not_ported("TR11")
}

/// `factor(e, *gens, **opts)`
pub(crate) fn factor_gens(e: &Expr, gens: &[Expr], opts: Opts) -> Expr {
    let _ = (e, gens, opts);
    not_ported("factor")
}

/// `powdenest(e, force=force)`
pub(crate) fn powdenest(e: &Expr, force: bool) -> Expr {
    let _ = (e, force);
    not_ported("powdenest")
}

/// `separatevars(e, symbols, dict, force)`
pub(crate) fn separatevars(
    e: &Expr,
    symbols: &[Expr],
    dict: bool,
    force: bool,
) -> Option<PyDict<Expr, Expr>> {
    let _ = (e, symbols, dict, force);
    not_ported("separatevars")
}

/// `separatevars(e, force=force)`
pub(crate) fn separatevars_expr(e: &Expr, force: bool) -> Expr {
    let _ = (e, force);
    not_ported("separatevars")
}

/// `posify(e)`
pub(crate) fn posify(e: &Expr) -> (Expr, PyDict<Expr, Expr>) {
    let _ = e;
    not_ported("posify")
}

/// `hypersimp(f, k)`
pub(crate) fn hypersimp(f: &Expr, k: &Expr) -> Option<Expr> {
    let _ = (f, k);
    not_ported("hypersimp")
}

/// `hypersimilar(f, g, k)`
pub(crate) fn hypersimilar(f: &Expr, g: &Expr, k: &Expr) -> bool {
    let _ = (f, g, k);
    not_ported("hypersimilar")
}

/// `roots(f, *gens, **opts)`
pub(crate) fn roots(f: &Expr, gens: &[Expr], opts: Opts) -> PyDict<Expr, usize> {
    let _ = (f, gens, opts);
    not_ported("roots")
}

/// `gcd(a, b)`
pub(crate) fn gcd(a: &Expr, b: &Expr) -> Expr {
    let _ = (a, b);
    not_ported("gcd")
}

/// `div(f, g, *gens)`
pub(crate) fn div(f: &Expr, g: &Expr, gens: &[Expr]) -> (Expr, Expr) {
    let _ = (f, g, gens);
    not_ported("div")
}

/// `integrate(f, x)`
pub(crate) fn integrate(f: &Expr, x: &Expr) -> Expr {
    let _ = (f, x);
    not_ported("integrate")
}

/// `limit(e, z, z0, dir)`
pub(crate) fn limit(e: &Expr, z: &Expr, z0: &Expr, dir: &str) -> Expr {
    let _ = (e, z, z0, dir);
    not_ported("limit")
}

/// `series(e, x, x0, n)`
pub(crate) fn series(e: &Expr, x: &Expr, x0: &Expr, n: i64) -> Expr {
    let _ = (e, x, x0, n);
    not_ported("series")
}

/// `factor_list(f, *gens)`
pub(crate) fn factor_list(f: &Expr, gens: &[Expr]) -> (Expr, Vec<(Expr, usize)>) {
    let _ = (f, gens);
    not_ported("factor_list")
}

// ---------------------------------------------------------------------------
// For inequalities, polysys, recurr and simplex.

/// A `Poly` (or `PurePoly`), which is a `Basic` object. The methods have
/// SymPy's names and are all placeholders.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Poly(pub(crate) Expr);

/// A domain of `sympy.polys.domains`.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Domain {
    _private: (),
}

/// An element of a domain, as `poly.rep` holds it.
#[derive(Clone, Debug)]
pub(crate) struct DomainElement {
    _private: (),
}

/// `poly.rep.to_list()`: lists nested as deep as there are generators.
#[derive(Clone, Debug)]
pub(crate) enum Rep {
    List(Vec<Rep>),
    Element(DomainElement),
}

/// The `Options` that `parallel_poly_from_expr` returns.
#[derive(Clone, Debug)]
pub(crate) struct PolyOptions {
    pub(crate) gens: Vec<Expr>,
    pub(crate) domain: Domain,
}

/// Keyword arguments that go on to polys unread (`domain=`, `extension=`,
/// `gaussian=`, ...).
pub(crate) type PolyArgs = [(String, rsympy_core::parsing::Obj)];

/// `a == b` of two domain elements.
pub(crate) fn element_eq(a: &DomainElement, b: &DomainElement) -> bool {
    let _ = (a, b);
    not_ported("a domain element's __eq__")
}

/// `a < b` of two domain elements.
pub(crate) fn element_lt(a: &DomainElement, b: &DomainElement) -> bool {
    let _ = (a, b);
    not_ported("a domain element's __lt__")
}

#[allow(non_snake_case)]
impl Poly {
    /// `Poly(e, *gens)`
    pub(crate) fn new(e: &Expr, gens: &[Expr]) -> Poly {
        let _ = (e, gens);
        not_ported("Poly")
    }

    /// `Poly(p, *gens, expand=False)` of a Poly `p`
    pub(crate) fn new_unexpanded(p: &Poly, gens: &[Expr]) -> Poly {
        let _ = (p, gens);
        not_ported("Poly")
    }

    /// `Poly(e, *gens, domain=domain)`
    pub(crate) fn with_domain(e: &Expr, gens: &[Expr], domain: &Domain) -> Poly {
        let _ = (e, gens, domain);
        not_ported("Poly")
    }

    /// `e.as_poly(gen)`
    pub(crate) fn as_poly(e: &Expr, gen_: &Expr) -> Option<Poly> {
        let _ = (e, gen_);
        not_ported("Expr.as_poly")
    }

    pub(crate) fn as_expr(&self) -> Expr {
        not_ported("Poly.as_expr")
    }

    /// `p.as_expr({gen: value})`
    pub(crate) fn as_expr_with(&self, gen_: &Expr, value: &Expr) -> Expr {
        let _ = (gen_, value);
        not_ported("Poly.as_expr")
    }

    pub(crate) fn gens(&self) -> Vec<Expr> {
        not_ported("Poly.gens")
    }

    /// `p.domain`, `p.get_domain()`
    pub(crate) fn domain(&self) -> Domain {
        not_ported("Poly.domain")
    }

    /// `p.degree()`; None is `-oo`, the degree of 0.
    pub(crate) fn degree(&self) -> Option<i64> {
        not_ported("Poly.degree")
    }

    /// `p.degree(gen)`
    pub(crate) fn degree_of(&self, gen_: &Expr) -> Option<i64> {
        let _ = gen_;
        not_ported("Poly.degree")
    }

    /// `p.degree_list()`; None is `-oo`.
    pub(crate) fn degree_list(&self) -> Vec<Option<i64>> {
        not_ported("Poly.degree_list")
    }

    pub(crate) fn LC(&self) -> Expr {
        not_ported("Poly.LC")
    }

    /// `p.LT()`: the exponents and the coefficient.
    pub(crate) fn LT(&self) -> (Vec<i64>, Expr) {
        not_ported("Poly.LT")
    }

    /// `p.nth(n)`
    pub(crate) fn nth(&self, n: i64) -> Expr {
        let _ = n;
        not_ported("Poly.nth")
    }

    pub(crate) fn monoms(&self) -> Vec<Vec<i64>> {
        not_ported("Poly.monoms")
    }

    pub(crate) fn is_ground(&self) -> bool {
        not_ported("Poly.is_ground")
    }

    pub(crate) fn is_zero(&self) -> bool {
        not_ported("Poly.is_zero")
    }

    /// `p.real_roots(multiple=False)`
    pub(crate) fn real_roots(&self) -> Vec<(Expr, usize)> {
        not_ported("Poly.real_roots")
    }

    /// `p.all_roots(multiple=False, radicals=False)`
    pub(crate) fn all_roots(&self) -> Vec<(Expr, usize)> {
        not_ported("Poly.all_roots")
    }

    pub(crate) fn ground_roots(&self) -> PyDict<Expr, usize> {
        not_ported("Poly.ground_roots")
    }

    pub(crate) fn gcd(&self, other: &Poly) -> Poly {
        let _ = other;
        not_ported("Poly.gcd")
    }

    /// `p.ltrim(gen)`
    pub(crate) fn ltrim(&self, gen_: &Expr) -> Poly {
        let _ = gen_;
        not_ported("Poly.ltrim")
    }

    pub(crate) fn set_domain(&self, domain: &Domain) -> Poly {
        let _ = domain;
        not_ported("Poly.set_domain")
    }

    pub(crate) fn to_exact(&self) -> Poly {
        not_ported("Poly.to_exact")
    }

    /// `p.has_only_gens(*gens)`
    pub(crate) fn has_only_gens(&self, gens: &[Expr]) -> bool {
        let _ = gens;
        not_ported("Poly.has_only_gens")
    }

    /// `p.eval({gen: value, ...})`, where a generator is left.
    pub(crate) fn eval(&self, mapping: &[(Expr, Expr)]) -> Poly {
        let _ = mapping;
        not_ported("Poly.eval")
    }

    /// `p.factor_list()`
    pub(crate) fn factor_list(&self) -> (Expr, Vec<(Poly, usize)>) {
        not_ported("Poly.factor_list")
    }

    /// `p.rep.to_list()`
    pub(crate) fn rep_to_list(&self) -> Rep {
        not_ported("Poly.rep.to_list")
    }

    /// `p + other`
    pub(crate) fn add(&self, other: &Poly) -> Poly {
        let _ = other;
        not_ported("Poly.__add__")
    }

    /// `p * other`
    pub(crate) fn mul(&self, other: &Poly) -> Poly {
        let _ = other;
        not_ported("Poly.__mul__")
    }
}

#[allow(non_snake_case)]
impl Domain {
    /// The domain given as `domain=obj`.
    pub(crate) fn from_obj(o: &rsympy_core::parsing::Obj) -> Domain {
        let _ = o;
        not_ported("the option domain of Poly")
    }

    /// `ZZ`
    pub(crate) fn zz() -> Domain {
        not_ported("ZZ")
    }

    pub(crate) fn is_Exact(&self) -> bool {
        not_ported("Domain.is_Exact")
    }

    pub(crate) fn is_ZZ(&self) -> bool {
        not_ported("Domain.is_ZZ")
    }

    pub(crate) fn is_QQ(&self) -> bool {
        not_ported("Domain.is_QQ")
    }

    pub(crate) fn is_FF(&self) -> bool {
        not_ported("Domain.is_FF")
    }

    pub(crate) fn is_Numerical(&self) -> bool {
        not_ported("Domain.is_Numerical")
    }

    pub(crate) fn get_exact(&self) -> Domain {
        not_ported("Domain.get_exact")
    }

    pub(crate) fn unify(&self, other: &Domain) -> Domain {
        let _ = other;
        not_ported("Domain.unify")
    }

    /// `dom.algebraic_field(ext)`
    pub(crate) fn algebraic_field(&self, ext: &Expr) -> Domain {
        let _ = ext;
        not_ported("Domain.algebraic_field")
    }

    /// `a in dom`
    pub(crate) fn contains(&self, a: &Expr) -> bool {
        let _ = a;
        not_ported("Domain.__contains__")
    }
}

/// `parallel_poly_from_expr(exprs, *gens, **args)`
pub(crate) fn parallel_poly_from_expr(
    exprs: &[Expr],
    gens: &[Expr],
    args: &PolyArgs,
) -> (Vec<Poly>, PolyOptions) {
    let _ = (exprs, gens, args);
    not_ported("parallel_poly_from_expr")
}

/// `list(groebner(F, *gens, polys=True))`; the items of `F` may be Polys.
/// (`groebner` returns a `GroebnerBasis`, whose items are Polys when `F`
/// had one.)
pub(crate) fn groebner(f: &[Expr], gens: &[Expr]) -> Vec<Poly> {
    let _ = (f, gens);
    not_ported("groebner")
}

/// `list(roots(f, *gens, filter='Z', predicate=lambda r: r >= 0).keys())`
pub(crate) fn nonnegative_integer_roots(f: &Expr, gens: &[Expr]) -> Vec<Expr> {
    let _ = (f, gens);
    not_ported("roots")
}

/// `sqf_part(f)`
pub(crate) fn sqf_part(f: &Expr) -> Expr {
    let _ = f;
    not_ported("sqf_part")
}

/// `quo(f, g, *gens)`
pub(crate) fn quo(f: &Expr, g: &Expr, gens: &[Expr]) -> Expr {
    let _ = (f, g, gens);
    not_ported("quo")
}

/// `gcd(f, g, *gens)`
pub(crate) fn gcd_gens(f: &Expr, g: &Expr, gens: &[Expr]) -> Expr {
    let _ = (f, g, gens);
    not_ported("gcd")
}

/// `lcm(f, g, *gens)`
pub(crate) fn lcm_gens(f: &Expr, g: &Expr, gens: &[Expr]) -> Expr {
    let _ = (f, g, gens);
    not_ported("lcm")
}

/// `resultant(f, g, *gens)`
pub(crate) fn resultant(f: &Expr, g: &Expr, gens: &[Expr]) -> Expr {
    let _ = (f, g, gens);
    not_ported("resultant")
}

/// `sympy.polys.polyutils._nsort(roots)`
pub(crate) fn nsort(roots: &[Expr]) -> Vec<Expr> {
    let _ = roots;
    not_ported("_nsort")
}

/// `_nsort(roots, separated=True)`: the real and the other roots.
pub(crate) fn nsort_separated(roots: &[Expr]) -> (Vec<Expr>, Vec<Expr>) {
    let _ = roots;
    not_ported("_nsort")
}

/// `rcollect(e, *vars)`
pub(crate) fn rcollect(e: &Expr, vars: &[Expr]) -> Expr {
    let _ = (e, vars);
    not_ported("rcollect")
}

/// `product(f, (k, a, b))`
pub(crate) fn product(f: &Expr, k: &Expr, a: &Expr, b: &Expr) -> Expr {
    let _ = (f, k, a, b);
    not_ported("product")
}

/// `casoratian(seqs, n, zero=zero)`
pub(crate) fn casoratian(seqs: &[Expr], n: &Expr, zero: bool) -> Expr {
    let _ = (seqs, n, zero);
    not_ported("casoratian")
}

/// `sympy.calculus.util.periodicity(f, symbol)`
pub(crate) fn periodicity(f: &Expr, symbol: &Expr) -> Option<Expr> {
    let _ = (f, symbol);
    not_ported("periodicity")
}

/// `sympy.calculus.util.function_range(f, symbol, domain)`
pub(crate) fn function_range(f: &Expr, symbol: &Expr, domain: &Expr) -> Expr {
    let _ = (f, symbol, domain);
    not_ported("function_range")
}

/// `sympy.calculus.util.continuous_domain(f, symbol, domain)`
pub(crate) fn continuous_domain(f: &Expr, symbol: &Expr, domain: &Expr) -> Expr {
    let _ = (f, symbol, domain);
    not_ported("continuous_domain")
}

/// `sympy.solvers.solveset.solvify(f, symbol, domain)`
pub(crate) fn solvify(f: &Expr, symbol: &Expr, domain: &Expr) -> Option<Vec<Expr>> {
    let _ = (f, symbol, domain);
    not_ported("solvify")
}

/// `sympy.solvers.solveset.solveset(f, symbol, domain)`
pub(crate) fn solveset(f: &Expr, symbol: &Expr, domain: &Expr) -> Expr {
    let _ = (f, symbol, domain);
    not_ported("solveset")
}

/// `sympy.solvers.solvers.denoms(eq, *symbols)`, a set
pub(crate) fn denoms(eq: &Expr, symbols: &[Expr]) -> Vec<Expr> {
    let _ = (eq, symbols);
    not_ported("denoms")
}

/// `solve_undetermined_coeffs(equ, coeffs, *syms)`; `[]` is an empty dict.
pub(crate) fn solve_undetermined_coeffs(
    equ: &Expr,
    coeffs: &[Expr],
    syms: &[Expr],
) -> Option<PyDict<Expr, Expr>> {
    let _ = (equ, coeffs, syms);
    not_ported("solve_undetermined_coeffs")
}

/// `solve(equations, *symbols)` for equations linear in the symbols: the
/// dict SymPy returns, or an empty one for `[]`.
pub(crate) fn solve_linear_equations(equations: &[Expr], symbols: &[Expr]) -> PyDict<Expr, Expr> {
    let _ = (equations, symbols);
    not_ported("solve")
}
