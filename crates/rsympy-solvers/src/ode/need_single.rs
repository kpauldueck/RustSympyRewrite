//! What `ode/single.rs`, `nonhomogeneous.rs`, `riccati.rs`,
//! `hypergeometric.rs` and `lie_group.rs` call in other packages, on top of
//! `crate::need`: thin wrappers with SymPy's names, and [`Poly`] in the one
//! generator that these modules use.

use rsympy_core::Tag;
use rsympy_core::error::{ErrorKind, raise};
use rsympy_core::expr::Expr;
use rsympy_core::linear::lin_eq2dict;
use rsympy_core::parsing::Obj;
use rsympy_core::polys::constructor::construct_domain;
use rsympy_core::polys::options::{Extension, Options};
use rsympy_core::polys::polyroots::{self, RootsOptions};
use rsympy_core::polys::solvers::{Row, sdm_irref};
use rsympy_core::polys::{domains, poly, polytools};
use rsympy_core::py::PyDict;
use rsympy_core::symbol::symbol;
use rsympy_core::{add::add, s};

pub(crate) use rsympy_core::functions::special::bessel::{airyai, airybi, besselj, bessely};
pub(crate) use rsympy_core::functions::special::hyper::hyper;

use crate::recorded;
use crate::solvers::{Eqs, Flags, Solution, Syms, with_diffx};

pub(crate) use super::ode::{Sols, ode_sol_simplicity, odesimp};
pub(crate) use super::subscheck::sub_func_doit;
pub(crate) use crate::need::{
    SolveFlags, gcd, hyperexpand, posify, separatevars_expr, solve_one, together,
};

/// Whether `e` is a Rational times integer powers of distinct commutative
/// generators that `cancel`, `factor` and `simplify` of a polynomial leave
/// alone: Symbols, `f(x)`, and derivatives of such.
///
/// `cancel` and `factor` write such a monomial as `P/Q` and build the same
/// product again, whatever its content, so the answer is `e` itself.
fn is_monomial(e: &Expr) -> bool {
    let is_gen = |b: &Expr| {
        let plain = |f: &Expr| {
            f.is_Symbol() || f.is_a(Tag::AppliedUndef) && f.args().iter().all(Expr::is_Symbol)
        };
        b.is_commutative() == Some(true) && (plain(b) || b.is_Derivative() && plain(b.arg(0)))
    };
    let is_factor = |f: &Expr| {
        f.is_Rational() || is_gen(f) || f.is_Pow() && is_gen(f.arg(0)) && f.arg(1).is_Integer()
    };
    match e.is_Mul() {
        true => e.args().iter().all(is_factor),
        false => is_factor(e),
    }
}

/// `cancel(e)`; the answers that need no polynomials are given here.
pub(crate) fn cancel(e: &Expr) -> Expr {
    // if f.is_Number or isinstance(f, Relational) or not isinstance(f, Expr)
    if e.is_Number() || e.is_a(Tag::Relational) || !e.is_a(Tag::Expr) || is_monomial(e) {
        return e.clone();
    }
    crate::need::cancel(e)
}

/// `factor(e)`; the answers that need no polynomials are given here.
pub(crate) fn factor(e: &Expr) -> Expr {
    if e.is_Rational() || is_monomial(e) {
        return e.clone();
    }
    crate::need::factor(e)
}

/// `simplify(e)`; the answers that need no simplification are given here.
pub(crate) fn simplify(e: &Expr) -> Expr {
    // Atom._eval_simplify returns self
    if e.is_Atom() {
        return e.clone();
    }
    crate::need::simplify(e)
}

/// The key `'coeff'` of `separatevars(dict=True)`, which has no symbol: the
/// dict's keys are expressions here, so it is `Symbol('coeff')`.
pub(crate) fn coeff_key() -> Expr {
    symbol("coeff")
}

/// `separatevars(e, symbols=symbols, dict=True)`.
pub(crate) fn separatevars_dict(e: &Expr, symbols: &[Expr]) -> Option<PyDict<Expr, Expr>> {
    crate::need::separatevars(e, symbols, true, false)
}

/// `powdenest(e, force=True)` or, without `force`, `powdenest(e)`.
pub(crate) fn powdenest(e: &Expr, force: bool) -> Expr {
    if force {
        crate::need::powdenest(e, true)
    } else {
        rsympy_core::powsimp::powdenest(e)
    }
}

/// `solve(eq, func, simplify=False)` where `d` in `eq` stands for the class
/// `diffx` of `NthAlgebraic`: a function of one argument whose
/// `inverse()(expr)` is `Integral(expr, var) + Dummy('C')`.
pub(crate) fn solve_diffx(eq: &Expr, func: &Expr, var: &Expr) -> Vec<Expr> {
    let flags = Flags {
        simplify: Some(false),
        ..Flags::default()
    };
    with_diffx(var, || crate::solvers::solve_for(eq, func, flags))
}

/// `solve(fs, symbols)` for a linear system: the solution as a dict (empty
/// for none). Of a system that is not linear, the first solution.
pub(crate) fn solve_linear(fs: &[Expr], symbols: &[Expr]) -> PyDict<Expr, Expr> {
    if recorded::active() {
        let sols = crate::need::solve_dicts(fs, symbols);
        return sols.into_iter().next().unwrap_or_default();
    }
    let syms = Syms::Seq(symbols.to_vec());
    let zip = |v: Vec<Expr>| symbols.iter().cloned().zip(v).collect();
    match crate::solvers::solve(Eqs::Many(fs.to_vec()), syms, Flags::default()) {
        Solution::Dict(d) => d,
        Solution::Dicts(v) => v.into_iter().next().unwrap_or_default(),
        Solution::Tuples(v) => v.into_iter().next().map(zip).unwrap_or_default(),
        Solution::List(v) if v.is_empty() => PyDict::new(),
        // (a value where the callers want a dict or a list of dicts)
        s => raise(
            ErrorKind::AttributeError,
            format!("{s:?} has no attribute 'values'"),
        ),
    }
}

/// `dsolve(eq, func)`.
pub(crate) fn dsolve(eq: &Expr, func: &Expr) -> Sols {
    super::ode::dsolve(eq, Some(func))
}

/// `checkinfsol(eq, [inf], func=func, order=1)[0][0]`.
pub(crate) fn checkinfsol(eq: &Expr, inf: &PyDict<Expr, Expr>, func: &Expr) -> bool {
    super::ode::checkinfsol(eq, std::slice::from_ref(inf), Some(func), Some(1))[0].0
}

/// `pdsolve(eq, func=func)`.
pub(crate) fn pdsolve(eq: &Expr, func: &Expr) -> Expr {
    match crate::pde::pdsolve(eq, Some(func), "default", None) {
        crate::pde::PdsolveResult::Sol(e) => e,
        crate::pde::PdsolveResult::All { .. } => unreachable!("one hint"),
    }
}

/// `wronskian(functions, var)`.
pub(crate) fn wronskian(functions: &[Expr], var: &Expr) -> Expr {
    if recorded::active() {
        let args: Vec<&Expr> = functions.iter().chain([var]).collect();
        return recorded::expr("wronskian", &args);
    }
    rsympy_core::matrices::special::wronskian(functions, var, "bareiss")
}

/// `trigsimp(e, deep=True, recursive=recursive)`.
pub(crate) fn trigsimp_deep(e: &Expr, recursive: bool) -> Expr {
    let flags = if recursive { "deep,recursive" } else { "deep" };
    recorded::or_flags("trigsimp", &[e], flags, || {
        let kw = |k: &str, v| (k.to_string(), Obj::Bool(v));
        let mut kws = vec![kw("deep", true)];
        if recursive {
            kws.push(kw("recursive", true));
        }
        let r = crate::need::call_by_name("sympy.simplify.trigsimp.trigsimp", &[e], kws);
        rsympy_core::parsing::eval::sympify_expr(&r)
    })
}

/// `integrate(f, x)`.
pub(crate) fn integrate(f: &Expr, x: &Expr) -> Expr {
    crate::need::integrate(f, x)
}

/// `div(f, g)` without generators.
pub(crate) fn div(f: &Expr, g: &Expr) -> (Expr, Expr) {
    crate::need::div(f, g, &[])
}

/// `Expr.cancel(extension=True)`.
pub(crate) fn cancel_extension(e: &Expr) -> Expr {
    recorded::or("cancel(extension=True)", &[e], || {
        let opt = Options {
            extension: Some(Extension::True),
            ..Options::default()
        };
        polytools::cancel_with(e, &opt, true)
    })
}

/// `linsolve(eqs, syms)`: the one solution, or `None` for the empty set.
pub(crate) fn linsolve(eqs: &[Expr], syms: &[Expr]) -> Option<Vec<Expr>> {
    if recorded::active() {
        let args: Vec<&Expr> = eqs.iter().chain(syms).collect();
        let flags = eqs.len().to_string();
        return recorded::rows("linsolve", &args, &flags).into_iter().next();
    }
    if syms.is_empty() {
        raise(
            ErrorKind::ValueError,
            "When passing a system of equations, the explicit symbols for which a solution \
             is being sought must be given as a sequence, too.",
        );
    }
    // `_linsolve(eqs, syms)` of sympy.polys.matrices.linsolve, for
    // expressions that are no Equality
    let nsyms = syms.len();
    let (consts, dicts): (Vec<Expr>, Vec<PyDict<Expr, Expr>>) = eqs
        .iter()
        .map(|e| {
            lin_eq2dict(e, syms)
                .unwrap_or_else(|| raise(ErrorKind::NonlinearError, format!("nonlinear term: {e}")))
        })
        .unzip();
    // sympy_dict_to_dm
    let mut elems: Vec<Expr> = Vec::new();
    for e in consts.iter().chain(dicts.iter().flat_map(PyDict::values)) {
        if !elems.contains(e) {
            elems.push(e.clone());
        }
    }
    let opt = Options {
        field: Some(true),
        extension: Some(Extension::True),
        ..Options::default()
    };
    let (k, values) = construct_domain(&elems, &opt);
    if !k.is_exact() {
        rsympy_core::error::not_ported("linsolve with Floats");
    }
    let el = |e: &Expr| &values[elems.iter().position(|i| i == e).expect("an element")];
    let rows = dicts.iter().zip(&consts).map(|(d, c)| {
        let at = |s: &Expr| syms.iter().position(|i| i == s).expect("a symbol");
        let mut row: Row = d.iter().map(|(s, c)| (at(s), el(c).clone())).collect();
        if c.truthy() {
            row.insert(nsyms, k.neg(el(c)));
        }
        row
    });
    let rref = sdm_irref(rows.collect(), &k);
    // No solution:
    if rref.pivots.last() == Some(&nsyms) {
        return None;
    }
    // Collect together terms from particular and nullspace:
    let mut sol: Vec<Vec<Expr>> = vec![vec![]; nsyms];
    for (row, pivot) in rref.rows.iter().zip(&rref.pivots) {
        for (j, v) in row {
            if *j == nsyms {
                sol[*pivot].push(domains::to_sympy(&k, v));
            } else if j != pivot {
                sol[*pivot].push(&syms[*j] * domains::to_sympy(&k, &k.neg(v)));
            }
        }
    }
    for j in (0..nsyms).filter(|j| !rref.pivots.contains(j)) {
        sol[j].push(syms[j].clone());
    }
    Some(sol.into_iter().map(add).collect())
}

/// `isinstance(root, RootOf)`.
pub(crate) fn is_rootof(root: &Expr) -> bool {
    root.class_name() == "ComplexRootOf"
}

/// `Poly` in one generator.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Poly(poly::Poly);

/// `Options` with `extension=True`.
fn extension(gens: &[Expr]) -> Options {
    Options {
        extension: Some(Extension::True),
        ..Options::with_gens(gens)
    }
    .done()
}

impl Poly {
    /// `Poly(e, x)`.
    pub(crate) fn new(e: &Expr, x: &Expr) -> Poly {
        Poly(poly::Poly::with_gens(e, std::slice::from_ref(x)))
    }

    /// `Poly(e, x, extension=True)`.
    pub(crate) fn extension(e: &Expr, x: &Expr) -> Poly {
        let opt = extension(std::slice::from_ref(x));
        Poly(poly::Poly::from_basic(e, &opt))
    }

    /// The polynomial that a Python argument is.
    pub(crate) fn from_obj(o: &Obj) -> Option<Poly> {
        match o {
            Obj::Expr(e) => poly::Poly::of(e).cloned().map(Poly),
            _ => None,
        }
    }

    /// The object as a node.
    pub(crate) fn node(&self) -> Expr {
        self.0.expr()
    }

    /// `Poly(K.gens, x, domain=K) + Poly(x**len(syms), x, domain=K)` with
    /// `K = ZZ[syms]`: `syms[-1] + ... + syms[0]*x**(m - 1) + x**m`.
    pub(crate) fn monic_over(syms: &[Expr], x: &Expr) -> Poly {
        let zz = rsympy_poly::Dom::ZZ;
        if syms.is_empty() {
            // (SymPy's domain is ZZ[] then, a ring without generators)
            return Poly(poly::Poly::with_domain(
                &s::one(),
                std::slice::from_ref(x),
                &zz,
            ));
        }
        let k = domains::poly_ring(&zz, syms);
        let m = syms.len() as i64;
        let term = |(i, c): (usize, &Expr)| c * x.powi(m - 1 - i as i64);
        let mut terms: Vec<Expr> = syms.iter().enumerate().map(term).collect();
        terms.push(x.powi(m));
        let e = add(terms);
        Poly(poly::Poly::with_domain(&e, std::slice::from_ref(x), &k))
    }

    /// `Poly(coeffs, x)`, highest degree first.
    pub(crate) fn from_list(coeffs: &[Expr], x: &Expr) -> Poly {
        let opt = Options::with_gens(std::slice::from_ref(x));
        let (dom, v) = poly::coefficients(coeffs.iter(), &opt);
        Poly(poly::Poly::from_list(v, &dom, &opt))
    }

    /// `self.degree()`; `None` for the zero polynomial's `-oo`.
    pub(crate) fn degree(&self) -> Option<i64> {
        self.0.degree(0)
    }

    /// `self.expr`
    pub(crate) fn expr(&self) -> Expr {
        self.0.as_expr()
    }

    /// `self.LC()`
    pub(crate) fn lc(&self) -> Expr {
        self.0.lc()
    }

    /// `self.all_coeffs()`
    pub(crate) fn all_coeffs(&self) -> Vec<Expr> {
        self.0.all_coeffs()
    }

    /// `self.free_symbols`
    pub(crate) fn free_symbols(&self) -> Vec<Expr> {
        self.0.free_symbols()
    }

    /// `self == 0`
    pub(crate) fn is_zero(&self) -> bool {
        self.degree().is_none()
    }

    /// `self.transform(p, q)`
    pub(crate) fn transform(&self, p: &Poly, q: &Poly) -> Poly {
        Poly(self.0.transform(&p.0, &q.0))
    }

    /// `self.cancel(den, include=True)`
    pub(crate) fn cancel(&self, den: &Poly) -> (Poly, Poly) {
        let (p, q) = self.0.cancel_include(&den.0);
        (Poly(p), Poly(q))
    }

    /// `self.diff(x)`
    pub(crate) fn diff(&self) -> Poly {
        Poly(self.0.diff(&[]))
    }

    /// `self + other`
    pub(crate) fn add(&self, other: &Poly) -> Poly {
        Poly(self.0.add(&other.0))
    }

    /// `self - other`
    pub(crate) fn sub(&self, other: &Poly) -> Poly {
        Poly(self.0.sub(&other.0))
    }

    /// `self * other`
    pub(crate) fn mul(&self, other: &Poly) -> Poly {
        Poly(self.0.mul(&other.0))
    }

    /// `self * e` for an expression (a polynomial in the generator).
    pub(crate) fn mul_expr(&self, e: &Expr) -> Poly {
        let r = poly::binary('*', &self.0, e, false);
        match poly::Poly::of(&r) {
            Some(p) => Poly(p.clone()),
            None => rsympy_core::error::not_ported("a Poly times something that is none"),
        }
    }

    /// `self**n`
    pub(crate) fn pow(&self, n: i64) -> Poly {
        Poly(self.0.pow(n))
    }

    /// `self.subs(x, v)`
    pub(crate) fn subs(&self, x: &Expr, v: &Expr) -> Expr {
        poly::eval_subs(&self.0, x, v)
    }

    /// `self.xreplace(rule)`: `Poly(self.expr.xreplace(rule), x)`.
    pub(crate) fn xreplace(&self, rule: &PyDict<Expr, Expr>) -> Poly {
        let new = self.expr().xreplace(rule);
        if new == self.expr() {
            return self.clone();
        }
        Poly::new(&new, self.0.generator())
    }

    /// `self.total_degree()` of `Poly(e, x, y)`.
    pub(crate) fn total_degree(e: &Expr, x: &Expr, y: &Expr) -> i64 {
        let p = poly::Poly::with_gens(e, &[x.clone(), y.clone()]);
        p.rep.total_degree()
    }

    /// `Poly(e, x, y).as_dict().values()`.
    pub(crate) fn coeffs_xy(e: &Expr, x: &Expr, y: &Expr) -> Vec<Expr> {
        let p = poly::Poly::with_gens(e, &[x.clone(), y.clone()]);
        let d = p.rep.to_sympy_dict(false);
        d.iter().map(|(_, c)| c.clone()).collect()
    }

    /// `roots(self)`, `{root: multiplicity}`.
    pub(crate) fn roots(&self) -> PyDict<Expr, usize> {
        let v = polyroots::roots(&self.node(), &[], &RootsOptions::default());
        v.iter().map(|(r, k)| (r.clone(), *k as usize)).collect()
    }

    /// `roots(self, multiple=True)`.
    pub(crate) fn roots_multiple(&self) -> Vec<Expr> {
        let o = RootsOptions {
            multiple: true,
            ..RootsOptions::default()
        };
        polyroots::multiple(&polyroots::roots(&self.node(), &[], &o))
    }

    /// `[rootof(self, k) for k in range(self.degree())]`.
    pub(crate) fn rootofs(&self) -> Vec<Expr> {
        let f = self.node();
        let root = |k: i64| {
            let k = Expr::integer(k);
            crate::need::by_name("sympy.polys.rootoftools.rootof", &[&f, &k])
        };
        (0..self.degree().unwrap_or(0)).map(root).collect()
    }
}
