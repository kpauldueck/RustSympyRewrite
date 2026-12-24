//! What `solveset` and `decompogen` call in polys, ntheory, calculus and the
//! other solver modules, besides [`crate::need`].

use rsympy_core::error::{ErrorKind, catch, not_ported};
use rsympy_core::expr::Expr;
use rsympy_core::numbers::s;
use rsympy_core::ops;
use rsympy_core::parsing::eval::sympify_expr;
use rsympy_core::parsing::{Obj, dispatch};
use rsympy_core::polys::constructor::construct_domain;
use rsympy_core::polys::domains::{ex_domain, to_sympy};
use rsympy_core::polys::options::{Extension, Options};
use rsympy_core::polys::poly::Poly as CorePoly;
use rsympy_core::polys::solvers::{self as lin, Row};
use rsympy_core::polys::{polyroots, polytools};
use rsympy_core::py::PyDict;
use rsympy_core::{add, matrices};
use rsympy_mpf::{Rnd, mpc_abs, mpf_cmp};
use rsympy_num::Int;
use rsympy_poly::{Dom, El};

pub(crate) use crate::need::*;
use crate::solvers;

/// A `Poly`.
#[derive(Clone, PartialEq)]
pub(crate) struct Poly(pub(crate) CorePoly);

impl Poly {
    /// `Poly(f, *gens)`; the generators are found when none are given.
    pub(crate) fn new(f: &Expr, gens: &[Expr]) -> Poly {
        Poly(CorePoly::with_gens(f, gens))
    }

    /// `Poly(f, gen, composite=True)`
    pub(crate) fn composite(f: &Expr, gen_: &Expr) -> Poly {
        let opt = options(std::slice::from_ref(gen_), &[("composite", true)]);
        Poly(CorePoly::from_basic(f, &opt))
    }

    /// `f.as_poly(*gens, extension=True)`
    pub(crate) fn as_poly_extension(f: &Expr, gens: &[Expr]) -> Option<Poly> {
        let opt = options(gens, &[("extension", true)]);
        match catch(|| CorePoly::from_basic(f, &opt)) {
            Ok(p) => Some(Poly(p)),
            Err(e)
                if e.kind.is_subclass_of(ErrorKind::PolynomialError)
                    || e.kind.is_subclass_of(ErrorKind::GeneratorsNeeded) =>
            {
                None
            }
            Err(e) => rsympy_core::error::reraise(e),
        }
    }

    /// `f.degree()`, which is `-oo` for 0.
    pub(crate) fn degree(&self) -> Expr {
        let d = self.0.degree(0);
        d.map_or_else(s::negative_infinity, Expr::integer)
    }

    pub(crate) fn gens(&self) -> Vec<Expr> {
        self.0.gens.clone()
    }

    pub(crate) fn all_coeffs(&self) -> Vec<Expr> {
        self.0.all_coeffs()
    }

    pub(crate) fn all_roots(&self) -> Vec<Expr> {
        let p = Obj::Expr(self.0.expr());
        exprs(&dispatch::method(&p, "all_roots", vec![], vec![]))
    }

    pub(crate) fn as_expr(&self) -> Expr {
        self.0.as_expr()
    }

    /// `self.domain.is_Exact`
    pub(crate) fn is_exact(&self) -> bool {
        self.0.dom().is_exact()
    }

    /// `poly(nsimplify(self, rational=True))`
    pub(crate) fn rationalized(&self) -> Poly {
        let rational = vec![("rational".to_string(), Obj::Bool(true))];
        let target = "sympy.simplify.simplify.nsimplify";
        let e = sympify_expr(&call_by_name(target, &[&self.0.expr()], rational));
        // (without Floats it stays a Poly)
        Poly(match CorePoly::of(&e) {
            Some(p) => p.clone(),
            None => polytools::poly(&e, &Options::default()),
        })
    }
}

fn exprs(o: &Obj) -> Vec<Expr> {
    dispatch::iterate(o).iter().map(sympify_expr).collect()
}

/// `GroebnerBasis`
pub(crate) struct GroebnerBasis(Obj);

impl GroebnerBasis {
    pub(crate) fn exprs(&self) -> Vec<Expr> {
        exprs(&dispatch::attribute(&self.0, "exprs"))
    }

    pub(crate) fn is_zero_dimensional(&self) -> bool {
        dispatch::attribute(&self.0, "is_zero_dimensional").truthy()
    }

    pub(crate) fn fglm(&self, order: &str) -> GroebnerBasis {
        let order = vec![Obj::str(order)];
        GroebnerBasis(dispatch::method(&self.0, "fglm", order, vec![]))
    }
}

/// `groebner(polys, *gens, order=order)` for `Poly`s
pub(crate) fn groebner_polys(polys: &[Poly], gens: &[Expr], order: &str) -> GroebnerBasis {
    let polys = polys.iter().map(|p| Obj::Expr(p.0.expr())).collect();
    let mut args = vec![Obj::list(polys)];
    args.extend(gens.iter().cloned().map(Obj::Expr));
    let f = dispatch::object("sympy.polys.polytools.groebner", false);
    let order = vec![("order".to_string(), Obj::str(order))];
    GroebnerBasis(dispatch::call(&f, args, order))
}

/// `degree(f, gen)`; `gen` None is `degree(f)`.
pub(crate) fn degree(f: &Expr, gen_: Option<&Expr>) -> Expr {
    polytools::degree(f, gen_.unwrap_or(&s::zero()))
}

/// `decompose(f)`
pub(crate) fn decompose(f: &Expr) -> Vec<Expr> {
    match polytools::poly_from_expr(f, &Options::default()) {
        Ok((p, _)) => p.decompose().iter().map(CorePoly::as_expr).collect(),
        Err(e) => e.computation_failed("decompose"),
    }
}

fn roots_with(f: &Expr, gens: &[Expr], o: &polyroots::RootsOptions) -> PyDict<Expr, usize> {
    let gens: Vec<Obj> = gens.iter().cloned().map(Obj::Expr).collect();
    let v = polyroots::roots(f, &gens, o);
    v.iter().map(|(r, k)| (r.clone(), *k as usize)).collect()
}

/// `roots(f, symbol, cubics=True, quartics=True, quintics=True, domain='EX')`
pub(crate) fn roots_ex(f: &Expr, symbol: &Expr) -> PyDict<Expr, usize> {
    let mut o = roots_options(&[("cubics", true), ("quartics", true), ("quintics", true)]);
    o.flags.push(("domain".to_string(), Obj::str("EX")));
    roots_with(f, std::slice::from_ref(symbol), &o)
}

/// `roots(poly, **opts)`
pub(crate) fn roots_poly(f: &Poly, opts: Opts) -> PyDict<Expr, usize> {
    roots_with(&f.0.expr(), &[], &roots_options(opts))
}

/// `lcm(list)`
pub(crate) fn lcm_list(l: &[Expr]) -> Expr {
    let r = polytools::gcd_or_lcm_list(l, &Options::default(), true, false);
    r.0.as_expr()
}

/// `gcd(list)`
pub(crate) fn gcd_list(l: &[Expr]) -> Expr {
    let r = polytools::gcd_or_lcm_list(l, &Options::default(), true, true);
    r.0.as_expr()
}

/// `sympy.polys.polytools.invert(f, g)`; answered here for two integers.
pub(crate) fn invert(f: &Expr, g: &Expr) -> Expr {
    if let (Some(a), Some(b)) = (f.as_int(), g.as_int())
        && b.is_positive()
        && let Ok(i) = rsympy_ntheory::invert(a, b)
    {
        return Expr::integer(i);
    }
    by_name("sympy.polys.polytools.invert", &[f, g])
}

/// `together(e, deep=True)`
pub(crate) fn together_deep(e: &Expr) -> Expr {
    rsympy_core::polys::rationaltools::together(e, true, true)
}

/// `nfloat(e)`
pub(crate) fn nfloat(e: &Expr) -> Expr {
    crate::exprs::nfloat(e, 15, false)
}

/// `discrete_log(n, a, b)`
pub(crate) fn discrete_log(n: &Int, a: &Int, b: &Int) -> Int {
    let args = [n, a, b].map(|i| Obj::Int(i.clone())).to_vec();
    let f = dispatch::object("sympy.ntheory.residue_ntheory.discrete_log", false);
    sympify_expr(&dispatch::call(&f, args, vec![])).p()
}

/// `nthroot_mod(a, n, p, all_roots=True)`
pub(crate) fn nthroot_mod_all(a: &Expr, n: &Expr, p: &Expr) -> Vec<Expr> {
    let target = "sympy.ntheory.residue_ntheory.nthroot_mod";
    let all = vec![("all_roots".to_string(), Obj::Bool(true))];
    exprs(&call_by_name(target, &[a, n, p], all))
}

/// `sympy.calculus.util.periodicity(f, symbol)`
pub(crate) fn periodicity(f: &Expr, symbol: &Expr) -> Option<Expr> {
    match call_by_name("sympy.calculus.util.periodicity", &[f, symbol], vec![]) {
        Obj::None => None,
        o => Some(sympify_expr(&o)),
    }
}

/// `sympy.calculus.util.continuous_domain(f, symbol, domain)`
pub(crate) fn continuous_domain(f: &Expr, symbol: &Expr, domain: &Expr) -> Expr {
    by_name(
        "sympy.calculus.util.continuous_domain",
        &[f, symbol, domain],
    )
}

/// `sympy.calculus.util.function_range(f, symbol, domain)`
pub(crate) fn function_range(f: &Expr, symbol: &Expr, domain: &Expr) -> Expr {
    by_name("sympy.calculus.util.function_range", &[f, symbol, domain])
}

/// `ddm_irref(a, _partial_pivot=True)` on the rows of a dense matrix, for
/// the inexact domains, where `sdm_irref` would not choose its pivots.
fn ddm_irref_pivoting(a: &mut [Vec<El>], k: &Dom) {
    let (m, n) = (a.len(), a.first().map_or(0, Vec::len));
    // (abs() of the element)
    let size = |e: &El| match e {
        El::Cplx(z) => mpc_abs(z, 53, Rnd::Nearest),
        e => match k.abs(e) {
            El::Real(x) => x,
            _ => not_ported("a matrix over this inexact domain"),
        },
    };
    let mut i = 0;
    for j in 0..n {
        // (max keeps the first of equal candidates)
        let mut ip = i;
        for r in i + 1..m {
            if mpf_cmp(&size(&a[ip][j]), &size(&a[r][j])) < 0 {
                ip = r;
            }
        }
        a.swap(i, ip);
        if !a[i][j].truthy() {
            // (the largest is zero: next column)
            continue;
        }
        // normalise row
        let inverse = k.pow(&a[i][j], -1);
        for x in &mut a[i][j..n] {
            *x = k.mul(x, &inverse);
        }
        // eliminate above and below to the right
        let ai = a[i].clone();
        for (r, ak) in a.iter_mut().enumerate() {
            if r == i || !ak[j].truthy() {
                continue;
            }
            let akj = ak[j].clone();
            ak[j] = k.sub(&ak[j], &akj);
            for l in j + 1..n {
                ak[l] = k.sub(&ak[l], &k.mul(&akj, &ai[l]));
            }
        }
        i += 1;
        if i >= m {
            break;
        }
    }
}

/// `sympy.polys.matrices.linsolve._linsolve(eqs, syms)`, from the
/// `(coefficients, constant)` of each equation on.
pub(crate) fn linsolve_sparse(
    eqs: &[(PyDict<Expr, Expr>, Expr)],
    syms: &[Expr],
) -> Option<PyDict<Expr, Expr>> {
    let nsyms = syms.len();

    // sympy_dict_to_dm(eqs_coeffs, eqs_rhs, syms)
    let mut elems: Vec<Expr> = Vec::new();
    for e in eqs
        .iter()
        .map(|e| &e.1)
        .chain(eqs.iter().flat_map(|e| e.0.values()))
    {
        solvers::add_unique(&mut elems, e.clone());
    }
    let opt = Options {
        field: Some(true),
        extension: Some(Extension::True),
        ..Options::default()
    };
    let (k, elems_k) = construct_domain(&elems, &opt);
    let element = |e: &Expr| {
        let at = elems.iter().position(|x| x == e).expect("one of them");
        elems_k[at].clone()
    };
    let index = |x: &Expr| syms.iter().position(|y| y == x).expect("a symbol");
    let mut rows: Vec<Row> = Vec::new();
    for (coeffs, rhs) in eqs {
        let mut row: Row = coeffs.iter().map(|(x, c)| (index(x), element(c))).collect();
        if rhs.truthy() {
            row.insert(nsyms, k.neg(&element(rhs)));
        }
        if !row.is_empty() {
            rows.push(row);
        }
    }

    // sdm_irref has issues with float matrices.
    if k.is_rr() || k.is_cc() {
        // (to_ddm has a row for each equation, also the empty ones; those
        // stay zero)
        let dense = |row: &Row| -> Vec<_> {
            let at = |j| row.get(&j).cloned().unwrap_or_else(|| k.zero());
            (0..=nsyms).map(at).collect()
        };
        let mut a: Vec<Vec<_>> = rows.iter().map(dense).collect();
        ddm_irref_pivoting(&mut a, &k);
        let sparse = |row: Vec<El>| -> Row {
            let nonzero = row.into_iter().enumerate();
            nonzero.filter(|(_, e)| e.truthy()).collect()
        };
        rows = a.into_iter().map(sparse).collect();
    }

    // Compute reduced-row echelon form (RREF)
    let lin::Rref { rows, pivots } = lin::sdm_irref(rows, &k);

    // No solution:
    if pivots.last() == Some(&nsyms) {
        return None;
    }

    // Collect together terms from particular and nullspace:
    let mut sol: PyDict<Expr, Vec<Expr>> = PyDict::new();
    for (row, j) in rows.iter().zip(&pivots) {
        if let Some(c) = row.get(&nsyms) {
            let v = to_sympy(&k, &k.truediv(c, &row[j]));
            sol.setdefault_with(syms[*j].clone(), Vec::new).push(v);
        }
    }
    for npi in (0..nsyms).filter(|j| !pivots.contains(j)) {
        let sym = &syms[npi];
        let mut put = |i: usize, v: &El| {
            let term = ops::mul(sym, &to_sympy(&k, v));
            sol.setdefault_with(syms[i].clone(), Vec::new).push(term);
        };
        put(npi, &k.one());
        for (row, j) in rows.iter().zip(&pivots) {
            if let Some(c) = row.get(&npi) {
                put(*j, &k.neg(c));
            }
        }
    }

    // Use a single call to Add for each term:
    let mut sol: PyDict<Expr, Expr> = sol.into_iter().map(|(x, v)| (x, add::add(v))).collect();
    // Fill in the zeros:
    for x in syms {
        if !sol.contains_key(x) {
            sol.insert(x.clone(), s::zero());
        }
    }
    Some(sol)
}

/// `solve_lin_sys(*sympy_eqs_to_ring(eqs, symbols), _raw=False)`
pub(crate) fn solve_lin_sys(eqs: &[Expr], symbols: &[Expr]) -> Option<PyDict<Expr, Expr>> {
    // sympy_eqs_to_ring(eqs, symbols)
    let opt = Options {
        field: Some(true),
        extension: Some(Extension::True),
        ..Options::with_gens(symbols)
    };
    let (ring, eqs, _) = match catch(|| polytools::sring(eqs, &opt)) {
        Ok(v) => v,
        // https://github.com/sympy/sympy/issues/18874
        Err(e) if e.kind.is_subclass_of(ErrorKind::NotInvertible) => {
            let opt = Options {
                domain: Some(ex_domain()),
                ..Options::with_gens(symbols)
            };
            polytools::sring(eqs, &opt)
        }
        Err(e) => rsympy_core::error::reraise(e),
    };
    let found = lin::solve_lin_sys(&eqs, &ring)?;
    let value = |v| match v {
        lin::Value::Ground(c) => to_sympy(&ring.domain, &c),
        lin::Value::Poly(p) => rsympy_core::polys::domains::poly_as_expr(&p, None),
    };
    let pairs = found.into_iter();
    Some(pairs.map(|(i, v)| (symbols[i].clone(), value(v))).collect())
}

/// A dense matrix with `cols` columns, given by its rows, as the
/// `MutableDenseMatrix` that Python code sees.
pub(crate) fn matrix(rows: Vec<Vec<Expr>>, cols: usize) -> Obj {
    let flat = rows.len();
    let m = matrices::Mat::new(
        matrices::MatClass::Dense,
        flat,
        cols,
        rows.into_iter().flatten().collect(),
    );
    rsympy_core::parsing::matobj::wrap(m)
}

// ---------------------------------------------------------------------------
// from the other solver modules

fn minimal(on: bool) -> solvers::Flags {
    solvers::Flags {
        minimal: on.then_some(true),
        ..Default::default()
    }
}

/// `solvers.checksol(f, sol)` for one or more `f` (all must be zero). It
/// may simplify the values of `sol` in place.
pub(crate) fn checksol(f: &[Expr], sol: &mut PyDict<Expr, Expr>, min: bool) -> Option<bool> {
    match f {
        [f] => solvers::checksol_dict(f, sol, &minimal(min)),
        f => solvers::checksol_many(f, sol, &minimal(min)),
    }
}

/// `solvers.denoms(eq, *symbols)` (a set)
pub(crate) fn denoms(eq: &Expr, symbols: &[Expr]) -> Vec<Expr> {
    solvers::denoms(eq, (!symbols.is_empty()).then_some(symbols))
}

/// `solvers._simple_dens(f, symbols)` (a set)
pub(crate) fn simple_dens(f: &Expr, symbols: &[Expr]) -> Vec<Expr> {
    solvers::simple_dens(f, symbols)
}

/// `solvers.unrad(eq, *syms)`: `(eq, cov)`, where `cov` is `[]` or
/// `[p, p**n - e]`
pub(crate) fn unrad(eq: &Expr, syms: &[Expr]) -> Option<(Expr, Vec<Expr>)> {
    let (eq, cov) = solvers::unrad(eq, syms, solvers::UnradFlags::default())?;
    Some((eq, cov.map_or_else(Vec::new, |(p, e)| vec![p, e])))
}

/// `solvers.recast_to_symbols(eqs, symbols)`: `(eqs, symbols, swap)`
pub(crate) fn recast_to_symbols(
    eqs: &[Expr],
    symbols: &[Expr],
) -> (Vec<Expr>, Vec<Expr>, PyDict<Expr, Expr>) {
    solvers::recast_to_symbols(eqs, symbols)
}

/// `inequalities.solve_univariate_inequality(expr, gen, relational=False,
/// domain=domain, continuous=continuous)`
pub(crate) fn solve_univariate_inequality(
    expr: &Expr,
    gen_: &Expr,
    domain: &Expr,
    continuous: bool,
) -> Expr {
    crate::inequalities::solve_univariate_inequality(expr, gen_, false, domain, continuous)
}

/// `polysys.solve_poly_system(seq, *gens, strict=strict)`; None and an
/// empty list are both "no solution".
pub(crate) fn solve_poly_system(seq: &[Expr], gens: &[Expr], strict: bool) -> Vec<Vec<Expr>> {
    crate::polysys::solve_poly_system(seq, gens, strict, &[]).unwrap_or_default()
}
