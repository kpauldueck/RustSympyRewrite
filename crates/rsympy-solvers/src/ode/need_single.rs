//! What `ode/single.rs`, `nonhomogeneous.rs`, `riccati.rs`,
//! `hypergeometric.rs` and `lie_group.rs` call that is not here yet, on top
//! of `crate::need`: placeholders that raise `NotPortedYet`, with SymPy's
//! names. (A file of its own so that the `Poly` placeholders of the other
//! solvers don't clash with this one.)

use rsympy_core::Tag;
use rsympy_core::derivative;
use rsympy_core::error::not_ported;
use rsympy_core::expr::Expr;
use rsympy_core::functions::Hints;
use rsympy_core::py::PyDict;
use rsympy_core::symbol::symbol;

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
    let _ = (eq, func, var);
    not_ported("solve with an invertible derivative (NthAlgebraic)")
}

/// `solve(fs, symbols)` for a linear system: the solution as a dict (empty
/// for none).
pub(crate) fn solve_linear(fs: &[Expr], symbols: &[Expr]) -> PyDict<Expr, Expr> {
    crate::need::solve_dicts(fs, symbols)
        .into_iter()
        .next()
        .unwrap_or_default()
}

/// What `dsolve` and `odesimp` return: an equation, or a list of them.
pub(crate) enum Solutions {
    One(Expr),
    Many(Vec<Expr>),
}

/// `dsolve(eq, func)`.
pub(crate) fn dsolve(eq: &Expr, func: &Expr) -> Solutions {
    let _ = (eq, func);
    not_ported("dsolve")
}

/// `odesimp(ode, eq, func, hint)`.
pub(crate) fn odesimp(ode: &Expr, eq: &Expr, func: &Expr, hint: &str) -> Solutions {
    let _ = (ode, eq, func, hint);
    not_ported("odesimp")
}

/// `ode_sol_simplicity(sol, func, trysolving=trysolving)`; `oo` is
/// `f64::INFINITY`.
pub(crate) fn ode_sol_simplicity(sol: &Solutions, func: &Expr, trysolving: bool) -> f64 {
    match sol {
        Solutions::One(e) => drop(e.clone()),
        Solutions::Many(v) => drop(v.clone()),
    }
    let _ = (func, trysolving);
    not_ported("ode_sol_simplicity")
}

/// `checkinfsol(eq, infinitesimals, func=func, order=1)[0][0]`, for one
/// pair of infinitesimals.
pub(crate) fn checkinfsol(eq: &Expr, inf: &PyDict<Expr, Expr>, func: &Expr) -> bool {
    let _ = (eq, inf, func);
    not_ported("checkinfsol")
}

/// `pdsolve(eq, func=func)`.
pub(crate) fn pdsolve(eq: &Expr, func: &Expr) -> Expr {
    let _ = (eq, func);
    not_ported("pdsolve")
}

/// `sub_func_doit(eq, func, new)` (`subscheck.py`).
pub(crate) fn sub_func_doit(eq: &Expr, func: &Expr, new: &Expr) -> Expr {
    let single: PyDict<Expr, Expr> = [(func.clone(), new.clone())].into_iter().collect();
    let mut reps = single.clone();
    for d in crate::deutils::derivatives(eq) {
        let v = if d.arg(0) == func {
            derivative::diff(new, &d.args()[1..])
        } else {
            d.xreplace(&single).doit(&Hints::flags(&[("deep", false)]))
        };
        reps.insert(d, v);
    }
    eq.xreplace(&reps)
}

/// `wronskian(functions, var)`.
pub(crate) fn wronskian(functions: &[Expr], var: &Expr) -> Expr {
    let _ = (functions, var);
    not_ported("wronskian")
}

/// `trigsimp(e, deep=True, recursive=recursive)`.
pub(crate) fn trigsimp_deep(e: &Expr, recursive: bool) -> Expr {
    let _ = (e, recursive);
    not_ported("trigsimp")
}

/// `integrate(f, x)`.
pub(crate) fn integrate(f: &Expr, x: &Expr) -> Expr {
    crate::need::integrate(f, x)
}

/// `div(f, g)` without generators.
pub(crate) fn div(f: &Expr, g: &Expr) -> (Expr, Expr) {
    crate::need::div(f, g, &[])
}

/// `hyper(ap, bq, z)`.
pub(crate) fn hyper(ap: &[Expr], bq: &[Expr], z: &Expr) -> Expr {
    let _ = (ap, bq, z);
    not_ported("hyper")
}

/// `besselj(nu, z)`.
pub(crate) fn besselj(nu: &Expr, z: &Expr) -> Expr {
    let _ = (nu, z);
    not_ported("besselj")
}

/// `bessely(nu, z)`.
pub(crate) fn bessely(nu: &Expr, z: &Expr) -> Expr {
    let _ = (nu, z);
    not_ported("bessely")
}

/// `airyai(z)`.
pub(crate) fn airyai(z: &Expr) -> Expr {
    let _ = z;
    not_ported("airyai")
}

/// `airybi(z)`.
pub(crate) fn airybi(z: &Expr) -> Expr {
    let _ = z;
    not_ported("airybi")
}

/// `Expr.cancel(extension=True)`.
pub(crate) fn cancel_extension(e: &Expr) -> Expr {
    let _ = e;
    not_ported("cancel(extension=True)")
}

/// `linsolve(eqs, syms)`: the one solution, or `None` for the empty set.
pub(crate) fn linsolve(eqs: &[Expr], syms: &[Expr]) -> Option<Vec<Expr>> {
    let _ = (eqs, syms);
    not_ported("linsolve")
}

/// `isinstance(root, RootOf)`. (There is no such class yet.)
pub(crate) fn is_rootof(root: &Expr) -> bool {
    root.class_name() == "ComplexRootOf"
}

/// `Poly` in one generator.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Poly(());

#[allow(clippy::unused_self)]
impl Poly {
    /// `Poly(e, x)`.
    pub(crate) fn new(e: &Expr, x: &Expr) -> Poly {
        let _ = (e, x);
        not_ported("Poly")
    }

    /// `Poly(e, x, extension=True)`.
    pub(crate) fn extension(e: &Expr, x: &Expr) -> Poly {
        let _ = (e, x);
        not_ported("Poly(extension=True)")
    }

    /// `Poly(K.gens, x, domain=K) + Poly(x**len(syms), x, domain=K)` with
    /// `K = ZZ[syms]`: `syms[-1] + ... + syms[0]*x**(m - 1) + x**m`.
    pub(crate) fn monic_over(syms: &[Expr], x: &Expr) -> Poly {
        let _ = (syms, x);
        not_ported("Poly(domain=ZZ[...])")
    }

    /// `Poly(coeffs, x)`, highest degree first.
    pub(crate) fn from_list(coeffs: &[Expr], x: &Expr) -> Poly {
        let _ = (coeffs, x);
        not_ported("Poly.from_list")
    }

    /// `self.degree()`; `None` for the zero polynomial's `-oo`.
    pub(crate) fn degree(&self) -> Option<i64> {
        not_ported("Poly.degree")
    }

    /// `self.expr`
    pub(crate) fn expr(&self) -> Expr {
        not_ported("Poly.expr")
    }

    /// `self.LC()`
    pub(crate) fn lc(&self) -> Expr {
        not_ported("Poly.LC")
    }

    /// `self.all_coeffs()`
    pub(crate) fn all_coeffs(&self) -> Vec<Expr> {
        not_ported("Poly.all_coeffs")
    }

    /// `self.free_symbols`
    pub(crate) fn free_symbols(&self) -> Vec<Expr> {
        not_ported("Poly.free_symbols")
    }

    /// `self == 0`
    pub(crate) fn is_zero(&self) -> bool {
        not_ported("Poly.is_zero")
    }

    /// `self.transform(p, q)`
    pub(crate) fn transform(&self, p: &Poly, q: &Poly) -> Poly {
        let _ = (p, q);
        not_ported("Poly.transform")
    }

    /// `self.cancel(den, include=True)`
    pub(crate) fn cancel(&self, den: &Poly) -> (Poly, Poly) {
        let _ = den;
        not_ported("Poly.cancel")
    }

    /// `self.diff(x)`
    pub(crate) fn diff(&self) -> Poly {
        not_ported("Poly.diff")
    }

    /// `self + other`
    pub(crate) fn add(&self, other: &Poly) -> Poly {
        let _ = other;
        not_ported("Poly.add")
    }

    /// `self - other`
    pub(crate) fn sub(&self, other: &Poly) -> Poly {
        let _ = other;
        not_ported("Poly.sub")
    }

    /// `self * other`
    pub(crate) fn mul(&self, other: &Poly) -> Poly {
        let _ = other;
        not_ported("Poly.mul")
    }

    /// `self * e` for an expression.
    pub(crate) fn mul_expr(&self, e: &Expr) -> Poly {
        let _ = e;
        not_ported("Poly.__mul__")
    }

    /// `self**n`
    pub(crate) fn pow(&self, n: i64) -> Poly {
        let _ = n;
        not_ported("Poly.pow")
    }

    /// `self.subs(x, v)`
    pub(crate) fn subs(&self, x: &Expr, v: &Expr) -> Expr {
        let _ = (x, v);
        not_ported("Poly.subs")
    }

    /// `self.xreplace(rule)`, then used as an expression.
    pub(crate) fn xreplace(&self, rule: &PyDict<Expr, Expr>) -> Poly {
        let _ = rule;
        not_ported("Poly.xreplace")
    }

    /// `self.total_degree()` of `Poly(e, x, y)`.
    pub(crate) fn total_degree(e: &Expr, x: &Expr, y: &Expr) -> i64 {
        let _ = (e, x, y);
        not_ported("Poly.total_degree")
    }

    /// `Poly(e, x, y).as_dict().values()`.
    pub(crate) fn coeffs_xy(e: &Expr, x: &Expr, y: &Expr) -> Vec<Expr> {
        let _ = (e, x, y);
        not_ported("Poly.as_dict")
    }

    /// `roots(self)`, `{root: multiplicity}`.
    pub(crate) fn roots(&self) -> PyDict<Expr, usize> {
        not_ported("roots")
    }

    /// `roots(self, multiple=True)`.
    pub(crate) fn roots_multiple(&self) -> Vec<Expr> {
        not_ported("roots")
    }

    /// `[rootof(self, k) for k in range(self.degree())]`.
    pub(crate) fn rootofs(&self) -> Vec<Expr> {
        not_ported("rootof")
    }
}
