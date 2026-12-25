//! The solvers of equations of any order.

use std::cell::RefCell;

use rsympy_core::basic::Pattern;
use rsympy_core::derivative;
use rsympy_core::error::{ErrorKind, catch_kind, not_ported, raise};
use rsympy_core::expr::Expr;
use rsympy_core::exprtools::fraction;
use rsympy_core::functions;
use rsympy_core::matching::{ReplaceQuery, ReplaceValue};
use rsympy_core::py::PyDict;
use rsympy_core::simptools::{collect, collect_func};
use rsympy_core::symbol::dummy;
use rsympy_core::{ClassId as C, add::add, s};

use super::{
    Attr, Coeffs, Kind, SingleODEProblem, SingleODESolver, Solver, diff_n, dummy_named, eq, exp,
    is_gt, log, wild,
};
use crate::deutils::{Key, applied_undefs, derivatives};
use crate::ode::lie_group::{_ode_lie_group, LieMatch};
use crate::ode::need_single::{
    self as need, Poly, Sols, SolveFlags, cancel, factor, simplify, solve_one,
};
use crate::ode::nonhomogeneous::{
    _get_const_characteristic_eq_sols, _get_euler_characteristic_eq_sols, _get_simplified_sol,
    _solve_undetermined_coefficients, _solve_variation_of_parameters, _test_term,
    _undetermined_coefficients_match,
};
use crate::ode::ode::expand;

thread_local! {
    /// The factors that `Factorable` is solving now.
    static FACTORS: RefCell<Vec<Expr>> = const { RefCell::new(Vec::new()) };
}

/// One nested `dsolve(eq, func(x))` of `Factorable`. With Float
/// coefficients `factor` can go back and forth between two forms of an
/// equation, and SymPy recurses until Python stops it.
struct Nested;

impl Nested {
    fn new(eq: &Expr) -> Nested {
        FACTORS.with_borrow_mut(|v| {
            // (Python has room for some 250 levels)
            if v.contains(eq) || v.len() > 240 {
                raise(
                    ErrorKind::RecursionError,
                    "maximum recursion depth exceeded",
                );
            }
            v.push(eq.clone());
        });
        Nested
    }
}

impl Drop for Nested {
    fn drop(&mut self) {
        FACTORS.with_borrow_mut(|v| v.pop());
    }
}

/// `Add(*[i*j for (i, j) in zip(constants, roots)])`
fn combination(constants: &[Expr], roots: &[Expr]) -> Expr {
    add(constants.iter().zip(roots).map(|(i, j)| i * j).collect())
}

impl Solver {
    // -----------------------------------------------------------------------
    // NthAlgebraic

    pub(super) fn algebraic_matches(&mut self) -> bool {
        let eqn = self.ode_problem.eq.clone();
        let func = self.ode_problem.func.clone();
        let var = self.ode_problem.sym.clone();

        // Derivative that solve can handle: an undefined function stands for
        // SymPy's class `diffx` (see `need::solve_diffx`)
        let diffx = functions::undefined_function("diffx", &[]);
        let call = |e: &Expr| functions::call_undefined(&diffx, vec![e.clone()]);

        // Replace derivatives wrt the independent variable with diffx
        let expand_diffx = |args: &[Expr]| -> Option<Expr> {
            let mut toreplace = args[0].clone();
            for vn in &args[1..] {
                let (v, n) = (vn.arg(0), vn.arg(1));
                let n = match n.as_int().and_then(|n| n.as_i64()) {
                    Some(n) => n,
                    None => raise(
                        ErrorKind::TypeError,
                        format!(
                            "'{}' object cannot be interpreted as an integer",
                            n.class_name()
                        ),
                    ),
                };
                for _ in 0..n {
                    toreplace = if *v == var {
                        call(&toreplace)
                    } else {
                        derivative::derivative(&toreplace, std::slice::from_ref(v))
                    };
                }
            }
            Some(toreplace)
        };
        let subs_eqn = eqn.replace(
            &ReplaceQuery::Type(Pattern::Class(C::Derivative)),
            &ReplaceValue::Args(&expand_diffx),
        );

        // Restore derivatives in solution afterwards
        let restore =
            |args: &[Expr]| Some(derivative::derivative(&args[0], std::slice::from_ref(&var)));
        let unreplace = |e: &Expr| {
            e.replace(
                &ReplaceQuery::Type(Pattern::Undef(diffx.clone())),
                &ReplaceValue::Args(&restore),
            )
        };

        // turn off simplification to protect Integrals that have
        // _t instead of fx in them and would otherwise factor
        // as t_*Integral(1, x)
        let solns = catch_kind(ErrorKind::NotImplementedError, || {
            need::solve_diffx(&subs_eqn, &func, &var)
        })
        .unwrap_or_default();

        let solns: Vec<Expr> = solns
            .iter()
            .map(|soln| eq(&func, &simplify(&unreplace(soln))))
            .collect();
        let found = !solns.is_empty();
        self.set("solutions", Attr::List(solns));
        found
    }

    // -----------------------------------------------------------------------
    // Factorable

    pub(super) fn factorable_matches(&mut self) -> bool {
        let eq_orig = self.ode_problem.eq.clone();
        let (fx, x) = self.fx();
        let df = fx.diff(&x);
        self.set("eqs", Attr::List(vec![]));
        let mut eqs = Vec::new();
        let eqn = collect_func(&eq_orig, std::slice::from_ref(&fx), &cancel);
        let eqn = fraction(&factor(&eqn), false).0;
        let factors = factor(&eqn).mul_args();
        let roots: Vec<(Expr, Expr)> = factors
            .iter()
            .filter(|fac| !fac.args().is_empty())
            .map(Expr::as_base_exp)
            .collect();
        if roots.is_empty() {
            raise(ErrorKind::IndexError, "list index out of range");
        }
        if roots.len() > 1 || is_gt(&roots[0].1, &s::one()) {
            for (base, _) in roots {
                if base.has(&fx) {
                    eqs.push(base);
                }
            }
            if !eqs.is_empty() {
                self.set("eqs", Attr::List(eqs));
                return true;
            }
        }
        let roots = solve_one(&eqn, &df, SolveFlags::default());
        if !roots.is_empty() {
            let eqs: Vec<Expr> = roots.iter().map(|root| &df - root).collect();
            // Avoid infinite recursion
            let matches = eqs != [eq_orig];
            self.set("eqs", Attr::List(eqs));
            return matches;
        }
        eqs.extend(factors.iter().filter(|i| i.has(&fx)).cloned());
        let found = !eqs.is_empty();
        self.set("eqs", Attr::List(eqs));
        found && factors.len() > 1
    }

    pub(super) fn factorable_solution(&self) -> Vec<Expr> {
        let (fx, _) = self.fx();
        let eqns = self.list("eqs");
        let mut sols = Vec::new();
        for eqn in &eqns {
            let _nested = Nested::new(eqn);
            match catch_kind(ErrorKind::NotImplementedError, || need::dsolve(eqn, &fx)) {
                None => {}
                Some(Sols::Many(v)) => sols.extend(v),
                Some(Sols::One(e)) => sols.push(e),
            }
        }
        if sols.is_empty() {
            let last = eqns.last().map(Expr::to_string).unwrap_or_default();
            raise(
                ErrorKind::NotImplementedError,
                format!("The given ODE {last} cannot be solved by the factorable group method"),
            );
        }
        sols
    }

    // -----------------------------------------------------------------------
    // NthOrderReducible

    pub(super) fn reducible_matches(&mut self) -> bool {
        // Any ODE that can be solved with a substitution and
        // repeated integration e.g.:
        // `d^2/dx^2(y) + x*d/dx(y) = constant
        // f'(x) must be finite for this to work
        let eqn = self.ode_problem.eq_preprocessed();
        let (func, x) = self.fx();
        // ODE only handles functions of 1 variable so this affirms that state
        if func.args().len() != 1 {
            raise(ErrorKind::AssertionError, "len(func.args) == 1");
        }
        let mut ords: Vec<Expr> = Vec::new();
        for d in derivatives(&eqn) {
            if *d.arg(0) == func && d.args().len() == 2 && *d.arg(1).arg(0) == x {
                ords.push(d.arg(1).arg(1).clone());
            }
        }
        if ords.len() < 2 {
            return false;
        }
        let order = |c: &Expr| match c.as_int().and_then(|n| n.as_i64()) {
            Some(n) => n,
            None => not_ported("NthOrderReducible with a symbolic order"),
        };
        let smallest = ords.iter().map(order).min().expect("two or more");
        self.set("smallest", Attr::Expr(Expr::integer(smallest)));
        // make sure func does not appear outside of derivatives
        let d = dummy(None, &[]);
        !eqn.subs(&diff_n(&func, &x, smallest), &d).has(&func)
    }

    pub(super) fn reducible_solution(&self) -> Vec<Expr> {
        let eqn = self.ode_problem.eq.clone();
        let (fx, x) = self.fx();
        let n = self.expr("smallest");
        // get a unique function name for g
        let names: Vec<String> = applied_undefs(&eqn)
            .iter()
            .map(|a| a.class_name().to_string())
            .collect();
        let gx = loop {
            let d = dummy(None, &[]);
            let name = d.name().expect("a name");
            if !names.iter().any(|n| n == name) {
                let g = functions::undefined_function(name, &[]);
                break functions::call_undefined(&g, vec![x.clone()]);
            }
        };
        let w = derivative::diff(&fx, &[x, n]);
        let geq = eqn.subs(&w, &gx);
        let gsol = match need::dsolve(&geq, &gx) {
            Sols::One(e) => vec![e],
            Sols::Many(v) => v,
        };
        // Might be multiple solutions to the reduced ODE:
        let mut fsol = Vec::new();
        for gsoli in gsol {
            // or do integration n times
            match need::dsolve(&gsoli.subs(&gx, &w), &fx) {
                Sols::One(e) => fsol.push(e),
                Sols::Many(_) => not_ported("NthOrderReducible: a list among the solutions"),
            }
        }
        fsol
    }

    // -----------------------------------------------------------------------
    // the equations with constant coefficients

    /// `self.r = self.ode_problem.get_linear_coefficients(eq, func, order)`,
    /// and whether the coefficients of the derivatives are constant.
    fn has_constant_coeffs(&mut self) -> bool {
        let eqn = self.ode_problem.eq_high_order_free();
        let (func, x) = self.fx();
        let order = self.ode_problem.order();
        let r = self.ode_problem.get_linear_coefficients(&eqn, &func, order);
        let constant = order != 0
            && r.as_ref()
                .is_some_and(|r| !r.iter().any(|(i, c)| *i >= 0 && c.has(&x)));
        self.set("r", r.map_or(Attr::None, Attr::Coeffs));
        constant
    }

    /// `NthLinearConstantCoeffHomogeneous._matches`, and (not `homogeneous`)
    /// `NthLinearConstantCoeffVariationOfParameters._matches`.
    pub(super) fn constant_coeff_matches(&mut self, homogeneous: bool) -> bool {
        self.has_constant_coeffs() && self.rest().truthy() != homogeneous
    }

    /// `self.r[-1]`
    fn rest(&self) -> Expr {
        self.coeffs().get(&-1).expect("the rest").clone()
    }

    /// The solution of the homogeneous equation: its terms, the equation
    /// `f(x) = C1*... + ...` and `collectterms`.
    fn characteristic(&self) -> (Vec<Expr>, Expr, Vec<(i64, Expr, Expr)>) {
        let (fx, _) = self.fx();
        let order = self.ode_problem.order();
        let (roots, collectterms) = _get_const_characteristic_eq_sols(self.coeffs(), &fx, order);
        // A generator of constants
        let constants = self.ode_problem.get_numbered_constants(roots.len());
        let sol = eq(&fx, &combination(&constants, &roots));
        (roots, sol, collectterms)
    }

    pub(super) fn constant_coeff_solution(&self, simplify_flag: bool) -> Vec<Expr> {
        let (fx, _) = self.fx();
        let (_, mut gsol, collectterms) = self.characteristic();
        if simplify_flag {
            gsol = _get_simplified_sol(&gsol, &fx, collectterms);
        }
        vec![gsol]
    }

    pub(super) fn variation_solution(&self, simplify_flag: bool) -> Vec<Expr> {
        let eqn = self.ode_problem.eq_high_order_free();
        let (fx, _) = self.fx();
        let order = self.ode_problem.order();
        let (roots, sol, collectterms) = self.characteristic();
        let mut sol = _solve_variation_of_parameters(
            &eqn,
            &fx,
            &roots,
            &sol,
            order,
            self.coeffs(),
            simplify_flag,
        );
        if simplify_flag {
            sol = _get_simplified_sol(&sol, &fx, collectterms);
        }
        vec![sol]
    }

    pub(super) fn undetermined_matches(&mut self) -> bool {
        if !self.has_constant_coeffs() || !self.rest().truthy() {
            return false;
        }
        let eqn = self.ode_problem.eq_high_order_free();
        let (func, x) = self.fx();
        let rest = self.rest();
        let eq_homogeneous = add(vec![eqn, -&rest]);
        match _undetermined_coefficients_match(&rest, &x, Some(&func), &eq_homogeneous) {
            Some(trialset) => {
                self.set("trialset", Attr::Set(trialset));
                true
            }
            None => false,
        }
    }

    pub(super) fn undetermined_solution(&mut self, simplify_flag: bool) -> Vec<Expr> {
        let eqn = self.ode_problem.eq.clone();
        let (fx, _) = self.fx();
        let order = self.ode_problem.order();
        let (roots, sol, collectterms) = self.characteristic();
        let trialset = self.list("trialset");
        let mut gsol = _solve_undetermined_coefficients(&eqn, &fx, order, &roots, &sol, &trialset);
        if simplify_flag {
            gsol = _get_simplified_sol(&gsol, &fx, collectterms);
        }
        // self.r.update({'list': roots, 'sol': ..., 'simpliy_flag': ...})
        self.set("r", Attr::Opaque("coefficients with the solution in them"));
        vec![gsol]
    }

    // -----------------------------------------------------------------------
    // the Euler equations

    /// Sets `self.r` to the coefficients scaled so that the highest one is
    /// `x**order`, and says whether each is a constant times `x**i`.
    fn has_euler_coeffs(&mut self, eqn: &Expr) -> bool {
        let (fx, x) = self.fx();
        let order = self.ode_problem.order();
        let m = self.ode_problem.get_linear_coefficients(eqn, &fx, order);
        self.set("r", Attr::None);
        let Some(m) = m.filter(|_| order != 0) else {
            return false;
        };
        let factor = x.powi(order) / m.get(&order).expect("the coefficient");
        let r: Coeffs = m.iter().map(|(i, c)| (*i, &factor * c)).collect();
        let all = r.iter().all(|(i, c)| *i < 0 || _test_term(c, &fx, *i));
        self.set("r", Attr::Coeffs(r));
        all
    }

    /// `NthLinearEulerEqHomogeneous._matches`, and (not `homogeneous`)
    /// `NthLinearEulerEqNonhomogeneousVariationOfParameters._matches`.
    pub(super) fn euler_matches(&mut self, homogeneous: bool) -> bool {
        let eqn = self.ode_problem.eq_preprocessed();
        self.has_euler_coeffs(&eqn) && self.rest().truthy() != homogeneous
    }

    pub(super) fn euler_solution(&self) -> Vec<Expr> {
        let (fx, _) = self.fx();
        let eqn = &self.ode_problem.eq;
        vec![_get_euler_characteristic_eq_sols(eqn, &fx, self.coeffs()).0]
    }

    pub(super) fn euler_variation_solution(&mut self, simplify_flag: bool) -> Vec<Expr> {
        let eqn = self.ode_problem.eq.clone();
        let (fx, _) = self.fx();
        let order = self.ode_problem.order();
        let mut r = self.coeffs().clone();
        let (homogen_sol, roots) = _get_euler_characteristic_eq_sols(&eqn, &fx, &r);
        let top = r.get(&order).expect("the coefficient").clone();
        r.insert(-1, self.rest() / &top);
        self.set("r", Attr::Coeffs(r.clone()));

        let sol = _solve_variation_of_parameters(
            &eqn,
            &fx,
            &roots,
            &homogen_sol,
            order,
            &r,
            simplify_flag,
        );
        let (hom, all) = (homogen_sol.arg(1), sol.arg(1));
        vec![eq(&fx, &(hom + (all - hom) * top))]
    }

    /// `e.subs(re)` with `e, re = posify(self.r[-1].subs(x, exp(x)))`.
    fn rest_in_exp(&self) -> Expr {
        let (_, x) = self.fx();
        let (e, re) = need::posify(&self.rest().subs(&x, &exp(&x)));
        let pairs = re.into_iter().collect();
        rsympy_core::basic::subs(&e, rsympy_core::basic::SubsArgs::Unordered(pairs), false)
    }

    pub(super) fn euler_undetermined_matches(&mut self) -> bool {
        let eqn = self.ode_problem.eq_high_order_free();
        let (_, x) = self.fx();
        self.has_euler_coeffs(&eqn)
            && self.rest().truthy()
            && _undetermined_coefficients_match(&self.rest_in_exp(), &x, None, &s::zero()).is_some()
    }

    pub(super) fn euler_undetermined_solution(&mut self, simplify_flag: bool) -> Vec<Expr> {
        let (fx, x) = self.fx();
        let symbol = dummy_named("x");
        let chareq = euler_chareq(self.coeffs(), &x, &symbol);

        let mut eqn = s::zero();
        let degree = Poly::new(&chareq, &symbol).degree();
        for i in 1..=degree.unwrap_or(0) {
            eqn = eqn + super::coeff(&chareq, &symbol.powi(i)) * diff_n(&fx, &x, i);
        }
        let constant = chareq.as_coeff_add_deps(&[Pattern::Expr(symbol)]).0;
        if constant.truthy() {
            eqn = eqn + constant * &fx;
        }
        eqn = eqn + self.rest_in_exp();

        let problem = std::rc::Rc::new(SingleODEProblem::plain(&eqn, &fx, &x));
        let mut instance = Solver::new(
            Kind::NthLinearConstantCoeffUndeterminedCoefficients,
            problem,
        );
        let sol = instance.get_general_solution(simplify_flag).remove(0);
        self.set("const_undet_instance", Attr::Opaque("another solver"));
        let logx = log(&x);
        let sol = sol.subs(&x, &logx);
        let sol = sol.subs(&fx.func(vec![logx]), &fx);
        vec![expand(&sol)]
    }

    // -----------------------------------------------------------------------
    // LieGroup

    pub(super) fn lie_group_matches(&mut self) -> bool {
        let eqn = self.ode_problem.eq.clone();
        let (fx, x) = self.fx();
        let order = self.ode_problem.order();
        let df = fx.diff(&x);
        let y = dummy_named("y");
        let d = wild("d", &[&df, &diff_n(&fx, &x, 2)]);
        let e = wild("e", &[&df]);
        // self._has_additional_params()
        let Some((xi, eta)) = self.ode_problem.params.clone().filter(|_| order == 1) else {
            return false;
        };
        let mut r3: PyDict<Key, Attr> = PyDict::new();
        r3.insert("xi".into(), Attr::opt(xi));
        r3.insert("eta".into(), Attr::opt(eta));
        self.set("r3", Attr::Named(r3.clone()));
        let r = collect(&eqn, std::slice::from_ref(&df), None, true).match_(&(&d + &e * &df));
        if let Some(r) = r.filter(|r| !r.is_empty()) {
            for (k, v) in r.iter() {
                r3.insert(k.into(), Attr::Expr(v.subs(&fx, &y)));
            }
            for (k, v) in [("d", &d), ("e", &e), ("y", &y)] {
                r3.insert(k.into(), Attr::Expr(v.clone()));
            }
            self.set("r3", Attr::Named(r3));
        }
        true
    }

    /// `self.r3` as `_ode_lie_group` reads it.
    fn lie_match(&self) -> LieMatch {
        let Attr::Named(r3) = self.attr("r3") else {
            unreachable!("a dict")
        };
        let value = |k: &Key| match r3.get(k) {
            None | Some(Attr::None) => None,
            Some(v) => Some(v.expr()),
        };
        let at = |k: &'static str| value(&k.into()).and_then(|w| value(&Key::Expr(w)));
        LieMatch {
            xi: value(&"xi".into()),
            eta: value(&"eta".into()),
            y: value(&"y".into()),
            d: at("d"),
            e: at("e"),
        }
    }

    pub(super) fn lie_group_solution(&mut self) -> Vec<Expr> {
        let eqn = self.ode_problem.eq.clone();
        let (func, x) = self.fx();
        let df = func.diff(&x);

        let eqsol = catch_kind(ErrorKind::NotImplementedError, || {
            solve_one(&eqn, &df, SolveFlags::default())
        })
        .unwrap_or_default();

        let mut desols = Vec::new();
        let mut m = self.lie_match();
        for sol in &eqsol {
            desols.extend(_ode_lie_group(sol, &func, &mut m));
            // (match.pop('y') takes it out of self.r3)
            if let Some(Attr::Named(r3)) = self.attrs.get_mut("r3") {
                r3.remove(&Key::Str("y"));
            }
        }

        if desols.is_empty() {
            raise(
                ErrorKind::NotImplementedError,
                format!("The given ODE {eqn} cannot be solved by the lie group method"),
            );
        }
        desols
    }
}

/// The characteristic equation of an Euler equation: the sum of
/// `(r[i]*diff(x**symbol, x, i)*x**-symbol).expand()`.
pub(crate) fn euler_chareq(r: &Coeffs, x: &Expr, symbol: &Expr) -> Expr {
    let mut chareq = s::zero();
    for (i, c) in r.iter().filter(|(i, _)| **i >= 0) {
        let term = c * diff_n(&x.pow(symbol), x, *i) * x.pow(&-symbol);
        chareq = chareq + expand(&term);
    }
    chareq
}
