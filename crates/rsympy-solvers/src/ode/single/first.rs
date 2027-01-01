//! `SinglePatternODESolver` and its subclasses: the solvers of first order
//! equations (and two of the second order) that match a pattern.

use rsympy_core::basic::{Pattern, atoms};
use rsympy_core::error::{ErrorKind, raise};
use rsympy_core::expr::Expr;
use rsympy_core::exprtools::factor_terms;
use rsympy_core::matching::Repl;
use rsympy_core::py::PyDict;
use rsympy_core::simplify::logcombine;
use rsympy_core::simptools::{collect, collect_func};
use rsympy_core::{ClassId as C, Tag, concrete, expand as hints, functions, s};

use super::{
    Attr, Kind, Solver, coeff, diff_n, dummy_named, eq, exp, get, integral, integral_to, inv, log,
    sqrt, subs_dict, subs_seq, wild,
};
use crate::ode::need_single::{
    self as need, Sols, cancel, coeff_key, separatevars_dict, separatevars_expr, simplify,
};
use crate::ode::ode::{expand, homogeneous_order};
use crate::ode::riccati::{match_riccati, solve_riccati};

/// `_mexpand(expr)`.
pub(crate) fn mexpand(e: &Expr) -> Expr {
    hints::expand_mul(&hints::expand_multinomial(e, true), true)
}

/// The integral of `m` by `x`, if its derivative by `y` is not what
/// integrating the derivative of `m` gives. Both are antiderivatives of the same
/// function, but they can differ by a constant such as `16*y/9`, and the
/// solution of an exact equation needs twice the same one.
fn own_constant(m: &Expr, x: &Expr, y: &Expr) -> Option<Expr> {
    let value = |e: &Expr| {
        let v = integral(e, x).doit(&functions::Hints::default());
        (!v.has_cls(C::Integral)).then_some(v)
    };
    let a = value(m)?;
    let other = value(&m.diff(y))?;
    let differ = simplify(&(a.diff(y) - other));
    (differ != s::zero() && !differ.has(x)).then_some(a)
}

/// `a*x + b*f(x) + c` as `(a, b, c)`.
type Line = (Expr, Expr, Expr);

impl Solver {
    // -----------------------------------------------------------------------
    // SinglePatternODESolver

    /// `self.wilds()`
    fn wilds(&self) -> Vec<Expr> {
        let (fx, x) = self.fx();
        let zero = s::zero();
        let (df, d2f) = (diff_n(&fx, &x, 1), diff_n(&fx, &x, 2));
        match self.kind {
            Kind::FirstExact | Kind::AlmostLinear => vec![wild("P", &[&df]), wild("Q", &[&df])],
            Kind::FirstLinear => vec![wild("P", &[&fx]), wild("Q", &[&fx, &df])],
            Kind::Bernoulli => vec![
                wild("P", &[&fx]),
                wild("Q", &[&fx]),
                wild("n", &[&x, &fx, &df]),
            ],
            Kind::RiccatiSpecial => vec![
                wild("a", &[&x, &fx, &df, &zero]),
                wild("b", &[&x, &fx, &df, &zero]),
                wild("c", &[&x, &fx, &df]),
                wild("d", &[&x, &fx, &df]),
            ],
            Kind::RationalRiccati => vec![
                wild("b0", &[&fx, &df]),
                wild("b1", &[&fx, &df]),
                wild("b2", &[&fx, &df]),
            ],
            Kind::SecondNonlinearAutonomousConserved => vec![wild("fy", &[&zero, &df, &d2f])],
            Kind::Liouville => vec![
                wild("d", &[&df, &d2f]),
                wild("e", &[&df]),
                wild("k", &[&df]),
            ],
            Kind::Separable
            | Kind::SeparableReduced
            | Kind::HomogeneousCoeffBest
            | Kind::HomogeneousCoeffSubsIndepDivDep
            | Kind::HomogeneousCoeffSubsDepDivIndep
            | Kind::LinearCoefficients => vec![wild("d", &[&df, &d2f]), wild("e", &[&df])],
            k => unreachable!("{k:?} matches no pattern"),
        }
    }

    /// `self._equation(f(x), x, order)`
    fn equation(&self) -> Expr {
        let (fx, x) = self.fx();
        let df = diff_n(&fx, &x, 1);
        let w = self.wilds();
        match self.kind {
            Kind::FirstExact => &w[0] + &w[1] * df,
            Kind::AlmostLinear => &w[0] * df + &w[1],
            Kind::FirstLinear => df + &w[0] * fx - &w[1],
            Kind::Bernoulli => df + &w[0] * &fx - &w[1] * fx.pow(&w[2]),
            Kind::RiccatiSpecial => {
                &w[0] * df + &w[1] * fx.powi(2) + &w[2] * fx / &x + &w[3] / x.powi(2)
            }
            Kind::SecondNonlinearAutonomousConserved => diff_n(&fx, &x, 2) + &w[0],
            Kind::Liouville => &w[0] * diff_n(&fx, &x, 2) + &w[1] * df.powi(2) + &w[2] * df,
            _ => &w[0] + &w[1] * df,
        }
    }

    /// `self.wilds_match()`
    fn wilds_match(&self) -> Vec<Expr> {
        let Attr::Wilds(m) = self.attr("_wilds_match") else {
            unreachable!("a match")
        };
        let value = |w: &Expr| m.get(w).cloned().unwrap_or_else(s::zero);
        self.wilds().iter().map(value).collect()
    }

    /// `SinglePatternODESolver._matches`
    pub(super) fn pattern_matches(&mut self) -> Option<bool> {
        let mut eqn = self.ode_problem.eq_expanded();
        let (fx, x) = self.fx();
        let order = self.ode_problem.order();
        let df = diff_n(&fx, &x, order);

        if ![1, 2].contains(&order) {
            return Some(false);
        }

        let pattern = self.equation();

        if !coeff(&pattern, &df).has_cls(C::Wild) {
            eqn = expand(&(&eqn / coeff(&eqn, &df)));
        }
        let eqn = collect_func(&eqn, &[diff_n(&fx, &x, 1), fx], &cancel);

        match eqn.match_(&pattern) {
            Some(m) => {
                self.set("_wilds_match", Attr::Wilds(m));
                self.verify()
            }
            None => {
                self.set("_wilds_match", Attr::None);
                Some(false)
            }
        }
    }

    /// `self._verify(f(x))`; `None` where SymPy's method ends without a
    /// `return`.
    fn verify(&mut self) -> Option<bool> {
        Some(match self.kind {
            Kind::FirstExact => self.exact_verify(),
            Kind::AlmostLinear => self.almost_linear_verify(),
            Kind::SecondNonlinearAutonomousConserved => self.ode_problem.is_autonomous(),
            Kind::Liouville => self.liouville_verify(),
            Kind::Separable => self.separable_verify(),
            Kind::SeparableReduced => self.reduced_verify(),
            Kind::HomogeneousCoeffSubsDepDivIndep => self.homogeneous_verify(false),
            Kind::HomogeneousCoeffSubsIndepDivDep => self.homogeneous_verify(true),
            Kind::HomogeneousCoeffBest => {
                self.homogeneous_verify(true) && self.homogeneous_verify(false)
            }
            Kind::LinearCoefficients => return self.linear_coefficients_verify(),
            _ => true,
        })
    }

    fn c1(&self) -> Expr {
        self.ode_problem.get_numbered_constants(1).remove(0)
    }

    fn c1_c2(&self) -> (Expr, Expr) {
        let mut cs = self.ode_problem.get_numbered_constants(2);
        let c2 = cs.remove(1);
        (cs.remove(0), c2)
    }

    // -----------------------------------------------------------------------
    // FirstExact

    fn exact_verify(&mut self) -> bool {
        let (fx, x) = self.fx();
        let w = self.wilds();
        let y = dummy_named("y");

        let m = self.wilds_match();
        let (mut m, mut n) = (m[0].subs(&fx, &y), m[1].subs(&fx, &y));
        let numerator = cancel(&(m.diff(&y) - n.diff(&x)));

        if numerator.is_zero() == Some(true) {
            // Is exact
            return true;
        }
        // The following few conditions try to convert a non-exact
        // differential equation into an exact one.
        let factor_n = cancel(&(&numerator / &n));
        let factor_m = cancel(&(-&numerator / &m));
        let (factor, integration_variable) = if !factor_n.free_symbols().contains(&y) {
            // If (dP/dy - dQ/dx) / Q = f(x)
            // then exp(integral(f(x))*equation becomes exact
            (factor_n, &x)
        } else if !factor_m.free_symbols().contains(&x) {
            // If (dP/dy - dQ/dx) / -P = f(y)
            // then exp(integral(f(y))*equation becomes exact
            (factor_m, &y)
        } else {
            // Couldn't convert to exact
            return false;
        };

        let factor = exp(&integral(&factor, integration_variable));
        m = m * &factor;
        n = n * &factor;
        let (m, n) = (m.subs(&y, &fx), n.subs(&y, &fx));
        let Some(Attr::Wilds(d)) = self.attrs.get_mut("_wilds_match") else {
            unreachable!("a match")
        };
        d.insert(w[0].clone(), m);
        d.insert(w[1].clone(), n);
        true
    }

    pub(super) fn exact_solution(&self) -> Vec<Expr> {
        let m = self.wilds_match();
        let (fx, x) = self.fx();
        let c1 = self.c1();
        let y = dummy_named("y");

        let (m, n) = (m[0].subs(&fx, &y), m[1].subs(&fx, &y));

        let mut inner = integral(&m, &x) + integral(&(&n - integral(&m, &x).diff(&y)), &y);
        if rsympy_num::fixes::on()
            && let Some(a) = own_constant(&m, &x, &y)
        {
            let rest = n - a.diff(&y);
            inner = a + integral(&rest, &y);
        }
        let lhs = rsympy_core::subs_node::subs_node(&inner, &y, &fx);
        vec![eq(&lhs, &c1)]
    }

    // -----------------------------------------------------------------------
    // FirstLinear

    pub(super) fn linear_solution(&self) -> Vec<Expr> {
        let m = self.wilds_match();
        let (p, q) = (&m[0], &m[1]);
        let (fx, x) = self.fx();
        let c1 = self.c1();
        let int_p = integral(p, &x);
        vec![eq(
            &fx,
            &((c1 + integral(&(q * exp(&int_p)), &x)) * exp(&-&int_p)),
        )]
    }

    // -----------------------------------------------------------------------
    // AlmostLinear

    fn almost_linear_verify(&mut self) -> bool {
        let (fx, _) = self.fx();
        let on_fx = [Pattern::Expr(fx.clone())];
        let m = self.wilds_match();
        let (a, b) = (&m[0], &m[1]);
        let (c, b) = if b.is_Add() {
            b.as_independent(&on_fx, None)
        } else {
            (s::zero(), b.clone())
        };
        // a, b and c are the function a(x), b(x) and c(x) respectively.
        // c(x) is obtained by separating out b as terms with and without fx i.e, l(y)
        // The following conditions checks if the given equation is an almost-linear
        // differential equation using the fact that
        // a(x)*(l(y))' / l(y)' is independent of l(y)
        if b.diff(&fx) != s::zero() && !simplify(&(b.diff(&fx) / a)).has(&fx) {
            let factored = factor_terms(&b, false, false, false, true);
            // Gives the term containing fx i.e., l(y)
            let ly = factored.as_independent(&on_fx, Some(false)).1;
            self.set_expr("ly", &ly);
            self.set("ax", Attr::Expr(a / ly.diff(&fx)));
            // cx is taken as -c(x) to simplify expression in the solution integral
            self.set("cx", Attr::Expr(-c));
            self.set("bx", Attr::Expr(factored / ly));
            return true;
        }
        false
    }

    pub(super) fn almost_linear_solution(&self) -> Vec<Expr> {
        let (_, x) = self.fx();
        let c1 = self.c1();
        let (ly, ax) = (self.expr("ly"), self.expr("ax"));
        let (cx, bx) = (self.expr("cx"), self.expr("bx"));
        let int_b = integral(&(bx / &ax), &x);
        vec![eq(
            &ly,
            &((c1 + integral(&((cx / &ax) * exp(&int_b)), &x)) * exp(&-&int_b)),
        )]
    }

    // -----------------------------------------------------------------------
    // Bernoulli

    pub(super) fn bernoulli_solution(&self) -> Vec<Expr> {
        let m = self.wilds_match();
        let (p, q, n) = (&m[0], &m[1], &m[2]);
        let (fx, x) = self.fx();
        let c1 = self.c1();
        if *n == s::one() {
            return vec![eq(&log(&fx), &(c1 + integral(&(-p + q), &x)))];
        }
        let one = s::one();
        let int_p = integral(p, &x);
        let inner = integral(&(q * exp(&(-n * &int_p)) * exp(&int_p)), &x);
        vec![eq(
            &fx.pow(&(&one - n)),
            &((c1 - (n - &one) * inner) * exp(&(-(&one - n) * &int_p))),
        )]
    }

    // -----------------------------------------------------------------------
    // RiccatiSpecial

    pub(super) fn riccati_special_solution(&self) -> Vec<Expr> {
        let m = self.wilds_match();
        let (a, b, c, d) = (&m[0], &m[1], &m[2], &m[3]);
        let (fx, x) = self.fx();
        let c1 = self.c1();
        let two = Expr::integer(2);
        let mu = sqrt(&(Expr::integer(4) * d * b - (a - c).powi(2)));
        let tan = functions::call(C::Tan, vec![&mu / (&two * a) * log(&x) + c1]);
        vec![eq(&fx, &((a - c - mu * tan) / (two * b * x)))]
    }

    // -----------------------------------------------------------------------
    // RationalRiccati

    pub(super) fn rational_riccati_matches(&mut self) -> bool {
        let eqn = self.ode_problem.eq_expanded();
        let (fx, x) = self.fx();
        let order = self.ode_problem.order();

        if order != 1 {
            return false;
        }

        let Some(funcs) = match_riccati(&eqn, &fx, &x) else {
            return false;
        };

        let m: Repl = self.wilds().into_iter().zip(funcs).collect();
        self.set("_wilds_match", Attr::Wilds(m));
        true
    }

    pub(super) fn rational_riccati_solution(&self) -> Vec<Expr> {
        // Match the equation
        let b = self.wilds_match();
        let (fx, x) = self.fx();
        solve_riccati(&fx, &x, &b[0], &b[1], &b[2], true)
    }

    // -----------------------------------------------------------------------
    // SecondNonlinearAutonomousConserved

    pub(super) fn conserved_solution(&self) -> Vec<Expr> {
        let g = self.wilds_match().remove(0);
        let (fx, x) = self.fx();
        let u = dummy_named("u");
        let g = g.subs(&fx, &u);
        let (c1, c2) = self.c1_c2();
        let inside = Expr::integer(-2) * integral(&g, &u) + c1;
        // Integral(1/sqrt(inside), (u, fx))
        let limit = concrete::Limit::Seq(vec![Some(u), Some(fx)]);
        let lhs = concrete::integral(&inv(&sqrt(&inside)), &[limit]);
        vec![eq(&lhs, &(&c2 + &x)), eq(&lhs, &(&c2 - &x))]
    }

    // -----------------------------------------------------------------------
    // Liouville

    fn liouville_verify(&mut self) -> bool {
        let m = self.wilds_match();
        let (d, e, k) = (&m[0], &m[1], &m[2]);
        let y = dummy_named("y");
        self.set_expr("y", &y);
        let (fx, x) = self.fx();
        let g = simplify(&(e / d)).subs(&fx, &y);
        self.set_expr("g", &g);
        let h = simplify(&(k / d)).subs(&fx, &y);
        self.set_expr("h", &h);
        !(h.free_symbols().contains(&y) || g.free_symbols().contains(&x))
    }

    pub(super) fn liouville_solution(&self) -> Vec<Expr> {
        let (fx, x) = self.fx();
        let (c1, c2) = self.c1_c2();
        let (y, g, h) = (self.expr("y"), self.expr("g"), self.expr("h"));
        let int = integral_to(&exp(&integral(&g, &y)), &y, &fx);
        let lhs = int + c1 * integral(&exp(&-integral(&h, &x)), &x) + c2;
        vec![eq(&lhs, &s::zero())]
    }

    // -----------------------------------------------------------------------
    // Separable, SeparableReduced

    fn separable_verify(&mut self) -> bool {
        let m = self.wilds_match();
        let y = dummy_named("y");
        self.set_expr("y", &y);
        let (fx, x) = self.fx();
        let d = separatevars_expr(&m[0].subs(&fx, &y), false);
        let e = separatevars_expr(&m[1].subs(&fx, &y), false);

        // m1[coeff]*m1[x]*m1[y] + m2[coeff]*m2[x]*m2[y]*y'
        let symbols = [x, y];
        let m1 = separatevars_dict(&d, &symbols);
        let m2 = separatevars_dict(&e, &symbols);
        let both = [&m1, &m2]
            .iter()
            .all(|m| m.as_ref().is_some_and(|m| !m.is_empty()));
        self.set("m1", m1.map_or(Attr::None, Attr::Separated));
        self.set("m2", m2.map_or(Attr::None, Attr::Separated));
        both
    }

    pub(super) fn separable_solution(&self) -> Vec<Expr> {
        let (fx, x) = self.fx();
        let y = self.expr("y");
        // self._get_match_object(): m1, m2 as (coeff, x, y), and fx
        let part = |name: &'static str| {
            let m = self.separated(name);
            (get(m, &coeff_key()), get(m, &x), get(m, &y))
        };
        let (m1, m2, fx) = if self.kind == Kind::SeparableReduced {
            let u = self.named("r2", "u").subs(&self.named("r2", "t"), &y);
            let power = self.named("r2", "power");
            let ycoeff = inv(&(&y * (&power - u)));
            let one = s::one();
            (
                (one.clone(), Expr::integer(-1) / &x, one.clone()),
                (one.clone(), one, ycoeff),
                x.pow(&power) * fx,
            )
        } else {
            (part("m1"), part("m2"), fx)
        };
        let c1 = self.c1();
        let int = integral_to(&(m2.0 * m2.2 / m1.2), &y, &fx);
        vec![eq(&int, &(integral(&(-m1.0 * m1.1 / m2.1), &x) + c1))]
    }

    /// `self._degree(expr, x)`: the power of `x` in the first of `exprs`
    /// that has it. `None` is Python's `0` for none.
    fn degree(exprs: &[Expr], x: &Expr) -> Option<Expr> {
        let val = exprs.iter().find(|v| v.has(x))?;
        if val.is_Pow() && val.as_base_exp().0 == *x || val == x {
            Some(val.as_base_exp().1)
        } else {
            Solver::degree(val.args(), x)
        }
    }

    /// `self._powers(expr)`: the different relative powers of `x` with
    /// respect to `f(x)`: `x**p * f(x)**q` gives `{p/q}`.
    fn powers(&mut self, expr: &Expr) -> Vec<Expr> {
        let mut pows: Vec<Expr> = Vec::new();
        let (fx, x) = self.fx();
        let y = dummy_named("y");
        self.set_expr("y", &y);
        let exprs = match expr.cls() {
            c @ (C::Add | C::Mul | C::Pow) => atoms(expr, &[Pattern::Class(c)]),
            _ => vec![expr.clone()],
        };
        let deps = [Pattern::Expr(x.clone()), Pattern::Expr(fx.clone())];
        for arg in exprs.iter().filter(|a| a.has(&x)) {
            let (_, u) = arg.as_independent(&deps, None);
            let u = [u.subs(&fx, &y)];
            let pow = match (Solver::degree(&u, &x), Solver::degree(&u, &y)) {
                (None, None) => raise(ErrorKind::ZeroDivisionError, "division by zero"),
                (p, q) => p.unwrap_or_else(s::zero) / q.unwrap_or_else(s::zero),
            };
            if !pows.contains(&pow) {
                pows.push(pow);
            }
        }
        pows
    }

    fn reduced_verify(&mut self) -> bool {
        let m = self.wilds_match();
        let (fx, x) = self.fx();
        let factor = simplify(&(&x / &fx * &m[0] / &m[1]));
        // Try representing factor in terms of x^n*y
        // where n is lowest power of x in factor;
        // first remove terms like sqrt(2)*3 from factor.atoms(Mul)
        let (num, dem) = factor.as_numer_denom();
        let (num, dem) = (expand(&num), expand(&dem));
        let mut pows = self.powers(&num);
        for p in self.powers(&dem) {
            if !pows.contains(&p) {
                pows.push(p);
            }
        }
        let [power] = &pows[..] else { return false };
        if power.is_cls(C::ComplexInfinity) {
            return false;
        }
        let t = dummy_named("t");
        self.set_expr("t", &t);
        let mut r2 = [("t".into(), Attr::Expr(t.clone()))].into_iter().collect();
        self.set("r2", Attr::Named(PyDict::clone(&r2)));
        let xf = x.pow(power) * fx;
        let test = num.subs(&xf, &t) / dem.subs(&xf, &t);
        let free = test.free_symbols();
        if free.len() == 1 && free[0] == t {
            r2.insert("power".into(), Attr::Expr(power.clone()));
            r2.insert("u".into(), Attr::Expr(test));
            self.set("r2", Attr::Named(r2));
            return true;
        }
        false
    }

    // -----------------------------------------------------------------------
    // HomogeneousCoeffSubsDepDivIndep, HomogeneousCoeffSubsIndepDivDep,
    // HomogeneousCoeffBest

    /// `_verify` of `HomogeneousCoeffSubsIndepDivDep` (`indep_div_dep`) and
    /// of `HomogeneousCoeffSubsDepDivIndep`.
    fn homogeneous_verify(&mut self, indep_div_dep: bool) -> bool {
        let m = self.wilds_match();
        self.set_expr("d", &m[0]);
        self.set_expr("e", &m[1]);
        let y = dummy_named("y");
        self.set_expr("y", &y);
        let (fx, x) = self.fx();
        let d = separatevars_expr(&m[0].subs(&fx, &y), false);
        self.set_expr("d", &d);
        let e = separatevars_expr(&m[1].subs(&fx, &y), false);
        self.set_expr("e", &e);
        let symbols = [x.clone(), y.clone()];
        let ordera = homogeneous_order(&d, &symbols);
        let orderb = homogeneous_order(&e, &symbols);
        if ordera == orderb && ordera.is_some() {
            let u = dummy_named("u");
            self.set_expr("u", &u);
            let one = s::one();
            let test = if indep_div_dep {
                subs_dict(&(e + &u * d), &[(&x, &u), (&y, &one)])
            } else {
                subs_dict(&(d + &u * e), &[(&x, &one), (&y, &u)])
            };
            return simplify(&test) != s::zero();
        }
        false
    }

    /// `self._get_match_object()`: `d, e, u, u1, y, xarg, yarg`.
    fn homogeneous_match_object(&mut self) -> [Expr; 7] {
        let u1 = dummy_named("u1");
        self.set_expr("u1", &u1);
        let linear = self.kind == Kind::LinearCoefficients;
        let (u, xarg, yarg) = if linear {
            (dummy_named("u"), self.expr("xarg"), self.expr("yarg"))
        } else {
            (self.expr("u"), s::zero(), s::zero())
        };
        [
            self.expr("d"),
            self.expr("e"),
            u,
            u1,
            self.expr("y"),
            xarg,
            yarg,
        ]
    }

    /// The end of both `_get_general_solution`s: `log(of) = int + log(C1)`,
    /// combined and moved back.
    fn homogeneous_finish(
        &self,
        of: &Expr,
        int: &Expr,
        c1: &Expr,
        (u, xarg, yarg): (&Expr, &Expr, &Expr),
    ) -> Vec<Expr> {
        let (fx, x) = self.fx();
        let sol = logcombine(&eq(&log(of), &(int + log(c1))), true);
        let gen_sol = subs_seq(
            &sol.subs(&fx, u),
            &[(u, &(u - yarg)), (&x, &(&x - xarg)), (u, &fx)],
        );
        vec![gen_sol]
    }

    pub(super) fn dep_div_indep_solution(&mut self) -> Vec<Expr> {
        let (fx, x) = self.fx();
        let [d, e, u, u1, y, xarg, yarg] = self.homogeneous_match_object();
        let c1 = self.c1();
        let f = subs_dict(&(-&e / (d + &u1 * &e)), &[(&x, &s::one()), (&y, &u1)]);
        let int = integral_to(&f, &u1, &(fx / &x));
        self.homogeneous_finish(&x, &int, &c1, (&u, &xarg, &yarg))
    }

    pub(super) fn indep_div_dep_solution(&mut self) -> Vec<Expr> {
        let (fx, x) = self.fx();
        let [d, e, u, u1, y, xarg, yarg] = self.homogeneous_match_object();
        let c1 = self.c1();
        let f = subs_dict(&(-&d / (e + &u1 * &d)), &[(&x, &u1), (&y, &s::one())]);
        let int = integral_to(&simplify(&f), &u1, &(x / &fx));
        self.homogeneous_finish(&fx, &int, &c1, (&u, &xarg, &yarg))
    }

    /// `HomogeneousCoeffBest._get_general_solution`
    pub(super) fn best_solution(&mut self, simplify_flag: bool) -> Vec<Expr> {
        // There are two substitutions that solve the equation, u1=y/x and u2=x/y
        // They produce different integrals, so try them both and see which
        // one is easier
        let sol1 = self.indep_div_dep_solution();
        let sol2 = self.dep_div_indep_solution();
        let (fx, _) = self.fx();
        let best = |v: Vec<Expr>, hint: &str| {
            if simplify_flag {
                need::odesimp(&self.ode_problem.eq, &v[0], &fx, hint)
            } else {
                Sols::Many(v)
            }
        };
        let sol1 = best(sol1, "1st_homogeneous_coeff_subs_indep_div_dep");
        let sol2 = best(sol2, "1st_homogeneous_coeff_subs_dep_div_indep");
        // (trysolving=not simplify, where simplify is the function)
        let key = |x: &Sols| need::ode_sol_simplicity(x, &fx, false);
        let min = if key(&sol2) < key(&sol1) { sol2 } else { sol1 };
        match min {
            Sols::One(e) => vec![e],
            Sols::Many(v) => v,
        }
    }

    // -----------------------------------------------------------------------
    // LinearCoefficients

    fn linear_coefficients_verify(&mut self) -> Option<bool> {
        let m = self.wilds_match();
        self.set_expr("d", &m[0]);
        self.set_expr("e", &m[1]);
        let w = self.wilds();
        let (a, b) = (&w[0], &w[1]);
        let f = &m[0] / &m[1];
        let (fx, x) = self.fx();
        // (without a match the method returns None)
        let (xarg, yarg) = linear_coeff_match(&f, &fx)?;
        self.set_expr("xarg", &xarg);
        self.set_expr("yarg", &yarg);
        let (u, t) = (dummy_named("u"), dummy_named("t"));
        let y = dummy_named("y");
        self.set_expr("y", &y);
        let df = diff_n(&fx, &x, 1);
        // Dummy substitution for df and f(x).
        let dummy_eq = subs_seq(&self.ode_problem.eq, &[(&df, &t), (&fx, &u)]);
        let dummy_eq = simplify(&subs_seq(
            &dummy_eq,
            &[
                (&x, &(&x + &xarg)),
                (&u, &(&u + &yarg)),
                (&t, &df),
                (&u, &fx),
            ],
        ));
        // get the re-cast values for e and d
        let collected = collect(&expand(&dummy_eq), &[df.clone(), fx.clone()], None, false);
        let Some(r2) = collected.match_(&(a * df + b)).filter(|r| !r.is_empty()) else {
            return Some(false);
        };
        let (d, e) = (get(&r2, b), get(&r2, a));
        self.set_expr("d", &d);
        self.set_expr("e", &e);
        let symbols = [x, fx.clone()];
        let orderd = homogeneous_order(&d, &symbols);
        let ordere = homogeneous_order(&e, &symbols);
        if orderd == ordere && orderd.is_some() {
            self.set("d", Attr::Expr(d.subs(&fx, &y)));
            self.set("e", Attr::Expr(e.subs(&fx, &y)));
            return Some(true);
        }
        Some(false)
    }
}

/// `LinearCoefficients._linear_coeff_match(expr, func)`: `(xarg, yarg)` if
/// `expr` is a function of a ratio `(a1*x + b1*f(x) + c1)/(a2*x + b2*f(x) +
/// c2)`.
pub(crate) fn linear_coeff_match(expr: &Expr, func: &Expr) -> Option<(Expr, Expr)> {
    let x = super::arg0(func);

    // abc(eq): (a, b, c) if eq is a*x + b*f(x) + c with rational a, b, c
    let abc = |e: &Expr| -> Option<Line> {
        let e = mexpand(e);
        let deps = [Pattern::Expr(x.clone()), Pattern::Expr(func.clone())];
        let c = e.as_independent(&deps, Some(true)).0;
        if !c.is_Rational() {
            return None;
        }
        let a = coeff(&e, &x);
        if !a.is_Rational() {
            return None;
        }
        let b = coeff(&e, func);
        if !b.is_Rational() {
            return None;
        }
        (e == &a * &x + &b * func + &c).then_some((a, b, c))
    };

    // match(arg): the coefficients of arg's numerator and denominator
    let match_ = |arg: &Expr| -> Option<(Line, Line, Expr)> {
        let (n, d) = need::together(arg).as_numer_denom();
        let (a1, b1, c1) = abc(&n)?;
        let (a2, b2, c2) = abc(&d)?;
        let d = &a2 * &b1 - &a1 * &b2;
        ((c1.truthy() || c2.truthy()) && d.truthy()).then_some(((a1, b1, c1), (a2, b2, c2), d))
    };

    let mut m: Vec<Expr> = atoms(expr, &[Pattern::Tag(Tag::Function)])
        .iter()
        .filter(|fi| {
            Pattern::type_of(fi) != Pattern::type_of(func)
                && fi.args().len() == 1
                && !fi.arg(0).is_Function()
        })
        .map(super::arg0)
        .collect();
    if m.is_empty() {
        m.push(expr.clone());
    }
    let m1 = match_(&m.pop()?)?;
    if m.iter().any(|mi| match_(mi).as_ref() != Some(&m1)) {
        return None;
    }
    let ((a1, b1, c1), (a2, b2, c2), denom) = m1;
    Some((
        (&b2 * &c1 - &b1 * &c2) / &denom,
        (&a1 * &c2 - &a2 * &c1) / &denom,
    ))
}
