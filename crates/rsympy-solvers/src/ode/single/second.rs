//! The solvers of second order equations by special functions.

use rsympy_core::error::{ErrorKind, not_ported, raise};
use rsympy_core::expr::Expr;
use rsympy_core::functions::misc::cbrt;
use rsympy_core::s;
use rsympy_core::simptools::collect;

use super::{Attr, Solver, diff_n, eq, get, not_subscriptable, sqrt, wild};
use crate::deutils::Key;
use crate::ode::hypergeometric::{
    equivalence_hypergeometric, get_sol_2f1_hypergeometric, match_2nd_2f1_hypergeometric,
    match_2nd_hypergeometric,
};
use crate::ode::need_single::{airyai, airybi, besselj, bessely, cancel, factor, simplify};
use crate::ode::ode::expand;

impl Solver {
    // -----------------------------------------------------------------------
    // SecondHypergeometric

    pub(super) fn hypergeometric_matches(&mut self) -> bool {
        let eqn = self.ode_problem.eq_preprocessed();
        let (func, _) = self.fx();

        let r = match_2nd_hypergeometric(&eqn, &func);
        self.set("match_object", Attr::None);
        let Some((a, b)) = r else { return false };
        // (equivalence_hypergeometric finds only the type "2F1")
        let Some(d) = equivalence_hypergeometric(&a, &b, &func) else {
            return false;
        };
        let mut m = match_2nd_2f1_hypergeometric(&d.i0, &d.k, &d.sing_point, &func);
        m.insert("A".into(), Attr::Expr(a));
        m.insert("B".into(), Attr::Expr(b));
        // We can extend it for 1F1 and 0F1 type also.
        self.set("match_object", Attr::Named(m));
        true
    }

    pub(super) fn hypergeometric_solution(&self) -> Vec<Expr> {
        let eqn = &self.ode_problem.eq;
        let (func, _) = self.fx();
        let get = |k: &'static str| self.named("match_object", k);
        match get_sol_2f1_hypergeometric(eqn, &func, &get) {
            Some(sol) => vec![sol],
            None => raise(
                ErrorKind::NotImplementedError,
                format!("The given ODE {eqn} cannot be solved by the hypergeometric method"),
            ),
        }
    }

    // -----------------------------------------------------------------------
    // SecondLinearBessel

    pub(super) fn bessel_matches(&mut self) -> bool {
        let mut eqn = self.ode_problem.eq_high_order_free();
        let (f, x) = self.fx();
        let order = self.ode_problem.order();
        let df = f.diff(&x);
        let d2f = diff_n(&f, &x, 2);
        let a = wild("a", &[&f, &df]);
        let b = wild("b", &[&x, &f, &df]);
        let a4 = wild("a4", &[&x, &f, &df]);
        let b4 = wild("b4", &[&x, &f, &df]);
        let c4 = wild("c4", &[&x, &f, &df]);
        let d4 = wild("d4", &[&x, &f, &df]);
        let a3 = wild("a3", &[&f, &df, &d2f]);
        let b3 = wild("b3", &[&f, &df, &d2f]);
        let c3 = wild("c3", &[&f, &df, &d2f]);
        let deq = &a3 * &d2f + &b3 * &df + &c3 * &f;
        let syms = [d2f, df, f];
        let matched = |e: &Expr| {
            collect(e, &syms, None, false)
                .match_(&deq)
                .filter(|r| !r.is_empty())
        };
        let mut r = matched(&eqn);
        if order == 2
            && let Some(m) = &r
            && !m.values().all(|v| v.is_polynomial(&[]) == Some(true))
        {
            eqn = expand(&eqn.as_numer_denom().0);
            r = matched(&eqn);
        }
        let Some(r) = r else { return false };
        let (mut ra, mut rb, mut rc) = (get(&r, &a3), get(&r, &b3), get(&r, &c3));
        if ra == s::zero() {
            return false;
        }

        // leading coeff of f(x).diff(x, 2)
        let Some(coeff) = factor(&ra)
            .match_(&(&a4 * (&x - &b).pow(&b4)))
            .filter(|m| !m.is_empty())
        else {
            return false;
        };
        let (coeff_a4, coeff_b4) = (get(&coeff, &a4), get(&coeff, &b4));
        // if coeff[b4] = 0 means constant coefficient
        if coeff_b4 == s::zero() {
            return false;
        }
        let point = get(&coeff, &b);

        if point.truthy() {
            let shifted = &x + &point;
            for r in [&mut ra, &mut rb, &mut rc] {
                *r = simplify(&r.subs(&x, &shifted));
            }
        }

        // making a3 in the form of x**2
        let scale = coeff_a4 * x.pow(&(Expr::integer(-2) + coeff_b4));
        for r in [&mut ra, &mut rb, &mut rc] {
            *r = cancel(&(&*r / &scale));
        }
        // checking if b3 is of form c*(x-b)
        let Some(coeff1) = factor(&rb).match_(&(&a4 * &x)) else {
            return false;
        };
        // c3 maybe of very complex form so I am simply checking (a - b) form
        // if yes later I will match with the standard form of bessel in a and b
        // a, b are wild variable defined above.
        let Some(_coeff2) = expand(&rc).match_(&(&a - &b)) else {
            return false;
        };
        // matching with standard form for c3
        let form = c4.powi(2) * x.pow(&(Expr::integer(2) * &a4));
        let Some(coeff2) = factor(&get(&_coeff2, &a)).match_(&form) else {
            return false;
        };
        let rest = get(&_coeff2, &b);
        let n = if rest == s::zero() {
            Attr::Int(0)
        } else {
            match factor(&rest).match_(&d4.powi(2)) {
                Some(m) => Attr::Expr(get(&m, &d4)),
                None => not_subscriptable(),
            }
        };
        let rn: [(Key, Attr); 5] = [
            ("n".into(), n),
            ("a4".into(), Attr::Expr(get(&coeff2, &c4))),
            ("d4".into(), Attr::Expr(get(&coeff2, &a4))),
            ("c4".into(), Attr::Expr(get(&coeff1, &a4))),
            ("b4".into(), Attr::Expr(point)),
        ];
        self.set("rn", Attr::Named(rn.into_iter().collect()));
        true
    }

    pub(super) fn bessel_solution(&self) -> Vec<Expr> {
        let (fx, x) = self.fx();
        let [n, a4, c4, d4, b4] = ["n", "a4", "c4", "d4", "b4"].map(|k| self.named("rn", k));
        let one = s::one();
        let n = sqrt(&(n.powi(2) + Expr::rational(1, 4) * (&c4 - &one).powi(2)));
        let mut cs = self.ode_problem.get_numbered_constants(2);
        let (c2, c1) = (cs.remove(1), cs.remove(0));
        // Rational(1-c4, 2)
        let power = &one - &c4;
        if power.is_Float() {
            not_ported("2nd_linear_bessel: Rational() of a Float");
        }
        if !power.is_Rational() {
            raise(ErrorKind::TypeError, format!("invalid input: {power}"));
        }
        let power = power / 2;
        let (order, arg) = (n / &d4, a4 * x.pow(&d4) / &d4);
        let sol = x.pow(&power) * (c1 * besselj(&order, &arg) + c2 * bessely(&order, &arg));
        vec![eq(&fx, &sol.subs(&x, &(&x - b4)))]
    }

    // -----------------------------------------------------------------------
    // SecondLinearAiry

    pub(super) fn airy_matches(&mut self) -> bool {
        let eqn = self.ode_problem.eq_high_order_free();
        let (f, x) = self.fx();
        let order = self.ode_problem.order();
        let df = f.diff(&x);
        let a4 = wild("a4", &[&x, &f, &df]);
        let b4 = wild("b4", &[&x, &f, &df]);
        let Some(m) = self.ode_problem.get_linear_coefficients(&eqn, &f, order) else {
            return false;
        };
        if order != 2 {
            return false;
        }
        let at = |i: i64| m.get(&i).expect("a coefficient");
        if *at(2) == s::zero() || at(1).is_zero() != Some(true) {
            return false;
        }
        let rn = cancel(&(at(0) / at(2))).match_(&(&a4 + &b4 * &x));
        let Some(rn) = rn else {
            self.set("rn", Attr::None);
            return false;
        };
        if rn.is_empty() || get(&rn, &b4) == s::zero() {
            self.set("rn", Attr::Wilds(rn));
            return false;
        }
        let rn: [(Key, Attr); 2] = [
            ("b".into(), Attr::Expr(get(&rn, &a4))),
            ("m".into(), Attr::Expr(get(&rn, &b4))),
        ];
        self.set("rn", Attr::Named(rn.into_iter().collect()));
        true
    }

    pub(super) fn airy_solution(&self) -> Vec<Expr> {
        let (fx, x) = self.fx();
        let mut cs = self.ode_problem.get_numbered_constants(2);
        let (c2, c1) = (cs.remove(1), cs.remove(0));
        let (b, m) = (self.named("rn", "b"), self.named("rn", "m"));
        let arg = if m.is_positive() == Some(true) {
            let root = cbrt(&m, None);
            -b / root.powi(2) - root * x
        } else {
            // (the same for a negative m and one of unknown sign)
            let root = cbrt(&-m, None);
            -b / root.powi(2) + root * x
        };
        vec![eq(&fx, &(c1 * airyai(&arg) + c2 * airybi(&arg)))]
    }
}
