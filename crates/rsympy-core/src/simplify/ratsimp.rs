//! `sympy/simplify/ratsimp.py`.

use std::collections::HashSet;

use rsympy_poly::Order;

use crate::add::add;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::numbers::s;
use crate::ops;
use crate::polyhooks::{cancel, reduced};
use crate::polys::Poly;
use crate::polys::linear::{Solution, Which, solve_linear, subs_all};
use crate::polys::options::Options;
use crate::polys::polytools::{self, parallel_poly_from_expr};
use crate::symbol::dummy;

/// `ratsimp(expr)`: puts an expression over a common denominator, cancels
/// and reduces.
pub fn ratsimp(expr: &Expr) -> Expr {
    let (f, g) = cancel(expr).as_numer_denom();
    let Some((q, r)) = reduced(&f, &g) else {
        return ops::div(&f, &g); // ComputationFailed
    };
    ops::add(&add(q), &cancel(&ops::div(&r, &g)))
}

/// A family of candidates `c_hat/d_hat`: the equations their unknown
/// coefficients have to meet.
struct Candidate {
    c_hat: Poly,
    d_hat: Poly,
    equations: Vec<Expr>,
    unknowns: Vec<Expr>,
}

/// The search of [`ratsimpmodprime`].
struct Search<'a> {
    basis: &'a [Expr],
    gens: &'a [Expr],
    order: Order,
    quick: bool,
    /// The leading monomials of the basis.
    leading: Vec<Vec<i64>>,
    tested: HashSet<(i64, i64)>,
}

impl Search<'_> {
    /// `staircase(n)`: the monomials of degree at most `n` that no leading
    /// monomial of the basis divides.
    fn staircase(&self, n: i64) -> Vec<Expr> {
        let mut out = vec![];
        for n in (1..=n).rev() {
            let mut m = vec![0; self.gens.len()];
            self.monomials(n, 0, &mut m, &mut out);
        }
        out.push(s::one());
        out
    }

    /// Those of degree `n` in the generators from `first` on, times `m`.
    fn monomials(&self, n: i64, first: usize, m: &mut Vec<i64>, out: &mut Vec<Expr>) {
        if n == 0 {
            let divides = |l: &Vec<i64>| l.iter().zip(&*m).all(|(a, b)| a <= b);
            if !self.leading.iter().any(divides) {
                out.push(polytools::monomial_expr(m, self.gens));
            }
            return;
        }
        for i in first..self.gens.len() {
            m[i] += 1;
            self.monomials(n - 1, i, m, out);
            m[i] -= 1;
        }
    }

    /// `reduced(f, G, *gens, order=order)[1]`.
    fn remainder(&self, f: &Expr, gens: &[Expr]) -> Poly {
        let opt = Options {
            order: Some(self.order.clone()),
            ..Options::with_gens(gens)
        };
        match polytools::reduced(f, self.basis, &opt) {
            Ok((_, r, _)) => r,
            Err(e) => e.computation_failed("reduced"),
        }
    }

    /// `_ratsimpmodprime(a, b, allsol, N, D)`: computes a rational
    /// simplification of `a/b` which minimizes the sum of the total degrees
    /// of the numerator and the denominator, starting with the degrees `n`
    /// and `d`.
    fn run(
        &mut self,
        a: &Poly,
        b: &Poly,
        mut all: Vec<Candidate>,
        mut n: i64,
        mut d: i64,
    ) -> (Poly, Poly, Vec<Candidate>) {
        let (mut num, mut den) = (a.clone(), b.clone());
        let mut steps = 0;
        let maxdeg = a.rep.total_degree() + b.rep.total_degree();
        let bound = if self.quick { maxdeg - 1 } else { maxdeg };
        while n + d <= bound {
            if !self.tested.insert((n, d)) {
                break;
            }
            let (m1, m2) = (self.staircase(n), self.staircase(d));
            let new = |name: &str, m: &[Expr]| -> Vec<Expr> {
                (0..m.len())
                    .map(|i| dummy(Some(&format!("{name}{i}")), &[]))
                    .collect()
            };
            let (cs, ds) = (new("c", &m1), new("d", &m2));
            let unknowns = [&cs[..], &ds[..]].concat();
            let gens = [self.gens, &unknowns[..]].concat();
            let combine = |c: &[Expr], m: &[Expr]| {
                let terms = c.iter().zip(m).map(|(c, m)| c * m);
                Poly::with_gens(&add(terms.collect()), &gens)
            };
            let (c_hat, d_hat) = (combine(&cs, &m1), combine(&ds, &m2));
            let r = a.mul(&d_hat).sub(&b.mul(&c_hat));
            let r = self.remainder(&r.expr(), &gens);
            let equations = Poly::from_poly(&r, &Options::with_gens(self.gens)).coeffs(None);
            let which = Which::Particular { quick: true };
            let sol = solve_linear(&equations, &unknowns, which);
            if !sol.iter().all(|(_, v)| *v == s::zero()) {
                // The "free" variables occurring before as parameters
                // might still be in the substituted c, d, so set them
                // to the value chosen before:
                let ones: Solution = unknowns.iter().map(|x| (x.clone(), s::one())).collect();
                let value = |p: &Poly| {
                    let p = subs_all(&subs_all(&p.expr(), &sol), &ones);
                    Poly::from_basic(&p, &Options::with_gens(self.gens))
                };
                (num, den) = (value(&c_hat), value(&d_hat));
                if den.rep.is_zero() {
                    raise(ErrorKind::ValueError, "Ideal not prime?");
                }
                if n + d != maxdeg {
                    all.clear();
                }
                all.push(Candidate {
                    c_hat,
                    d_hat,
                    equations,
                    unknowns,
                });
                break;
            }
            steps += 1;
            n += 1;
            d += 1;
        }
        if steps > 0 {
            (num, den, all) = self.run(&num, &den, all, n, d - steps);
            (num, den, all) = self.run(&num, &den, all, n - steps, d);
        }
        (num, den, all)
    }
}

/// `ratsimpmodprime(expr, G, *gens, quick=quick, polynomial=polynomial,
/// **args)`: simplifies a rational expression modulo the prime ideal that
/// the Groebner basis `G` generates.
///
/// M. Monagan, R. Pearce, Rational Simplification Modulo a Polynomial
/// Ideal (2006), algorithm 1.
pub fn ratsimpmodprime(
    expr: &Expr,
    basis: &[Expr],
    opt: &Options,
    quick: bool,
    polynomial: bool,
) -> Expr {
    // usual preparation of polynomials:
    let (num, denom) = cancel(expr).as_numer_denom();
    let mut all = vec![num.clone(), denom.clone()];
    all.extend(basis.iter().cloned());
    let Ok((polys, opt)) = parallel_poly_from_expr(&all, opt) else {
        return expr.clone();
    };
    let domain = opt.dom().clone();
    if !domain.has_assoc_field() {
        raise(
            ErrorKind::DomainError,
            format!(
                "Cannot compute rational simplification over {}",
                crate::polys::domains::name(&domain)
            ),
        );
    }
    let field = domain.get_field();
    let order = opt.order();
    let leading = polys[2..]
        .iter()
        .map(|g| match g.terms(Some(&order)).first() {
            Some((m, _)) => m.to_vec(),
            None => not_ported("ratsimpmodprime with 0 in the basis"),
        });
    let mut search = Search {
        leading: leading.collect(),
        basis,
        gens: &opt.gens,
        order: order.clone(),
        quick,
        tested: HashSet::new(),
    };
    // preprocessing. this improves performance a bit when deg(num)
    // and deg(denom) are large:
    let num = search.remainder(&num, &opt.gens).as_expr();
    let denom = search.remainder(&denom, &opt.gens).as_expr();
    if polynomial {
        return cancel(&ops::div(&num, &denom));
    }
    let own = Options {
        domain: Some(field),
        ..Options::with_gens(&opt.gens)
    };
    let (num, denom) = (Poly::from_basic(&num, &own), Poly::from_basic(&denom, &own));
    let (mut c, mut d, all) = search.run(&num, &denom, vec![], 0, 0);
    if !quick && !all.is_empty() {
        let which = Which::Particular { quick: false };
        let value = |p: &Poly, sol: &Solution| match Poly::of(&subs_all(&p.expr(), sol)) {
            Some(p) => p.clone(),
            None => not_ported("ratsimpmodprime with a constant solution"),
        };
        let mut best: Option<(usize, Poly, Poly)> = None;
        for a in &all {
            let sol = solve_linear(&a.equations, &a.unknowns, which);
            let (c, d) = (value(&a.c_hat, &sol), value(&a.d_hat, &sol));
            let size = c.terms(None).len() + d.terms(None).len();
            if best.as_ref().is_none_or(|b| size < b.0) {
                best = Some((size, c, d));
            }
        }
        let best = best.expect("a solution");
        (c, d) = (best.1, best.2);
    }
    let mut r = s::one();
    if !domain.is_field() {
        let (cn, p) = c.clear_denoms(true);
        let (dn, q) = d.clear_denoms(true);
        (c, d) = (p, q);
        r = cn / dn;
    }
    let scaled = |p: &Poly, n: Expr| ops::mul(&p.expr(), &n);
    let part = |e: Expr| Poly::of(&e).map_or(e.clone(), Poly::as_expr);
    ops::div(
        &part(scaled(&c, Expr::integer(r.q()))),
        &part(scaled(&d, Expr::integer(r.p()))),
    )
}
