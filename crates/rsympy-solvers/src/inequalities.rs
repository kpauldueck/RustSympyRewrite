//! `sympy.solvers.inequalities`: inequalities and systems of them in one
//! real variable.

use rsympy_core::basic::{Pattern, SubsArgs, atoms, subs};
use rsympy_core::compare::py_sort_by;
use rsympy_core::error::{ErrorKind, catch, catch_kind, not_ported, raise, reraise};
use rsympy_core::evalf::evalf;
use rsympy_core::expand::expand_mul;
use rsympy_core::expr::Expr;
use rsympy_core::exprtools::factor_terms;
use rsympy_core::logic::boolalg::{and, eq_py_bool, in_true_false, not};
use rsympy_core::matching::ReplaceQuery;
use rsympy_core::numbers::py_eq;
use rsympy_core::parsing::Obj;
use rsympy_core::parsing::dispatch::iterate;
use rsympy_core::parsing::eval::{Args, sympify_expr, type_name};
use rsympy_core::py::PyDict;
use rsympy_core::relational::{
    equality, greater_than, lhs, rel, rel_op, reversed, rhs, strict_less_than,
};
use rsympy_core::sets::iter::list as set_list;
use rsympy_core::sets::{
    as_relational, boundary, complement, finite_set, inf, intersection, interval_with, is_in,
    is_subset, reals, sup, union,
};
use rsympy_core::symbol::{dummy, symbol};
use rsympy_core::{ClassId as C, Fact, Tag, ops, s};

use crate::need::{self, Poly};

/// `Interval(a, b, left_open, right_open)`
fn interval(a: &Expr, b: &Expr, left_open: bool, right_open: bool) -> Expr {
    interval_with(a, b, left_open, right_open)
}

fn is_true(e: &Expr) -> bool {
    e.is_cls(C::BooleanTrue)
}

fn is_false(e: &Expr) -> bool {
    e.is_cls(C::BooleanFalse)
}

fn is_empty_set(e: &Expr) -> bool {
    e.is_cls(C::EmptySet)
}

/// `set.as_relational(gen)`
fn relational_of(set: &Expr, gen_: &Expr) -> Expr {
    as_relational(set, std::slice::from_ref(gen_))
}

fn neg_oo() -> Expr {
    s::negative_infinity()
}

/// `solve_poly_inequality(poly, rel)`
pub(crate) fn solve_poly_inequality(poly: &Poly, rel_: &str) -> Vec<Expr> {
    let e = poly.as_expr();
    if e.is_number() {
        let t = rel(&e, &s::zero(), Some(rel_), None);
        if is_true(&t) {
            return vec![reals()];
        } else if is_false(&t) {
            return vec![s::empty_set()];
        }
        raise(
            ErrorKind::NotImplementedError,
            format!("could not determine truth value of {t}"),
        );
    }

    let reals_ = poly.real_roots();
    let mut intervals = Vec::new();

    if rel_ == "==" {
        for (root, _) in &reals_ {
            intervals.push(interval(root, root, false, false));
        }
    } else if rel_ == "!=" {
        let mut left = neg_oo();
        let last = (s::infinity(), 1);
        for (right, _) in reals_.iter().chain(std::iter::once(&last)) {
            intervals.push(interval(&left, right, true, true));
            left = right.clone();
        }
    } else {
        let mut sign = if ops::gt(&poly.LC(), &s::zero()).truthy() {
            1
        } else {
            -1
        };

        let (eq_sign, equal) = match rel_ {
            ">" => (1, false),
            "<" => (-1, false),
            ">=" => (1, true),
            "<=" => (-1, true),
            _ => raise(
                ErrorKind::ValueError,
                format!("'{rel_}' is not a valid relation"),
            ),
        };

        let (mut right, mut right_open) = (s::infinity(), true);

        for (left, multiplicity) in reals_.iter().rev() {
            if multiplicity % 2 != 0 {
                if sign == eq_sign {
                    intervals.insert(0, interval(left, &right, !equal, right_open));
                }
                (sign, right, right_open) = (-sign, left.clone(), !equal);
            } else if sign == eq_sign && !equal {
                intervals.insert(0, interval(left, &right, true, right_open));
                (right, right_open) = (left.clone(), true);
            } else if sign != eq_sign && equal {
                intervals.insert(0, interval(left, left, false, false));
            }
        }

        if sign == eq_sign {
            intervals.insert(0, interval(&neg_oo(), &right, true, right_open));
        }
    }

    intervals
}

/// `solve_poly_inequalities(polys)`
pub(crate) fn solve_poly_inequalities(polys: &[(Poly, String)]) -> Expr {
    union(
        polys
            .iter()
            .flat_map(|(p, rel)| solve_poly_inequality(p, rel))
            .collect(),
    )
}

/// `((numer, denom), rel)`
pub(crate) type RationalInequality = ((Poly, Poly), String);

/// `solve_rational_inequalities(eqs)`
pub(crate) fn solve_rational_inequalities(eqs: &[Vec<RationalInequality>]) -> Expr {
    let mut result = s::empty_set();

    for eqs_ in eqs {
        if eqs_.is_empty() {
            continue;
        }

        let mut global_intervals = vec![interval(&neg_oo(), &s::infinity(), false, false)];

        for ((numer, denom), rel) in eqs_ {
            let numer_intervals = solve_poly_inequality(&numer.mul(denom), rel);
            let denom_intervals = solve_poly_inequality(denom, "==");

            let mut intervals = Vec::new();

            for numer_interval in &numer_intervals {
                for global_interval in &global_intervals {
                    let interval =
                        intersection(vec![numer_interval.clone(), global_interval.clone()]);

                    if !is_empty_set(&interval) {
                        intervals.push(interval);
                    }
                }
            }

            global_intervals = intervals;

            let mut intervals = Vec::new();

            for mut global_interval in global_intervals {
                for denom_interval in &denom_intervals {
                    global_interval = complement(&global_interval, denom_interval);
                }

                if !is_empty_set(&global_interval) {
                    intervals.push(global_interval);
                }
            }

            global_intervals = intervals;

            if global_intervals.is_empty() {
                break;
            }
        }

        for interval in global_intervals {
            result = union(vec![result, interval]);
        }
    }

    result
}

/// An item of the lists that `reduce_rational_inequalities` takes.
#[derive(Clone, Debug)]
pub enum Inequality {
    /// A relational, a Boolean, or an expression that is to be 0.
    Expr(Expr),
    /// `(expr, rel)`: `expr rel 0`
    Pair(Expr, String),
}

/// `reduce_rational_inequalities(exprs, gen, relational)`
pub fn reduce_rational_inequalities(
    exprs: &[Vec<Inequality>],
    gen_: &Expr,
    relational: bool,
) -> Expr {
    let mut exact = true;
    let mut solution = s::empty_set(); // add pieces for each group
    for exprs_ in exprs {
        if exprs_.is_empty() {
            continue;
        }
        let mut eqs_: Vec<RationalInequality> = Vec::new();
        let mut sol = reals();
        for item in exprs_ {
            let (expr, mut rel_) = match item {
                Inequality::Pair(e, r) => (e.clone(), r.as_str()),
                Inequality::Expr(e) if e.is_Relational() => (ops::sub(&lhs(e), &rhs(e)), rel_op(e)),
                Inequality::Expr(e) => (e.clone(), "=="),
            };

            let (numer, denom);
            if is_true(&expr) {
                (numer, denom, rel_) = (s::zero(), s::one(), "==");
            } else if is_false(&expr) {
                (numer, denom, rel_) = (s::one(), s::one(), "==");
            } else {
                (numer, denom) = need::together(&expr).as_numer_denom();
            }

            let polys = catch_kind(ErrorKind::PolynomialError, || {
                need::parallel_poly_from_expr(&[numer, denom], std::slice::from_ref(gen_), &[])
            });
            let Some((polys, opt)) = polys else {
                raise(
                    ErrorKind::PolynomialError,
                    "only polynomials and rational functions are supported in this context.",
                );
            };
            let [mut numer, mut denom]: [Poly; 2] = polys.try_into().expect("two polynomials");

            if !opt.domain.is_Exact() {
                (numer, denom, exact) = (numer.to_exact(), denom.to_exact(), false);
            }

            let domain = opt.domain.get_exact();

            if !(domain.is_ZZ() || domain.is_QQ()) {
                // Poly.__truediv__: f.as_expr()/g.as_expr()
                let expr = ops::div(&numer.as_expr(), &denom.as_expr());
                let expr = rel(&expr, &s::zero(), Some(rel_), None);
                let part = solve_univariate_inequality(&expr, gen_, false, &reals(), false);
                sol = intersection(vec![sol, part]);
            } else {
                eqs_.push(((numer, denom), rel_.to_string()));
            }
        }

        if !eqs_.is_empty() {
            sol = intersection(vec![sol, solve_rational_inequalities(&[eqs_])]);
            // `exclude` goes over `eqs`, a list that SymPy never fills
            let exclude = solve_rational_inequalities(&[vec![]]);
            sol = complement(&sol, &exclude);
        }

        solution = union(vec![solution, sol]);
    }

    if !exact && solution.truthy() {
        solution = evalf(&solution, 15);
    }

    if relational {
        solution = relational_of(&solution, gen_);
    }

    solution
}

/// `reduce_abs_inequality(expr, rel, gen)`
pub fn reduce_abs_inequality(expr: &Expr, rel_: &str, gen_: &Expr) -> Expr {
    if gen_.is_extended_real() == Some(false) {
        raise(
            ErrorKind::TypeError,
            "Cannot solve inequalities with absolute values containing non-real variables.",
        );
    }

    fn bottom_up_scan(expr: &Expr) -> Vec<(Expr, Vec<Expr>)> {
        let mut exprs: Vec<(Expr, Vec<Expr>)> = Vec::new();

        if expr.is_Add() || expr.is_Mul() {
            for arg in expr.args() {
                let exprs_ = bottom_up_scan(arg);

                if exprs.is_empty() {
                    exprs = exprs_;
                } else {
                    let mut out = Vec::new();
                    for (e, conds) in &exprs {
                        for (e_, conds_) in &exprs_ {
                            let conds = conds.iter().chain(conds_).cloned().collect();
                            out.push((expr.func(vec![e.clone(), e_.clone()]), conds));
                        }
                    }
                    exprs = out;
                }
            }
        } else if expr.is_Pow() {
            let n = expr.as_base_exp_args().1;
            if !n.is_Integer() {
                raise(
                    ErrorKind::ValueError,
                    "Only Integer Powers are allowed on Abs.",
                );
            }

            let base = expr.as_base_exp_args().0;
            exprs.extend(
                bottom_up_scan(&base)
                    .into_iter()
                    .map(|(e, conds)| (ops::pow(&e, &n), conds)),
            );
        } else if expr.is_cls(C::Abs) {
            let zero = s::zero();
            for (e, conds) in bottom_up_scan(expr.arg(0)) {
                let with = |c: Expr| conds.iter().cloned().chain([c]).collect();
                exprs.push((e.clone(), with(greater_than(&e, &zero))));
                exprs.push((ops::neg(&e), with(strict_less_than(&e, &zero))));
            }
        } else {
            exprs = vec![(expr.clone(), vec![])];
        }

        exprs
    }

    let zero = s::zero();
    let inequalities: Vec<Vec<Inequality>> = bottom_up_scan(expr)
        .into_iter()
        .map(|(expr, conds)| {
            // mapping = {'<': '>', '<=': '>='}
            let expr = match rel_ {
                "<" => rel(&ops::neg(&expr), &zero, Some(">"), None),
                "<=" => rel(&ops::neg(&expr), &zero, Some(">="), None),
                _ => rel(&expr, &zero, Some(rel_), None),
            };
            std::iter::once(expr)
                .chain(conds)
                .map(Inequality::Expr)
                .collect()
        })
        .collect();

    reduce_rational_inequalities(&inequalities, gen_, true)
}

/// `expr.base, expr.exp` of an object with `is_Pow`.
trait PowArgs {
    fn as_base_exp_args(&self) -> (Expr, Expr);
}

impl PowArgs for Expr {
    fn as_base_exp_args(&self) -> (Expr, Expr) {
        if self.is_cls(C::Pow) {
            (self.arg(0).clone(), self.arg(1).clone())
        } else {
            not_ported(format!("base and exp of a {}", self.class_name()))
        }
    }
}

/// `reduce_abs_inequalities(exprs, gen)`
pub fn reduce_abs_inequalities(exprs: &[(Expr, String)], gen_: &Expr) -> Expr {
    and(exprs
        .iter()
        .map(|(expr, rel)| reduce_abs_inequality(expr, rel, gen_))
        .collect())
}

fn cannot_solve(expr: &Expr, gen_: &Expr) -> ! {
    // replace gen with generic x since it's
    // univariate anyway
    let expr = expr.subs(gen_, &symbol("x"));
    raise(
        ErrorKind::NotImplementedError,
        format!("The inequality, {expr}, cannot be solved using solve_univariate_inequality."),
    )
}

/// `solve_univariate_inequality(expr, gen, relational, domain, continuous)`
pub fn solve_univariate_inequality(
    expr: &Expr,
    gen_: &Expr,
    relational: bool,
    domain: &Expr,
    continuous: bool,
) -> Expr {
    if is_subset(domain, &reals()) == Some(false) {
        raise(
            ErrorKind::NotImplementedError,
            "Inequalities in the complex domain are not supported. Try the real domain by \
             setting domain=S.Reals",
        );
    } else if !domain.is_cls(C::Reals) {
        let rv = solve_univariate_inequality(expr, gen_, false, &reals(), continuous);
        let rv = intersection(vec![rv, domain.clone()]);
        return if relational {
            relational_of(&rv, gen_)
        } else {
            rv
        };
    }
    // else: continue with attempt to solve in Real domain

    // This keeps the function independent of the assumptions about `gen`.
    // `solveset` makes sure this function is called only when the domain is
    // real.
    let old_gen = gen_;
    let mut gen_ = gen_.clone();
    let mut expr = expr.clone();
    let mut domain_ = domain.clone();
    let mut domain = domain.clone();
    let finish = |rv: Expr| {
        if relational {
            relational_of(&rv, old_gen)
        } else {
            rv
        }
    };
    if gen_.is_extended_real() == Some(false) {
        return finish(s::empty_set());
    } else if gen_.is_extended_real().is_none() {
        gen_ = dummy(Some("gen"), &[(Fact::ExtendedReal, true)]);
        let rule: PyDict<Expr, Expr> = [(old_gen.clone(), gen_.clone())].into_iter().collect();
        expr = catch_kind(ErrorKind::TypeError, || expr.xreplace(&rule)).unwrap_or_else(|| {
            raise(
                ErrorKind::TypeError,
                "When gen is real, the relational has a complex part which leads to an \
                 invalid comparison like I < 0.",
            )
        });
    }

    if is_true(&expr) {
        return finish(domain);
    } else if is_false(&expr) {
        return finish(s::empty_set());
    }

    let zero = s::zero();
    let compare = |e: &Expr| expr.func(vec![e.clone(), zero.clone()]);
    let mut e = ops::sub(&lhs(&expr), &rhs(&expr));
    let period = need::periodicity(&e, &gen_);
    let rel_ = rel_op(&expr);
    if let Some(period) = period {
        if py_eq(&period, &zero) {
            e = expand_mul(&e, true);
            let const_ = compare(&e);
            if is_true(&const_) {
                return finish(domain);
            } else if is_false(&const_) {
                return finish(s::empty_set());
            }
        } else {
            let frange = need::function_range(&e, &gen_, &domain);

            if rel_ == "<" || rel_ == "<=" {
                if compare(&sup(&frange)).truthy() {
                    return finish(domain);
                } else if !compare(&inf(&frange)).truthy() {
                    return finish(s::empty_set());
                }
            } else if rel_ == ">" || rel_ == ">=" {
                if compare(&inf(&frange)).truthy() {
                    return finish(domain);
                } else if !compare(&sup(&frange)).truthy() {
                    return finish(s::empty_set());
                }
            }

            let (inf_, sup_) = (inf(&domain), sup(&domain));
            if ops::sub(&sup_, &inf_).is_cls(C::Infinity) {
                domain = intersection(vec![interval(&zero, &period, false, true), domain_]);
                domain_ = domain.clone();
            }
        }
    }

    let (n, _) = e.as_numer_denom();
    let solns = catch(|| {
        if !n.free_symbols().contains(&gen_) && e.free_symbols().len() > 1 {
            return None;
        }
        // this might raise ValueError on its own
        // or it might give None...
        need::solvify(&e, &gen_, &domain)
    });
    let solns = match solns {
        Ok(Some(solns)) => solns,
        // in which case we raise ValueError
        Ok(None) => cannot_solve(&expr, &gen_),
        Err(e)
            if e.kind.is_subclass_of(ErrorKind::ValueError)
                || e.kind.is_subclass_of(ErrorKind::NotImplementedError) =>
        {
            cannot_solve(&expr, &gen_)
        }
        Err(e) => reraise(e),
    };

    let expanded_e = expand_mul(&e, true);
    let valid_expr = |x: &Expr| -> Expr {
        // this is used to see if gen=x satisfies the
        // relational by substituting it into the
        // expanded form and testing against 0, e.g.
        // if expr = x*(x + 1) < 2 then e = x*(x + 1) - 2
        // and expanded_e = x**2 + x - 2; the test is
        // whether a given value of x satisfies
        // x**2 + x - 2 < 0
        let v = expanded_e.subs(&gen_, &expand_mul(x, true));
        let r = catch_kind(ErrorKind::TypeError, || compare(&v)).unwrap_or_else(s::false_);
        if is_true(&r) || is_false(&r) {
            return r;
        }
        if v.is_extended_real() == Some(false) {
            s::false_()
        } else {
            let v = evalf(&v, 2);
            if v.is_comparable() {
                return compare(&v);
            }
            // not comparable or couldn't be evaluated
            raise(
                ErrorKind::NotImplementedError,
                format!("relationship did not evaluate: {r}"),
            )
        }
    };
    let valid = |x: &Expr| valid_expr(x).truthy();

    let mut singularities: Vec<Expr> = Vec::new();
    for d in need::denoms(&expr, std::slice::from_ref(&gen_)) {
        match need::solvify(&d, &gen_, &domain) {
            Some(v) => singularities.extend(v),
            None => raise(ErrorKind::TypeError, "'NoneType' object is not iterable"),
        }
    }
    if !continuous {
        domain = need::continuous_domain(&expanded_e, &gen_, &domain);
    }

    let include_x = rel_.contains('=') && rel_ != "!=";
    let (inf_, sup_) = (inf(&domain), sup(&domain));
    let one_set = |e: &Expr| finite_set(vec![e.clone()]);

    let points = catch_kind(ErrorKind::NotImplementedError, || {
        let discontinuities = set_list(&complement(
            &boundary(&domain),
            &finite_set(vec![inf_.clone(), sup_.clone()]),
        ));
        // remove points that are not between inf and sup of domain
        let all = solns
            .iter()
            .chain(&singularities)
            .chain(&discontinuities)
            .cloned()
            .collect();
        let critical_points = intersection(vec![
            finite_set(all),
            interval(&inf_, &sup_, !is_in(&inf_, &domain), !is_in(&sup_, &domain)),
        ]);
        let points = set_list(&critical_points);
        let reals_;
        if points.iter().all(Expr::is_number) {
            reals_ = need::nsort_separated(&points).0;
        } else {
            if points.iter().any(|x| x.is_extended_real().is_none()) {
                // there were some roots that weren't known
                // to be real
                raise(ErrorKind::NotImplementedError, "");
            }
            let mut r: Vec<Expr> = points
                .into_iter()
                .filter(|x| x.is_extended_real() == Some(true))
                .collect();
            if r.len() > 1 {
                let sorted = catch_kind(ErrorKind::TypeError, || {
                    py_sort_by(&mut r, |a, b| ops::lt(a, b).truthy());
                });
                if sorted.is_none() {
                    raise(ErrorKind::NotImplementedError, "");
                }
            }
            reals_ = r;
        }
        (discontinuities, critical_points, reals_)
    });
    let Some((mut discontinuities, critical_points, reals_)) = points else {
        raise(
            ErrorKind::NotImplementedError,
            "sorting of these roots is not supported",
        );
    };

    // If expr contains imaginary coefficients, only take real
    // values of x for which the imaginary part is 0
    let mut make_real = reals();
    let mut only_imaginary = false; // coeffI != 0 and check
    let coeff_i = expanded_e.coeff(&s::imaginary_unit(), 1, false);
    if !py_eq(&coeff_i, &zero) {
        let im_sol = catch_kind(ErrorKind::TypeError, || {
            let mut im_sol = s::empty_set();
            let mut put = |e: Expr| im_sol = union(vec![im_sol.clone(), e]);
            let a = need::solveset(&coeff_i, &gen_, &domain);
            // (S.Reals is an Interval too)
            if !(a.is_cls(C::Interval) || a.is_cls(C::Reals)) {
                for z in set_list(&a) {
                    if !singularities.contains(&z)
                        && valid(&z)
                        && z.is_extended_real() == Some(true)
                    {
                        put(one_set(&z));
                    }
                }
            } else {
                let (mut start, end) = (inf(&a), sup(&a));
                let points = union(vec![critical_points.clone(), one_set(&end)]);
                for z in need::nsort(&set_list(&points)) {
                    let valid_start = valid_expr(&start);
                    if !py_eq(&start, &end) {
                        let valid_z = valid_expr(&z);
                        let pt = pt(&start, &z);
                        if !singularities.contains(&pt)
                            && pt.is_extended_real() == Some(true)
                            && valid(&pt)
                        {
                            let left = valid_start.truthy();
                            let right = valid_z.truthy();
                            put(interval(&start, &z, !left, !right));
                        }
                    }
                    start = z;
                }
                for s_ in &singularities {
                    im_sol = complement(&im_sol, &one_set(s_));
                }
            }
            im_sol
        });
        only_imaginary = im_sol.is_some();
        let im_sol = im_sol.unwrap_or_else(reals);

        if is_empty_set(&im_sol) {
            raise(
                ErrorKind::ValueError,
                format!(
                    "{} contains imaginary parts which cannot be made 0 for any value of \
                     {old_gen} satisfying the inequality, leading to relations like I < 0.",
                    expr.subs(&gen_, old_gen)
                ),
            );
        }

        make_real = intersection(vec![make_real, im_sol]);
    }

    let mut sol_sets = vec![s::empty_set()];

    let mut start = inf_;
    if is_in(&start, &domain) && valid(&start) && start.is_finite() == Some(true) {
        sol_sets.push(one_set(&start));
    }

    for x in reals_ {
        let end = x.clone();

        if valid(&pt(&start, &end)) {
            sol_sets.push(interval(&start, &end, true, true));
        }

        if let Some(i) = singularities.iter().position(|y| *y == x) {
            singularities.remove(i);
        } else {
            let valid_ = if let Some(i) = discontinuities.iter().position(|y| *y == x) {
                discontinuities.remove(i);
                valid(&x)
            } else {
                // it's a solution
                include_x
            };
            if valid_ {
                sol_sets.push(one_set(&x));
            }
        }

        start = end;
    }

    let end = sup_;
    if is_in(&end, &domain) && valid(&end) && end.is_finite() == Some(true) {
        sol_sets.push(one_set(&end));
    }

    if valid(&pt(&start, &end)) {
        sol_sets.push(interval(&start, &end, true, true));
    }

    let rv = if only_imaginary {
        intersection(vec![make_real, domain_])
    } else {
        intersection(vec![union(sol_sets), make_real, domain_]).subs(&gen_, old_gen)
    };
    finish(rv)
}

/// `_pt(start, end)`: a point between start and end
pub fn pt(start: &Expr, end: &Expr) -> Expr {
    let infinite = |e: &Expr| e.is_infinite() == Some(true);
    let half = s::half();
    let two = Expr::integer(2);
    if !infinite(start) && !infinite(end) {
        return ops::div(&ops::add(start, end), &two);
    }
    if infinite(start) && infinite(end) {
        return s::zero();
    }
    if infinite(start) && start.is_extended_positive().is_none()
        || infinite(end) && end.is_extended_positive().is_none()
    {
        raise(
            ErrorKind::ValueError,
            "cannot proceed with unsigned infinite values",
        );
    }
    let (mut start, mut end) = (start, end);
    if infinite(end) && end.is_extended_negative() == Some(true)
        || infinite(start) && start.is_extended_positive() == Some(true)
    {
        (start, end) = (end, start);
    }
    // if possible, use a multiple of self which has
    // better behavior when checking assumptions than
    // an expression obtained by adding or subtracting 1
    if infinite(end) {
        if start.is_extended_positive() == Some(true) {
            ops::mul(start, &two)
        } else if start.is_extended_negative() == Some(true) {
            ops::mul(start, &half)
        } else {
            ops::add(start, &s::one())
        }
    } else if end.is_extended_positive() == Some(true) {
        ops::mul(end, &half)
    } else if end.is_extended_negative() == Some(true) {
        ops::mul(end, &two)
    } else {
        ops::sub(end, &s::one())
    }
}

/// What `classify` in `_solve_inequality` returns.
#[derive(PartialEq)]
enum Class {
    /// `None`: no truth value
    Unknown,
    /// `S.NaN`: an error
    NaN,
    True,
    False,
}

/// `_solve_inequality(ie, s, linear)`
pub fn solve_inequality(ie: &Expr, s_: &Expr, linear: bool) -> Expr {
    let holds = |e: &Expr| e.free_symbols().contains(s_);
    if !holds(ie) {
        return ie.clone();
    }
    let mut ie = ie.clone();
    if rhs(&ie) == *s_ {
        ie = reversed(&ie);
    }
    if lhs(&ie) == *s_ && !holds(&rhs(&ie)) {
        return ie;
    }

    let classify = |ie: &Expr, i: &Expr| -> Class {
        // return True or False if ie evaluates when substituting s with
        // i else None (if unevaluated) or NaN (when there is an error
        // in evaluating)
        let v = catch_kind(ErrorKind::TypeError, || {
            let v = ie.subs(s_, i);
            if v.is_cls(C::NaN) {
                Class::NaN
            } else if !in_true_false(&v) {
                Class::Unknown
            } else if is_true(&v) {
                Class::True
            } else if is_false(&v) {
                Class::False
            } else {
                // 1 or 0: a value, but neither S.true nor S.false
                Class::Unknown
            }
        });
        v.unwrap_or(Class::NaN)
    };

    let mut rv: Option<Expr> = None;
    let oo = s::infinity();
    let noo = neg_oo();
    let zero = s::zero();
    let expr = ops::sub(&lhs(&ie), &rhs(&ie));
    let p = catch(|| {
        let p = Poly::new(&expr, std::slice::from_ref(s_));
        let degree = p.degree();
        let rv = if degree == Some(0) {
            Some(ie.func(vec![p.as_expr(), zero.clone()]))
        } else if !linear && degree > Some(1) {
            // handle in except clause
            raise(ErrorKind::NotImplementedError, "");
        } else {
            None
        };
        (p, rv)
    });
    let p = match p {
        Ok((p, r)) => {
            rv = r;
            Some(p)
        }
        Err(e)
            if e.kind.is_subclass_of(ErrorKind::PolynomialError)
                || e.kind.is_subclass_of(ErrorKind::NotImplementedError) =>
        {
            if linear {
                Some(Poly::new(&expr, &[]))
            } else {
                let mut r = catch_kind(ErrorKind::PolynomialError, || {
                    let ie = vec![Inequality::Expr(ie.clone())];
                    reduce_rational_inequalities(&[ie], s_, true)
                })
                .unwrap_or_else(|| solve_univariate_inequality(&ie, s_, true, &reals(), false));
                // remove restrictions wrt +/-oo that may have been
                // applied when using sets to simplify the relationship
                let set_true =
                    |e: &Expr, old: Expr| subs(e, SubsArgs::Pair(old, s::true_()), false);
                let okoo = classify(&ie, &oo) == Class::True;
                if okoo && classify(&r, &oo) == Class::False {
                    r = set_true(&r, ops::lt(s_, &oo));
                }
                let oknoo = classify(&ie, &noo) == Class::True;
                if oknoo && classify(&r, &noo) == Class::False {
                    r = set_true(&r, ops::lt(&noo, s_));
                    r = set_true(&r, ops::gt(s_, &noo));
                }
                if is_true(&r) {
                    r = if okoo {
                        ops::le(s_, &oo)
                    } else {
                        ops::lt(s_, &oo)
                    };
                    if !oknoo {
                        r = and(vec![ops::lt(&noo, s_), r]);
                    }
                }
                rv = Some(r);
                None
            }
        }
        Err(e) => reraise(e),
    };

    let mut conds = Vec::new();
    let rv = rv.unwrap_or_else(|| {
        let mut e = p.expect("no result yet").as_expr(); // this is in expanded form
        // Do a safe inversion of e, moving non-s terms
        // to the rhs and dividing by a nonzero factor if
        // the relational is Eq/Ne; for other relationals
        // the sign must also be positive or negative
        let deps = [Pattern::Expr(s_.clone())];
        let (b, _) = e.as_independent(&deps, Some(true));
        e = ops::sub(&e, &b);
        let mut r = ops::sub(&zero, &b);
        let ef = factor_terms(&e, false, false, false, true);
        let (mut a, e_) = ef.as_independent(&deps, Some(false));
        e = e_;
        if a.is_zero() != Some(false) // don't divide by potential 0
            || a.is_negative() == a.is_positive()
                && a.is_positive().is_none() // if sign is not known then
                && !["!=", "=="].contains(&rel_op(&ie))
        // reject if not Eq/Ne
        {
            e = ef;
            a = s::one();
        }
        r = ops::div(&r, &a);
        let rv = if a.is_positive() == Some(true) {
            ie.func(vec![e, r])
        } else {
            reversed(&ie).func(vec![e, r])
        };

        // return conditions under which the value is
        // valid, too.
        let mut beginning_denoms = need::denoms(&lhs(&ie), &[]);
        beginning_denoms.extend(need::denoms(&rhs(&ie), &[]));
        let current_denoms = need::denoms(&rv, &[]);
        let mut seen: Vec<Expr> = Vec::new();
        for d in beginning_denoms {
            if current_denoms.contains(&d) || seen.contains(&d) {
                continue;
            }
            seen.push(d.clone());
            let c = solve_inequality(&equality(&d, &zero), s_, linear);
            if c.is_cls(C::Equality) && lhs(&c) == *s_ && classify(&rv, &rhs(&c)) == Class::True {
                // rv is permitting this value but it shouldn't
                conds.push(not(&c));
            }
        }
        if classify(&rv, &noo) == Class::True && classify(&ie, &noo) != Class::True {
            conds.push(ops::lt(&noo, s_));
        }
        if classify(&rv, &oo) == Class::True && classify(&ie, &oo) != Class::True {
            conds.push(ops::lt(s_, &oo));
        }
        rv
    });

    conds.push(rv);
    and(conds)
}

/// `_reduce_inequalities(inequalities, symbols)`
fn reduce_inequalities_(inequalities: &[Expr], symbols: &[Expr]) -> Expr {
    // helper for reduce_inequalities

    let mut poly_part: PyDict<Expr, Vec<(Expr, String)>> = PyDict::new();
    let mut abs_part: PyDict<Expr, Vec<(Expr, String)>> = PyDict::new();
    let mut other = Vec::new();
    let zero = s::zero();

    for inequality in inequalities {
        let (expr, rel_) = (lhs(inequality), rel_op(inequality)); // rhs is 0

        // check for gens using atoms which is more strict than free_symbols to
        // guard against EX domain which won't be handled by
        // reduce_rational_inequalities
        let gens = atoms(&expr, &[Pattern::Tag(Tag::Symbol)]);

        let [gen_] = &gens[..] else {
            let mut common = expr.free_symbols();
            common.retain(|i| symbols.contains(i));
            let [gen_] = &common[..] else {
                raise(
                    ErrorKind::NotImplementedError,
                    "inequality has more than one symbol of interest.",
                );
            };
            let ie = rel(&expr, &zero, Some(rel_), None);
            other.push(solve_inequality(&ie, gen_, false));
            continue;
        };

        if expr.is_polynomial(std::slice::from_ref(gen_)) == Some(true) {
            poly_part
                .setdefault_with(gen_.clone(), Vec::new)
                .push((expr, rel_.to_string()));
        } else {
            let components = expr.find(&ReplaceQuery::Callable(&|u| {
                u.has(gen_)
                    && (u.is_Function() || u.is_Pow() && !u.as_base_exp_args().1.is_Integer())
            }));
            if !components.is_empty() && components.iter().all(|i| i.is_cls(C::Abs)) {
                abs_part
                    .setdefault_with(gen_.clone(), Vec::new)
                    .push((expr, rel_.to_string()));
            } else {
                let ie = rel(&expr, &zero, Some(rel_), None);
                other.push(solve_inequality(&ie, gen_, false));
            }
        }
    }

    let mut all = Vec::new(); // poly_reduced + abs_reduced + other
    for (gen_, exprs) in poly_part.iter() {
        let exprs = exprs
            .iter()
            .map(|(e, r)| Inequality::Pair(e.clone(), r.clone()))
            .collect();
        all.push(reduce_rational_inequalities(&[exprs], gen_, true));
    }
    for (gen_, exprs) in abs_part.iter() {
        all.push(reduce_abs_inequalities(exprs, gen_));
    }
    all.extend(other);
    and(all)
}

/// `reduce_inequalities(inequalities, symbols)`
pub fn reduce_inequalities(inequalities: &[Expr], symbols: &[Expr]) -> Expr {
    let mut gens: Vec<Expr> = Vec::new();
    for i in inequalities {
        for g in i.free_symbols() {
            if !gens.contains(&g) {
                gens.push(g);
            }
        }
    }

    // symbols = (set(symbols) or gens) & gens
    let symbols: Vec<Expr> = gens
        .iter()
        .filter(|g| symbols.is_empty() || symbols.contains(g))
        .cloned()
        .collect();
    if symbols.iter().any(|i| i.is_extended_real() == Some(false)) {
        raise(
            ErrorKind::TypeError,
            "inequalities cannot contain symbols that are not real.",
        );
    }

    // make vanilla symbol real
    let recast: PyDict<Expr, Expr> = gens
        .iter()
        .filter(|i| i.is_extended_real().is_none())
        .map(|i| {
            let d = dummy(i.name(), &[(Fact::ExtendedReal, true)]);
            (i.clone(), d)
        })
        .collect();
    let inequalities: Vec<Expr> = inequalities.iter().map(|i| i.xreplace(&recast)).collect();
    let symbols: Vec<Expr> = symbols.iter().map(|i| i.xreplace(&recast)).collect();

    // prefilter
    let mut keep = Vec::new();
    for i in inequalities {
        let i = if i.is_Relational() {
            // Expr.as_expr is the identity
            for side in i.args() {
                if !side.is_a(Tag::Expr) {
                    raise(
                        ErrorKind::AttributeError,
                        format!("'{}' object has no attribute 'as_expr'", side.class_name()),
                    );
                }
            }
            i.func(vec![ops::sub(&lhs(&i), &rhs(&i)), s::zero()])
        } else if !in_true_false(&i) {
            equality(&i, &s::zero())
        } else {
            i
        };
        if eq_py_bool(&i, true) {
            continue;
        } else if eq_py_bool(&i, false) {
            return s::false_();
        }
        if lhs(&i).is_number() {
            raise(
                ErrorKind::NotImplementedError,
                format!("could not determine truth value of {i}"),
            );
        }
        keep.push(i);
    }

    // solve system
    let rv = reduce_inequalities_(&keep, &symbols);

    // restore original symbols and return
    let back: PyDict<Expr, Expr> = recast.iter().map(|(k, v)| (v.clone(), k.clone())).collect();
    rv.xreplace(&back)
}

// ---------------------------------------------------------------------------

fn text(o: &Obj) -> String {
    match o {
        Obj::Str(t) => t.to_string(),
        o => not_ported(format!("a relation given as a {}", type_name(o))),
    }
}

/// The two items of a pair.
fn pair(o: &Obj) -> (Obj, Obj) {
    match &iterate(o)[..] {
        [a, b] => (a.clone(), b.clone()),
        _ => raise(ErrorKind::ValueError, "expected 2 values to unpack"),
    }
}

/// A Poly given to a function that insists on one.
fn poly(o: &Obj) -> Poly {
    match o {
        Obj::Expr(e) if matches!(e.class_name(), "Poly" | "PurePoly") => Poly(e.clone()),
        Obj::Py(_) | Obj::Entry(_) => not_ported("this object as a Poly"),
        _ => raise(
            ErrorKind::ValueError,
            "For efficiency reasons, `poly` should be a Poly instance",
        ),
    }
}

fn inequality(o: &Obj) -> Inequality {
    match o {
        Obj::Tuple(_) => {
            let (e, r) = pair(o);
            Inequality::Pair(sympify_expr(&e), text(&r))
        }
        Obj::Expr(e) => Inequality::Expr(e.clone()),
        o => raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'is_Relational'", type_name(o)),
        ),
    }
}

/// `iterable(o)`, and then its items.
fn iterable(o: &Obj) -> Option<Vec<Obj>> {
    match o {
        Obj::List(_) | Obj::Tuple(_) | Obj::Dict(_) => Some(iterate(o)),
        Obj::Set(v) => Some(v.to_vec()),
        Obj::Expr(e) if e.is_cls(C::Tuple) => Some(iterate(o)),
        Obj::Expr(e) if e.is_a(Tag::Set) => Some(set_list(e).into_iter().map(Obj::Expr).collect()),
        Obj::Py(_) => not_ported("iterable() of this object"),
        _ => None,
    }
}

fn flag(o: Option<Obj>, default: bool) -> bool {
    o.map_or(default, |o| o.truthy())
}

/// The functions of this module, by the name after `sympy.solvers.inequalities.`.
pub(crate) fn route(name: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(Obj::Expr(match name {
        "solve_poly_inequality" => {
            let [p, r] = args.bind(["poly", "rel"], 2).map(|o| o.expect("required"));
            let v = solve_poly_inequality(&poly(&p), &text(&r));
            return Ok(Obj::list(v.into_iter().map(Obj::Expr).collect()));
        }
        "solve_poly_inequalities" => {
            let [polys] = args.bind(["polys"], 1).map(|o| o.expect("required"));
            let polys: Vec<(Poly, String)> = iterate(&polys)
                .iter()
                .map(|p| {
                    let (p, r) = pair(p);
                    (poly(&p), text(&r))
                })
                .collect();
            solve_poly_inequalities(&polys)
        }
        "solve_rational_inequalities" => {
            let [eqs] = args.bind(["eqs"], 1).map(|o| o.expect("required"));
            let one = |o: &Obj| {
                let (nd, r) = pair(o);
                let (n, d) = pair(&nd);
                ((poly(&n), poly(&d)), text(&r))
            };
            let eqs: Vec<Vec<RationalInequality>> = iterate(&eqs)
                .iter()
                .map(|v| iterate(v).iter().map(one).collect())
                .collect();
            solve_rational_inequalities(&eqs)
        }
        "reduce_rational_inequalities" => {
            let [exprs, gen_, relational] = args.bind(["exprs", "gen", "relational"], 2);
            let exprs: Vec<Vec<Inequality>> = iterate(&exprs.expect("required"))
                .iter()
                .map(|v| iterate(v).iter().map(inequality).collect())
                .collect();
            let gen_ = sympify_expr(&gen_.expect("required"));
            reduce_rational_inequalities(&exprs, &gen_, flag(relational, true))
        }
        "reduce_abs_inequality" => {
            let [e, r, gen_] = args
                .bind(["expr", "rel", "gen"], 3)
                .map(|o| o.expect("required"));
            reduce_abs_inequality(&sympify_expr(&e), &text(&r), &sympify_expr(&gen_))
        }
        "reduce_abs_inequalities" => {
            let [exprs, gen_] = args.bind(["exprs", "gen"], 2).map(|o| o.expect("required"));
            let exprs: Vec<(Expr, String)> = iterate(&exprs)
                .iter()
                .map(|p| {
                    let (e, r) = pair(p);
                    (sympify_expr(&e), text(&r))
                })
                .collect();
            reduce_abs_inequalities(&exprs, &sympify_expr(&gen_))
        }
        "solve_univariate_inequality" => {
            let [e, gen_, relational, domain, continuous] =
                args.bind(["expr", "gen", "relational", "domain", "continuous"], 2);
            solve_univariate_inequality(
                &sympify_expr(&e.expect("required")),
                &sympify_expr(&gen_.expect("required")),
                flag(relational, true),
                &domain.as_ref().map_or_else(reals, sympify_expr),
                flag(continuous, false),
            )
        }
        "_pt" => {
            let [a, b] = args.bind(["start", "end"], 2).map(|o| o.expect("required"));
            pt(&sympify_expr(&a), &sympify_expr(&b))
        }
        "_solve_inequality" => {
            let [ie, s_, linear] = args.bind(["ie", "s", "linear"], 2);
            solve_inequality(
                &sympify_expr(&ie.expect("required")),
                &sympify_expr(&s_.expect("required")),
                flag(linear, false),
            )
        }
        "reduce_inequalities" => {
            let [i, symbols] = args.bind(["inequalities", "symbols"], 1);
            let all = |o: &Obj| -> Vec<Expr> {
                match iterable(o) {
                    Some(v) => v.iter().map(sympify_expr).collect(),
                    None => vec![sympify_expr(o)],
                }
            };
            let symbols = symbols.as_ref().map_or_else(Vec::new, all);
            reduce_inequalities(&all(&i.expect("required")), &symbols)
        }
        _ => return Err(args),
    }))
}
