//! `Sum.is_convergent`, `Sum.is_absolutely_convergent` and
//! `Sum.euler_maclaurin`.

use crate::error::{ErrorKind, catch_kind, not_ported, raise};
use crate::expr::Expr;
use crate::exprtools::{py_gt, py_lt};
use crate::functions::combnumbers::bernoulli;
use crate::functions::factorials::factorial;
use crate::functions::{Hints, abs, log};
use crate::generated::ClassId as C;
use crate::numbers::{py_eq, s};
use crate::ops;
use crate::py::PyDict;
use crate::symbol::{dummy, wild};

use super::super::{Limit, hooks, limits, with_limits};
use super::sum3;

fn replaced(e: &Expr, old: &Expr, new: &Expr) -> Expr {
    let mut rule = PyDict::new();
    rule.insert(old.clone(), new.clone());
    e.xreplace(&rule)
}

/// `try: ... except NotImplementedError: pass`
fn attempt<T>(f: impl FnOnce() -> Option<T>) -> Option<T> {
    catch_kind(ErrorKind::NotImplementedError, f).flatten()
}

/// The subsets of `0..n` with `k` members, as `itertools.combinations`.
fn combinations(n: usize, k: usize) -> Vec<Vec<usize>> {
    crate::logic::boolalg::combinations(n, k)
}

/// `Sum.is_convergent()`: `true` or `false`.
pub fn is_convergent(e: &Expr) -> Expr {
    let (yes, no) = (s::true_(), s::false_());
    let (one, zero) = (s::one(), s::zero());
    let limit = &limits(e)[0];
    let (mut sym, mut lower_limit, mut upper_limit) = (
        limit.arg(0).clone(),
        limit.arg(1).clone(),
        limit.arg(2).clone(),
    );
    let mut sequence_term = hooks::simplify(e.arg(0));

    if sequence_term.free_symbols().len() > 1 {
        raise(
            ErrorKind::NotImplementedError,
            "convergence checking for more than one symbol containing series is not handled",
        );
    }

    if lower_limit.is_finite() == Some(true) && upper_limit.is_finite() == Some(true) {
        return yes;
    }

    // transform sym -> -sym and swap the upper_limit = S.Infinity
    // and lower_limit = - upper_limit
    if lower_limit.is_cls(C::NegativeInfinity) {
        if upper_limit.is_cls(C::Infinity) {
            let right = is_convergent(&sum3(&sequence_term, &sym, &zero, &s::infinity()));
            if !right.truthy() {
                return right;
            }
            return is_convergent(&sum3(&sequence_term, &sym, &s::negative_infinity(), &zero));
        }
        sequence_term = hooks::simplify(&replaced(&sequence_term, &sym, &-&sym));
        lower_limit = -upper_limit;
        upper_limit = s::infinity();
    }

    let sym_ = dummy(sym.name(), &hooks::POSITIVE_INTEGER);
    sequence_term = replaced(&sequence_term, &sym, &sym_);
    sym = sym_;

    let interval = crate::sets::interval(&lower_limit, &upper_limit, &no, &no);

    // Piecewise function handle
    if sequence_term.is_Piecewise() {
        for piece in sequence_term.args() {
            let (func, cond) = (piece.arg(0), piece.arg(1));
            // see if it represents something going to oo
            if *cond == yes
                || crate::sets::sup(&crate::sets::as_set::as_set(cond)).is_cls(C::Infinity)
            {
                return is_convergent(&sum3(func, &sym, &lower_limit, &upper_limit));
            }
        }
        return yes;
    }

    //  -------- Divergence test -----------
    let diverges = |term: &Expr| {
        attempt(|| hooks::limit_seq(term, &sym)).is_some_and(|v| v.is_zero() == Some(false))
    };
    if diverges(&sequence_term) || diverges(&ops::abs(&sequence_term)) {
        return no;
    }

    let order = crate::order::order(
        &sequence_term,
        &[crate::construct::raw(
            C::Tuple,
            vec![sym.clone(), s::infinity()],
        )],
    );
    // (O of a bounded term can be the term's limit itself)
    let order_expr = match order.cls() {
        C::Order => order.arg(0).clone(),
        _ => not_ported("Sum.is_convergent: an O() that is no Order"),
    };

    // --------- p-series test (1/n**p) ----------
    let (p, q, r) = (wild("p", &[]), wild("q", &[]), wild("r", &[]));
    if let Some(m) = order_expr.match_(&sym.pow(&p)) {
        let v = m.get(&p).expect("matched");
        if py_lt(v, &s::negative_one()) {
            return yes;
        }
        if crate::exprtools::py_ge(v, &s::negative_one()) {
            return no;
        }
    }

    // ------------- comparison test -------------
    // 1/(n**p*log(n)**q*log(log(n))**r) comparison
    let log_inv = log(&ops::reflected::div(&one, &sym));
    let comparison = |base: Expr| {
        ops::reflected::div(
            &one,
            &(sym.pow(&p) * base.pow(&q) * log(&-&log_inv).pow(&r)),
        )
    };
    let n_log_test = order_expr
        .match_(&comparison(log_inv.clone()))
        .filter(|m| !m.is_empty())
        .or_else(|| order_expr.match_(&comparison(-&log_inv)));
    if let Some(m) = n_log_test {
        let get = |k: &Expr| m.get(k).expect("matched").clone();
        let (p, q, r) = (get(&p), get(&q), get(&r));
        let is_one = |v: &Expr| py_eq(v, &one);
        if py_gt(&p, &one)
            || is_one(&p) && py_gt(&q, &one)
            || p == q && is_one(&q) && py_gt(&r, &one)
        {
            return yes;
        }
        return no;
    }

    // ------------- Limit comparison test -----------
    // (1/n) comparison
    if attempt(|| {
        let v = hooks::limit_seq(&(&sym * &sequence_term), &sym)?;
        (v.is_number() && py_gt(&v, &zero)).then_some(())
    })
    .is_some()
    {
        return no;
    }

    // ----------- ratio test ----------------
    let next_sequence_term = replaced(&sequence_term, &sym, &(&sym + 1));
    let ratio = hooks::combsimp(&crate::powsimp::powsimp(
        &(next_sequence_term / &sequence_term),
        crate::powsimp::Combine::All,
    ));
    let lim_ratio = catch_kind(ErrorKind::NotImplementedError, || {
        let v = hooks::limit_seq(&ratio, &sym);
        let verdict = v
            .as_ref()
            .filter(|v| v.is_number() && !v.is_cls(C::NaN))
            .and_then(|v| {
                if py_gt(&ops::abs(v), &one) {
                    Some(s::false_())
                } else if py_lt(&ops::abs(v), &one) {
                    Some(s::true_())
                } else {
                    None
                }
            });
        (v, verdict)
    });
    let lim_ratio = match lim_ratio {
        Some((_, Some(verdict))) => return verdict,
        Some((v, None)) => v,
        None => None,
    };

    // The value of a test below or above 1.
    let against_one = |v: Option<Expr>, above: &Expr, below: &Expr| -> Option<Expr> {
        let v = v.filter(Expr::is_number)?;
        if py_gt(&v, &one) {
            Some(above.clone())
        } else if py_lt(&v, &one) {
            Some(below.clone())
        } else {
            None
        }
    };

    // ---------- Raabe's test --------------
    if lim_ratio.is_some_and(|v| py_eq(&v, &one)) {
        // ratio test inconclusive
        let test_val = &sym * (&sequence_term / sequence_term.subs(&sym, &(&sym + 1)) - 1);
        let test_val = crate::simplify::gammasimp::gammasimp(&test_val);
        if let Some(v) = attempt(|| against_one(hooks::limit_seq(&test_val, &sym), &yes, &no)) {
            return v;
        }
    }

    // ----------- root test ----------------
    // lim = Limit(abs(sequence_term)**(1/sym), sym, S.Infinity)
    if let Some(v) = attempt(|| {
        let root = ops::abs(&sequence_term).pow(&ops::reflected::div(&one, &sym));
        against_one(hooks::limit_seq(&root, &sym), &no, &yes)
    }) {
        return v;
    }

    // ------------- alternating series test -----------
    let pattern = s::negative_one().pow(&(&sym + &p)) * &q;
    let Some(dict_val) = sequence_term.match_(&pattern) else {
        raise(
            ErrorKind::TypeError,
            "'NoneType' object is not subscriptable",
        )
    };
    let get = |k: &Expr| match dict_val.get(k) {
        Some(v) => v,
        None => raise(ErrorKind::KeyError, k.to_string()),
    };
    if !get(&p).has(&sym) && hooks::is_decreasing(get(&q), &interval) == Some(true) {
        return yes;
    }

    // ------------- integral test --------------
    let mut check_interval = None;
    let maxima = hooks::solveset(&sequence_term.diff(&sym), &sym, &interval);
    if !maxima.truthy() {
        check_interval = Some(interval.clone());
    } else if maxima.is_cls(C::FiniteSet) && crate::sets::sup(&maxima).is_number() {
        check_interval = Some(crate::sets::interval(
            &crate::sets::sup(&maxima),
            &crate::sets::sup(&interval),
            &no,
            &no,
        ));
    }
    if let Some(check) = check_interval
        && (hooks::is_decreasing(&sequence_term, &check) == Some(true)
            || hooks::is_decreasing(&-&sequence_term, &check) == Some(true))
    {
        let integral_val = with_limits(
            C::Integral,
            &sequence_term,
            &[super::limit3(&sym, &lower_limit, &upper_limit)],
        );
        if let Some(v) = attempt(|| {
            let v = integral_val.doit(&Hints::default());
            v.is_number().then(|| v.is_finite())
        }) {
            return match v {
                Some(true) => yes,
                Some(false) => no,
                None => not_ported("Sum.is_convergent: S(None)"),
            };
        }
    }

    // ----- Dirichlet and bounded times convergent tests -----
    if order_expr.is_Mul() {
        let args = order_expr.args();
        let m = dummy(Some("m"), &[(crate::facts::Fact::Integer, true)]);
        let dirichlet_test = |g_n: &Expr| {
            attempt(|| {
                let sum = sum3(g_n, &sym, &crate::sets::inf(&interval), &m);
                let v = hooks::limit_seq(&sum.doit(&Hints::default()), &m)?;
                (v.is_finite() == Some(true)).then(s::true_)
            })
        };
        let bounded_convergent_test = |g1_n: &Expr, g2_n: &Expr| {
            attempt(|| {
                let v = hooks::limit_seq(g1_n, &sym)?;
                let bounded = v.is_finite() == Some(true)
                    || v.is_cls(C::AccumulationBounds)
                        && (v.arg(1) - v.arg(0)).is_finite() == Some(true);
                (bounded
                    && is_absolutely_convergent(&sum3(g2_n, &sym, &lower_limit, &upper_limit))
                        .truthy())
                .then(s::true_)
            })
        };
        for n in 1..args.len() {
            for chosen in combinations(args.len(), n) {
                let (a, b): (Vec<_>, Vec<_>) = args
                    .iter()
                    .enumerate()
                    .partition(|(i, _)| chosen.contains(i));
                let product = |v: Vec<(usize, &Expr)>| {
                    crate::mul::mul(v.iter().map(|x| x.1.clone()).collect())
                };
                let (a_n, b_n) = (product(a), product(b));
                if hooks::is_decreasing(&a_n, &interval) == Some(true)
                    && let Some(v) = dirichlet_test(&b_n)
                {
                    return v;
                }
                if let Some(v) = bounded_convergent_test(&a_n, &b_n) {
                    return v;
                }
            }
        }
    }

    raise(
        ErrorKind::NotImplementedError,
        format!(
            "The algorithm to find the Sum convergence of {} is not yet implemented",
            replaced(&sequence_term, &sym, limit.arg(0))
        ),
    )
}

/// `Sum.is_absolutely_convergent()`.
pub fn is_absolutely_convergent(e: &Expr) -> Expr {
    // Sum(abs(self.function), self.limits): the limits as one Tuple of
    // Tuples, which flattens to one limit
    let limits: Vec<Option<Expr>> = limits(e).iter().cloned().map(Some).collect();
    is_convergent(&super::super::sum(
        &ops::abs(e.arg(0)),
        &[Limit::Seq(limits)],
    ))
}

/// `Sum.euler_maclaurin(m, n, eps, eval_integral)`: an Euler-Maclaurin
/// approximation of the sum, with `m` leading terms and `n` derivatives,
/// and an error estimate.
pub fn euler_maclaurin(e: &Expr, m: i64, n: i64, eps: &Expr, eval_integral: bool) -> (Expr, Expr) {
    let [limit] = limits(e) else {
        raise(ErrorKind::ValueError, "More than 1 limit")
    };
    let (true_, false_, zero) = (s::true_(), s::false_(), s::zero());
    let mut f = e.arg(0).clone();
    let (i, mut a, mut b) = (limit.arg(0), limit.arg(1).clone(), limit.arg(2).clone());
    let mut m = m;
    if ops::gt(&a, &b) == true_ {
        if py_eq(&(&a - &b), &s::one()) {
            return (zero.clone(), zero);
        }
        (a, b) = (&b + 1, &a - 1);
        f = -f;
    }
    let small = |term: &Expr| ops::lt(&abs(&crate::evalf::evalf(term, 3)), eps);
    let mut s_ = zero.clone();
    if m != 0 {
        if b.is_Integer() && a.is_Integer() {
            m = m.min((&b - &a + 1).p().as_i64().unwrap_or(i64::MAX));
        }
        if !eps.truthy() || f.is_polynomial(std::slice::from_ref(i)) == Some(true) {
            s_ = crate::add::add((0..m).map(|k| f.subs(i, &(&a + k))).collect());
        } else {
            let term = f.subs(i, &a);
            if term.truthy() {
                let test = small(&term);
                if test == true_ {
                    return (s_, abs(&term));
                } else if test != false_ {
                    // a symbolic Relational class, can't go further
                    return (term, zero);
                }
            }
            s_ = term;
            for k in 1..m {
                let term = f.subs(i, &(&a + k));
                if small(&term).truthy() && !py_eq(&term, &zero) {
                    return (s_, abs(&term));
                }
                s_ = s_ + term;
            }
        }
        if py_eq(&(&b - &a + 1), &Expr::integer(m)) {
            return (s_, zero);
        }
        a = a + m;
    }
    let x = dummy(Some("x"), &[]);
    let mut integral = with_limits(C::Integral, &f.subs(i, &x), &[super::limit3(&x, &a, &b)]);
    if eval_integral {
        integral = integral.doit(&Hints::default());
    }
    s_ = s_ + integral;

    let fpoint = |e: &Expr| {
        let at_b = if b.is_cls(C::Infinity) {
            s::zero()
        } else {
            e.subs(i, &b)
        };
        (e.subs(i, &a), at_b)
    };
    let (fa, fb) = fpoint(&f);
    let iterm = (fa + fb) / 2;
    let mut g = f.diff(i);
    let mut k = 1;
    loop {
        let (ga, gb) = fpoint(&g);
        let order = Expr::integer(2 * k);
        let term = bernoulli(&order, None) / factorial(&order) * (gb - ga);
        if k > n {
            return (s_ + iterm, abs(&term));
        }
        if eps.truthy() && term.truthy() {
            let term_evalf = crate::evalf::evalf(&term, 3);
            if term_evalf.is_cls(C::NaN) {
                return (s::nan(), s::nan());
            }
            if ops::lt(&abs(&term_evalf), eps).truthy() {
                return (s_ + iterm, abs(&term));
            }
        }
        s_ = s_ + term;
        // g.diff(i, 2, simplify=False)
        g = crate::derivative::derivative_with(
            &g,
            &[crate::derivative::pair(i, &Expr::integer(2))],
            crate::derivative::Options {
                simplify: false,
                ..crate::derivative::EVALUATED
            },
        );
        k += 1;
    }
}
