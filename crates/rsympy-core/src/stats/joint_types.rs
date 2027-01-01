//! `sympy.stats.joint_rv_types`: the distributions with more than one
//! component, and the functions that make their random variables.

use super::joint;
use super::mx;
use super::rv::{self, fuzzy, param, value_check};
use super::stochastic::{add_from, f1, indexed, int, mul_from, py_sum, sqrt};
use crate::concrete::{Limit, product, sum};
use crate::containers::tuple;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::functions::{self, exp, lambda, piecewise::piecewise};
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::parsing::eval::{sympify_expr, type_error};
use crate::parsing::pyobj::Obj;
use crate::relational::equality;
use crate::sets;
use crate::symbol::symbol_with;

/// The entries of a vector parameter, as `for x in alpha` gives them.
fn entries(m: &Expr) -> Vec<Expr> {
    if mx::is_matrix(m) {
        return mx::tolist(m).concat();
    }
    if m.is_cls(C::Tuple) {
        return m.args().to_vec();
    }
    type_error(format!("'{}' object is not iterable", m.class_name()))
}

fn sum_of(v: &[Expr]) -> Expr {
    py_sum(v.iter().cloned()).unwrap_or_else(s::zero)
}

fn positive(e: &Expr) -> Option<bool> {
    fuzzy(&ops::gt(e, &int(0)))
}

/// `(e >= 0, e <= 1)`.
fn in_unit(e: &Expr) -> [Option<bool>; 2] {
    [fuzzy(&ops::ge(e, &int(0))), fuzzy(&ops::le(e, &int(1)))]
}

fn gamma(x: &Expr) -> Expr {
    f1(C::Gamma, x)
}

fn factorial(x: &Expr) -> Expr {
    f1(C::Factorial, x)
}

/// `dist.is_Continuous`.
pub(crate) fn is_continuous(d: &Expr) -> bool {
    rv::stats_class(d).and_then(|c| c.is_continuous) == Some(true)
}

/// `dist.is_Discrete`.
pub(crate) fn is_discrete(d: &Expr) -> bool {
    rv::stats_class(d).and_then(|c| c.is_discrete) == Some(true)
}

/// `pdf(*args)` of the `pdf` a handmade distribution holds.
pub(crate) fn call_pdf(f: &Expr, args: &[Expr]) -> Expr {
    if f.is_cls(C::Lambda) {
        return lambda::call(f, args);
    }
    not_ported(format!(
        "calling the {} of a JointDistribution",
        f.class_name()
    ))
}

/// `set_**k` with the size of a vector.
fn set_power(set: &Expr, k: &Expr) -> Expr {
    let n = k.as_int().and_then(rsympy_num::Int::as_i64);
    match n.and_then(|n| usize::try_from(n).ok()) {
        Some(n) => sets::product_set(vec![set.clone(); n]),
        None => raise(ErrorKind::ValueError, "Exponent must be a positive Integer"),
    }
}

/// `dist.check(*args)`.
pub(crate) fn check(d: &Expr) {
    let p = |name: &str| param(d, name);
    match d.cls() {
        C::MultivariateNormalDistribution
        | C::MultivariateLaplaceDistribution
        | C::MultivariateTDistribution => {
            let (mu, sigma) = (d.arg(0), d.arg(1));
            value_check(
                &[Some(mx::shape(mu).0 == mx::shape(sigma).0)],
                "Size of the mean vector and covariance matrix are incorrect.",
            );
            // check if covariance matrix is positive (semi) definite or not.
            if !mx::is_matrix_symbol(sigma) {
                let ok = if d.is_cls(C::MultivariateNormalDistribution) {
                    mx::is_positive_semidefinite(sigma)
                } else {
                    mx::is_positive_definite(sigma)
                };
                value_check(&[ok], "The covariance matrix must be positive definite. ");
            }
        }
        C::NormalGammaDistribution => {
            value_check(&[p("mu").is_real()], "Location must be real.");
            value_check(&[positive(&p("lamda"))], "Lambda must be positive");
            value_check(&[positive(&p("alpha"))], "alpha must be positive");
            value_check(&[positive(&p("beta"))], "beta must be positive");
        }
        C::MultivariateBetaDistribution => {
            let alpha = entries(d.arg(0));
            value_check(
                &[Some(alpha.len() >= 2)],
                "At least two categories should be passed.",
            );
            for a in &alpha {
                // (a_k > 0) != False
                value_check(
                    &[Some(ops::gt(a, &int(0)) != s::false_())],
                    "Each concentration parameter should be positive.",
                );
            }
        }
        C::MultivariateEwensDistribution => {
            value_check(
                &[positive(&p("n"))],
                "sample size should be positive integer.",
            );
            value_check(
                &[p("theta").is_positive()],
                "mutation rate should be positive.",
            );
        }
        C::GeneralizedMultivariateLogGammaDistribution => {
            value_check(&in_unit(&p("delta")), "delta must be in range [0, 1].");
            value_check(&[positive(&p("v"))], "v must be positive");
            let l = entries(&p("lamda"));
            for lk in &l {
                value_check(&[positive(lk)], "lamda must be a positive vector.");
            }
            for muk in entries(&p("mu")) {
                value_check(&[positive(&muk)], "mu must be a positive vector.");
            }
            value_check(
                &[Some(l.len() > 1)],
                "the distribution should have at least two random variables.",
            );
        }
        C::MultinomialDistribution => {
            value_check(
                &[positive(&p("n"))],
                "number of trials must be a positive integer",
            );
            let probs = entries(&p("p"));
            for p_k in &probs {
                value_check(&in_unit(p_k), "probability must be in range [0, 1]");
            }
            value_check(
                &[fuzzy(&equality(&sum_of(&probs), &int(1)))],
                "probabilities must sum to 1",
            );
        }
        C::NegativeMultinomialDistribution => {
            value_check(
                &[positive(&p("k0"))],
                "number of failures must be a positive integer",
            );
            let probs = entries(&p("p"));
            for p_k in &probs {
                value_check(&in_unit(p_k), "probability must be in range [0, 1].");
            }
            value_check(
                &[fuzzy(&ops::le(&sum_of(&probs), &int(1)))],
                "success probabilities must not be greater than 1.",
            );
        }
        _ => raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'check'", d.class_name()),
        ),
    }
}

/// `dist.set`.
pub(crate) fn set(d: &Expr) -> Expr {
    let p = |name: &str| param(d, name);
    let count = |name: &str| int(entries(&p(name)).len() as i64);
    match d.cls() {
        C::JointDistributionHandmade => match d.args().get(1) {
            Some(set) => set.clone(),
            None => raise(ErrorKind::IndexError, "tuple index out of range"),
        },
        C::MultivariateNormalDistribution
        | C::MultivariateLaplaceDistribution
        | C::MultivariateTDistribution => set_power(&sets::reals(), &mx::shape(d.arg(0)).0),
        C::NormalGammaDistribution => sets::product_set(vec![
            sets::reals(),
            sets::interval_with(&s::zero(), &s::infinity(), false, false),
        ]),
        C::MultivariateBetaDistribution => {
            let unit = sets::interval_with(&s::zero(), &s::one(), false, false);
            set_power(&unit, &count("alpha"))
        }
        C::MultivariateEwensDistribution => ewens_set(&p("n")),
        C::GeneralizedMultivariateLogGammaDistribution => {
            set_power(&sets::reals(), &count("lamda"))
        }
        C::MultinomialDistribution => {
            let upto = sets::interval_with(&s::zero(), &p("n"), false, false);
            set_power(
                &sets::intersection(vec![sets::naturals0(), upto]),
                &count("p"),
            )
        }
        C::NegativeMultinomialDistribution => {
            set_power(&sets::range::new(&[s::zero(), s::infinity()]), &count("p"))
        }
        _ => raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'set'", d.class_name()),
        ),
    }
}

/// `MultivariateEwensDistribution.set`.
fn ewens_set(n: &Expr) -> Expr {
    let Some(size) = n.as_int() else {
        let i = symbol_with("i", &[(Fact::Integer, true), (Fact::Positive, true)]);
        let upto = sets::interval_with(&s::zero(), &ops::floordiv(n, &i), false, false);
        let set = sets::intersection(vec![sets::naturals0(), upto]);
        return product(
            &set,
            &[Limit::Seq(vec![Some(i), Some(s::one()), Some(n.clone())])],
        );
    };
    let size = size
        .as_i64()
        .unwrap_or_else(|| not_ported("a sample of that size"));
    let upto = |k: i64| sets::range::new(&[int(0), int(k + 1)]);
    // prod_set *= Range(...), then flatten()
    let mut set = upto(size);
    for i in 2..=size {
        set = sets::product_set(vec![set, upto(size / i)]);
    }
    if !set.is_cls(C::ProductSet) {
        raise(
            ErrorKind::AttributeError,
            "'Range' object has no attribute 'flatten'",
        );
    }
    sets::product_flatten(&set)
}

fn wrong_arguments(d: &Expr) -> ! {
    type_error(format!(
        "{}.pdf() takes another number of arguments",
        d.class_name()
    ))
}

/// `Mul.fromiter(f(a, b) for a, b in zip(...))`.
fn product_of<'a>(a: &'a [Expr], b: &'a [Expr], f: impl Fn(&Expr, &Expr) -> Expr + 'a) -> Expr {
    mul_from(a.iter().zip(b).map(|(a, b)| f(a, b)).collect())
}

/// `dist.pdf(*args)`.
pub(crate) fn pdf(d: &Expr, args: &[Expr]) -> Expr {
    let p = |name: &str| param(d, name);
    match d.cls() {
        C::MultivariateNormalDistribution => normal_pdf(d, args),
        C::MultivariateLaplaceDistribution => laplace_pdf(d, args),
        C::MultivariateTDistribution => student_pdf(d, args),
        C::NormalGammaDistribution => {
            let [x, tau] = args else { wrong_arguments(d) };
            let (mu, lamda, alpha, beta) = (p("mu"), p("lamda"), p("alpha"), p("beta"));
            // beta**alpha*sqrt(lamda)/(gamma(alpha)*sqrt(2*pi))
            //     *tau**(alpha - S.Half)*exp(-1*beta*tau)
            //     *exp(-1*(lamda*tau*(x - mu)**2)/S(2))
            let num = ops::mul(&ops::pow(&beta, &alpha), &sqrt(&lamda));
            let den = ops::mul(&gamma(&alpha), &sqrt(&ops::mul(&int(2), &s::pi())));
            let e = ops::div(&num, &den);
            let e = ops::mul(&e, &ops::pow(tau, &ops::sub(&alpha, &s::half())));
            let minus = |x: &Expr| ops::reflected::mul(&int(-1), x);
            let e = ops::mul(&e, &exp(&ops::mul(&minus(&beta), tau)));
            let square = ops::pow(&ops::sub(x, &mu), &int(2));
            let q = ops::mul(&ops::mul(&lamda, tau), &square);
            ops::mul(&e, &exp(&ops::div(&minus(&q), &int(2))))
        }
        C::MultivariateBetaDistribution => {
            let alpha = entries(d.arg(0));
            let b = ops::div(
                &mul_from(alpha.iter().map(gamma).collect()),
                &gamma(&add_from(alpha.clone())),
            );
            let num = product_of(&alpha, args, |a_k, sym| {
                ops::pow(sym, &ops::sub(a_k, &int(1)))
            });
            ops::div(&num, &b)
        }
        C::MultivariateEwensDistribution => ewens_pdf(&p("n"), &p("theta"), args),
        C::GeneralizedMultivariateLogGammaDistribution => log_gamma_pdf(d, args),
        C::MultinomialDistribution => {
            let (n, probs) = (p("n"), entries(&p("p")));
            let term_1 = ops::div(
                &factorial(&n),
                &mul_from(args.iter().map(factorial).collect()),
            );
            let term_2 = product_of(&probs, args, ops::pow);
            let cond = equality(&sum_of(args), &n);
            piecewise(vec![
                (ops::mul(&term_1, &term_2), cond),
                (s::zero(), s::true_()),
            ])
        }
        C::NegativeMultinomialDistribution => {
            let (k0, probs) = (p("k0"), entries(&p("p")));
            let num = ops::mul(
                &gamma(&ops::add(&k0, &sum_of(args))),
                &ops::pow(&ops::sub(&int(1), &sum_of(&probs)), &k0),
            );
            let term_1 = ops::div(&num, &gamma(&k0));
            let term_2 = product_of(&probs, args, |pi, ki| {
                ops::div(&ops::pow(pi, ki), &factorial(ki))
            });
            ops::mul(&term_1, &term_2)
        }
        _ => not_ported(format!("{}.pdf", d.class_name())),
    }
}

/// `ImmutableMatrix(args)` of the components: a column.
fn column(args: &[Expr]) -> Expr {
    if args.iter().any(mx::is_matrix) {
        not_ported("ImmutableMatrix of matrices");
    }
    mx::dense(args.len(), 1, args.to_vec())
}

fn first_entry(m: &Expr) -> Expr {
    mx::item(m, &int(0), &int(0))
}

/// `MultivariateNormalDistribution.pdf(*args)`.
fn normal_pdf(d: &Expr, args: &[Expr]) -> Expr {
    let (mu, sigma) = (d.arg(0), d.arg(1));
    let k = mx::shape(mu).0;
    let args = match args {
        [m] if mx::is_matrix(m) => m.clone(),
        _ => column(args),
    };
    let x = mx::sub(&args, mu);
    let two_pi = ops::mul(&int(2), &s::pi());
    let scale = ops::div(
        &s::one(),
        &sqrt(&ops::mul(&ops::pow(&two_pi, &k), &mx::det(sigma))),
    );
    // Rational(-1, 2)*x.transpose()*(sigma.inv()*x)
    let half = Expr::rational(-1, 2);
    let q = mx::mul(
        &mx::mul(&half, &mx::transpose(&x)),
        &mx::mul(&mx::inv(sigma), &x),
    );
    mx::element(&mx::mul(&scale, &mx::exp(&q)), &int(0), &int(0))
}

/// `MultivariateLaplaceDistribution.pdf(*args)`.
fn laplace_pdf(d: &Expr, args: &[Expr]) -> Expr {
    let (mu, sigma) = (d.arg(0), d.arg(1));
    let mu_t = mx::transpose(mu);
    let k = mx::shape(mu).0;
    let sigma_inv = mx::inv(sigma);
    let args = column(args);
    let args_t = mx::transpose(&args);
    let quad = |a: &Expr, b: &Expr| first_entry(&mx::mul(&mx::mul(a, &sigma_inv), b));
    let x = quad(&mu_t, mu);
    let y = quad(&args_t, &args);
    let half_k = ops::div(&k, &int(2));
    let v = ops::sub(&int(1), &half_k);
    let two_x = ops::add(&int(2), &x);
    // 2*(y/(2 + x))**(v/2)*besselk(v, sqrt((2 + x)*y))*exp(...)/(...)
    let e = ops::mul(
        &int(2),
        &ops::pow(&ops::div(&y, &two_x), &ops::div(&v, &int(2))),
    );
    let e = ops::mul(&e, &mx::besselk(&v, &sqrt(&ops::mul(&two_x, &y))));
    let e = ops::mul(&e, &exp(&quad(&args_t, mu)));
    let two_pi = ops::mul(&int(2), &s::pi());
    let den = ops::mul(&ops::pow(&two_pi, &half_k), &sqrt(&mx::det(sigma)));
    ops::div(&e, &den)
}

/// `MultivariateTDistribution.pdf(*args)`.
fn student_pdf(d: &Expr, args: &[Expr]) -> Expr {
    let (mu, sigma, v) = (d.arg(0), d.arg(1), d.arg(2));
    let k = mx::shape(mu).0;
    let sigma_inv = mx::inv(sigma);
    let x = mx::sub(&column(args), mu);
    let half = |e: &Expr| ops::div(e, &int(2));
    // gamma((k + v)/2)/(gamma(v/2)*(v*pi)**(k/2)*sqrt(det(sigma)))
    //     *(1 + 1/v*(x.transpose()*sigma_inv*x)[0])**((-v - k)/2)
    let den = ops::mul(
        &gamma(&half(v)),
        &ops::pow(&ops::mul(v, &s::pi()), &half(&k)),
    );
    let den = ops::mul(&den, &sqrt(&mx::det(sigma)));
    let scale = ops::div(&gamma(&half(&ops::add(&k, v))), &den);
    let q = first_entry(&mx::mul(&mx::mul(&mx::transpose(&x), &sigma_inv), &x));
    let base = ops::add(&int(1), &ops::mul(&ops::div(&int(1), v), &q));
    let power = half(&ops::sub(&ops::neg(v), &k));
    ops::mul(&scale, &ops::pow(&base, &power))
}

/// `MultivariateEwensDistribution.pdf(*syms)`.
fn ewens_pdf(n: &Expr, theta: &Expr, syms: &[Expr]) -> Expr {
    let Some(first) = syms.first() else {
        raise(ErrorKind::IndexError, "tuple index out of range")
    };
    let rf = functions::call(C::RisingFactorial, vec![theta.clone(), n.clone()]);
    // theta**x/((j + 1)**x*factorial(x))
    let term = |j1: &Expr, x: &Expr| {
        ops::div(
            &ops::pow(theta, x),
            &ops::mul(&ops::pow(j1, x), &factorial(x)),
        )
    };
    let answer = |term_2: &Expr, cond: Expr| {
        let term_1 = ops::div(&factorial(n), &rf);
        piecewise(vec![
            (ops::mul(&term_1, term_2), cond),
            (s::zero(), s::true_()),
        ])
    };
    if let Some(size) = n.as_int() {
        let size = size
            .as_i64()
            .and_then(|i| usize::try_from(i).ok())
            .unwrap_or_else(|| not_ported("a sample of that size"));
        let Some(syms) = syms.get(..size) else {
            raise(ErrorKind::IndexError, "tuple index out of range")
        };
        let each = |f: &dyn Fn(&Expr, &Expr) -> Expr| -> Vec<Expr> {
            syms.iter()
                .enumerate()
                .map(|(j, x)| f(&int(j as i64 + 1), x))
                .collect()
        };
        let term_2 = mul_from(each(&term));
        let total = sum_of(&each(&|k1, x| ops::mul(k1, x)));
        return answer(&term_2, equality(&total, n));
    }
    if !first.is_cls(C::IndexedBase) {
        raise(
            ErrorKind::ValueError,
            "Please use IndexedBase object for syms as the dimension is symbolic",
        );
    }
    let index = |name: &str| symbol_with(name, &[(Fact::Positive, true), (Fact::Integer, true)]);
    let (j, k) = (index("j"), index("k"));
    let end = ops::sub(n, &int(1));
    let limits = |i: &Expr| {
        [Limit::Seq(vec![
            Some(i.clone()),
            Some(s::zero()),
            Some(end.clone()),
        ])]
    };
    let at = |i: &Expr| indexed(first, i);
    let term_2 = product(&term(&ops::add(&j, &int(1)), &at(&j)), &limits(&j));
    let total = sum(&ops::mul(&ops::add(&k, &int(1)), &at(&k)), &limits(&k));
    answer(&term_2, equality(&total, n))
}

/// `GeneralizedMultivariateLogGammaDistribution.pdf(*y)`.
fn log_gamma_pdf(d: &Expr, y: &[Expr]) -> Expr {
    let p = |name: &str| param(d, name);
    let (delta, v) = (p("delta"), p("v"));
    let (l, mu) = (entries(&p("lamda")), entries(&p("mu")));
    let n = symbol_with("n", &[(Fact::Negative, false), (Fact::Integer, true)]);
    let k = l.len() as i64;
    let v_n = ops::add(&v, &n);
    let den = ops::mul(&ops::pow(&gamma(&v_n), &int(k - 1)), &gamma(&v));
    let den = ops::mul(&den, &gamma(&ops::add(&n, &int(1))));
    let sterm1 = ops::div(&ops::pow(&ops::sub(&int(1), &delta), &n), &den);
    let sterm2 = product_of(&mu, &l, |mui, li| {
        ops::mul(mui, &ops::pow(li, &ops::sub(&ops::neg(&v), &n)))
    });
    let term1 = ops::mul(&sterm1, &sterm2);
    let mu_y: Vec<Expr> = mu.iter().zip(y).map(|(m, y)| ops::mul(m, y)).collect();
    let sterm3 = ops::mul(&v_n, &sum_of(&mu_y));
    let exps: Vec<Expr> = mu_y
        .iter()
        .zip(&l)
        .map(|(my, li)| ops::div(&exp(my), li))
        .collect();
    let term2 = exp(&ops::sub(&sterm3, &sum_of(&exps)));
    let total = sum(
        &ops::mul(&term1, &term2),
        &[Limit::Seq(vec![
            Some(n),
            Some(s::zero()),
            Some(s::infinity()),
        ])],
    );
    ops::mul(&ops::pow(&delta, &v), &total)
}

// ---------------------------------------------------------------------------
// marginal distributions

/// Whether `x` is a random variable with a NormalGammaDistribution.
pub(crate) fn is_normal_gamma(x: &Expr) -> bool {
    rv::is_random_symbol(x)
        && rv::distribution(rv::pspace_of(x)).is_some_and(|d| d.is_cls(C::NormalGammaDistribution))
}

/// `marginal_distribution(rv, *indices)`.
pub(crate) fn marginal_distribution(x: &Expr, indices: &[Expr]) -> Expr {
    let indices: Vec<Expr> = indices
        .iter()
        .map(|i| {
            if i.is_cls(C::Indexed) {
                i.arg(1).clone()
            } else {
                i.clone()
            }
        })
        .collect();
    if indices.is_empty() {
        raise(
            ErrorKind::ValueError,
            "At least one component for marginal density is needed.",
        );
    }
    let ps = rv::pspace_of(x);
    let dist = rv::distribution(ps)
        .unwrap_or_else(|| raise(ErrorKind::AttributeError, "no attribute 'distribution'"));
    match dist.cls() {
        C::MultivariateNormalDistribution => normal_marginal(&dist, &indices, x.arg(0)),
        C::NormalGammaDistribution => normal_gamma_marginal(&dist, &indices, x.arg(0)),
        _ if ps.is_cls(C::JointPSpace) => joint::marginal_distribution(ps, &indices),
        _ => raise(
            ErrorKind::AttributeError,
            "no attribute 'marginal_distribution'",
        ),
    }
}

/// `MultivariateNormalDistribution._marginal_distribution(indices, sym)`.
fn normal_marginal(d: &Expr, indices: &[Expr], sym: &Expr) -> Expr {
    let (mu, sigma) = (d.arg(0), d.arg(1));
    if !mx::is_explicit(mu) || !mx::is_explicit(sigma) {
        // (a MatrixSymbol has no row_del)
        not_ported("the marginal distribution for a symbolic mean or covariance");
    }
    let syms: Vec<Expr> = indices.iter().map(|i| indexed(sym, i)).collect();
    let mean = mx::tolist(mu);
    let cov = mx::tolist(sigma);
    // Row i is deleted from what earlier deletions left (SymPy's own way)
    let mut rows: Vec<usize> = (0..mean.len()).collect();
    for i in 0..mean.len() {
        if indices.contains(&int(i as i64)) {
            continue;
        }
        if rsympy_num::fixes::on() {
            rows.retain(|row| *row != i);
            continue;
        }
        if i >= rows.len() {
            raise(ErrorKind::IndexError, "Index out of range");
        }
        rows.remove(i);
    }
    let size = rows.len();
    let mean = mx::dense(size, 1, rows.iter().map(|&i| mean[i][0].clone()).collect());
    let cov = mx::dense(
        size,
        size,
        rows.iter()
            .flat_map(|&i| rows.iter().map(move |&j| (i, j)))
            .map(|(i, j)| cov[i][j].clone())
            .collect(),
    );
    let column = mx::dense(syms.len(), 1, syms.clone());
    let two_pi = ops::mul(&int(2), &s::pi());
    let scale = ops::div(
        &s::one(),
        &sqrt(&ops::mul(
            &ops::pow(&two_pi, &int(size as i64)),
            &mx::det(&cov),
        )),
    );
    let x = mx::sub(&mean, &column);
    let half = Expr::rational(-1, 2);
    let q = mx::mul(
        &mx::mul(&half, &mx::transpose(&x)),
        &mx::mul(&mx::inv(&cov), &x),
    );
    let m = mx::mul(&scale, &mx::exp(&q));
    lambda::lambda(&tuple(syms), &first_entry(&m))
}

/// `NormalGammaDistribution._marginal_distribution(indices, *sym)`.
fn normal_gamma_marginal(d: &Expr, indices: &[Expr], sym: &Expr) -> Expr {
    if indices.len() == 2 {
        // self.pdf(*sym) with one symbol
        wrong_arguments(d);
    }
    let p = |name: &str| param(d, name);
    let (mu, lamda, alpha, beta) = (p("mu"), p("lamda"), p("alpha"), p("beta"));
    let half = |e: &Expr| ops::div(e, &int(2));
    let body = if indices[0] == s::zero() {
        // For marginal over `x`, return non-standardized Student-T's
        // distribution
        let v = ops::sub(&alpha, &s::half());
        let sigma = ops::div(&beta, &ops::mul(&lamda, &alpha));
        let den = ops::mul(&gamma(&half(&v)), &sqrt(&ops::mul(&s::pi(), &v)));
        let scale = ops::div(
            &gamma(&half(&ops::add(&v, &int(1)))),
            &ops::mul(&den, &sigma),
        );
        let square = ops::pow(&ops::div(&ops::sub(sym, &mu), &sigma), &int(2));
        let base = ops::add(&int(1), &ops::mul(&ops::div(&int(1), &v), &square));
        let power = half(&ops::sub(&ops::neg(&v), &int(1)));
        ops::mul(&scale, &ops::pow(&base, &power))
    } else {
        // For marginal over `tau`, return Gamma distribution as per
        // construction
        let dist = crate::construct::raw(C::GammaDistribution, vec![alpha, beta]);
        rv::call_distribution(&dist, std::slice::from_ref(sym))
    };
    lambda::lambda(&tuple(vec![sym.clone()]), &body)
}

// ---------------------------------------------------------------------------
// the functions that make random variables

/// `JointRV(symbol, pdf)`.
pub(crate) fn joint_rv(sym: &Obj, pdf: &Expr) -> Expr {
    let sym = sympify_expr(sym);
    let base = crate::construct::raw(C::IndexedBase, vec![sym.clone()]);
    let mut syms: Vec<Expr> = pdf
        .free_symbols()
        .into_iter()
        .filter(|i| i.is_cls(C::Indexed) && *i.arg(0) == base)
        .collect();
    crate::compare::py_sort_by(&mut syms, |a, b| ops::lt(a.arg(1), b.arg(1)).truthy());
    let set = set_power(&sets::reals(), &int(syms.len() as i64));
    let pdf = lambda::lambda(&tuple(syms), pdf);
    let dist = joint::joint_distribution(C::JointDistributionHandmade, vec![pdf.clone(), set]);
    let jrv = rv::value(&joint::joint_pspace(&sym, &dist));
    if rv::random_symbols(&pdf).is_empty() {
        return jrv;
    }
    let dist = joint::marginal(&dist, vec![jrv]);
    rv::value(&joint::joint_pspace(&sym, &dist))
}

/// `[p1, p2, ...]`, the vector parameter given as one list or as the
/// arguments.
pub(crate) fn vector_parameter(p: &[Obj]) -> Obj {
    match p.first() {
        None => raise(ErrorKind::IndexError, "tuple index out of range"),
        Some(l @ Obj::List(_)) => l.clone(),
        Some(_) => Obj::list(p.to_vec()),
    }
}

/// `GeneralizedMultivariateLogGammaOmega(syms, omega, v, lamda, mu)`.
pub(crate) fn log_gamma_omega(sym: &Expr, omega: &Obj, v: &Obj, lamda: &Obj, mu: &Obj) -> Expr {
    let m = mx::immutable(omega)
        .unwrap_or_else(|| raise(ErrorKind::AttributeError, "no attribute 'is_square'"));
    let (rows, cols) = mx::shape(&m);
    // isinstance(omega, Matrix): only a mutable one
    let mutable = !matches!(omega, Obj::Expr(_));
    value_check(
        &[Some(rows == cols), Some(mutable)],
        "omega must be a square matrix",
    );
    let entries = mx::tolist(&m);
    // omega.values(): the entries that are not zero
    for val in entries.iter().flatten().filter(|e| **e != s::zero()) {
        value_check(
            &in_unit(val),
            "all values in matrix must be between 0 and 1(both inclusive).",
        );
    }
    let diagonal = entries.iter().enumerate().map(|(i, row)| {
        if row[i] == s::one() {
            Some(true)
        } else if row[i].is_number() && row[i].is_Rational() {
            Some(false)
        } else {
            not_ported("Matrix.equals")
        }
    });
    let diagonal: Vec<Option<bool>> = diagonal.collect();
    value_check(&diagonal, "all the elements of diagonal should be 1.");
    let len = |o: &Obj| match o {
        Obj::List(l) => l.borrow().len(),
        Obj::Tuple(t) => t.len(),
        _ => not_ported("a vector parameter that is no list"),
    };
    let (n, l, m_) = (entries.len(), len(lamda), len(mu));
    value_check(
        &[Some(n == l), Some(l == m_)],
        "lamda, mu should be of same length and omega should  be of shape (length of lamda, \
         length of mu)",
    );
    value_check(
        &[Some(l > 1)],
        "the distribution should have at least two random variables.",
    );
    let det = mx::det(&m);
    if !det.is_Rational() {
        not_ported("Rational() of a determinant that is not rational");
    }
    let delta = ops::pow(&det, &Expr::rational(1, l as i64 - 1));
    let args = [Obj::Expr(delta), v.clone(), lamda.clone(), mu.clone()];
    joint::multivariate_rv(C::GeneralizedMultivariateLogGammaDistribution, sym, &args)
}
