//! `sympy.solvers.recurr`: linear recurrences with polynomial or rational
//! coefficients.

use rsympy_core::add::add;
use rsympy_core::basic::{Pattern, SubsArgs, has, subs};
use rsympy_core::compare::sorted_default;
use rsympy_core::error::{ErrorKind, catch_kind, not_ported, raise};
use rsympy_core::expr::Expr;
use rsympy_core::functions::Hints;
use rsympy_core::functions::factorials::{binomial, ff};
use rsympy_core::logic::boolalg::eq_py_bool;
use rsympy_core::mul::mul;
use rsympy_core::numbers::py_eq;
use rsympy_core::parsing::Obj;
use rsympy_core::parsing::dispatch::iterate;
use rsympy_core::parsing::eval::{Args, sympify_expr, type_error, type_name};
use rsympy_core::py::PyDict;
use rsympy_core::relational::{lhs, rhs};
use rsympy_core::rounding::expr_int;
use rsympy_core::simptools::collect;
use rsympy_core::symbol::{dummy, symbol, wild, wild_with};
use rsympy_core::{ClassId as C, Fact, ops, s};

use crate::need_systems::{self as need, Poly};
use crate::table::Matrix;

/// A solution, and the arbitrary constants in it (`symbols=True`).
pub type Solution = (Expr, Vec<Expr>);

fn expand(e: &Expr) -> Expr {
    e.expand(true, &Hints::default())
}

fn one<T>(e: &T) -> &[T] {
    std::slice::from_ref(e)
}

fn int(i: i64) -> Expr {
    Expr::integer(i)
}

/// `n + i` for a Python int `i`
fn shifted(n: &Expr, i: i64) -> Expr {
    ops::add(n, &int(i))
}

fn is_zero(e: &Expr) -> bool {
    py_eq(e, &s::zero())
}

/// `int(e)` where the result indexes or counts something.
fn small_int(e: &Expr) -> i64 {
    expr_int(e)
        .as_i64()
        .filter(|i| i.unsigned_abs() < 1 << 31)
        .unwrap_or_else(|| not_ported("a recurrence with an offset or degree of this size"))
}

/// `max(v)` of numbers.
fn max(v: &[Expr]) -> Expr {
    let mut it = v.iter();
    let mut best = it.next().expect("not empty");
    for e in it {
        if ops::gt(e, best).truthy() {
            best = e;
        }
    }
    best.clone()
}

/// `rsolve_poly(coeffs, f, n, shift, symbols=True)`; without `symbols` SymPy
/// returns the solution alone.
pub fn rsolve_poly(coeffs: &[Expr], f: &Expr, n: &Expr, shift: i64) -> Option<Solution> {
    if f.is_polynomial(one(n)) != Some(true) {
        return None;
    }

    let homogeneous = f.is_zero() == Some(true);

    let r = coeffs.len() as i64 - 1;
    let count = coeffs.len();

    let coeffs: Vec<Poly> = coeffs.iter().map(|c| Poly::new(c, one(n))).collect();

    // the leading term of each poly; None is -oo, the degree of 0
    let mut polys = vec![Poly::new(&s::zero(), one(n)); count];
    let mut terms: Vec<(Expr, Option<i64>)> = vec![(s::zero(), None); count];

    for i in 0..count {
        for (j, coeff) in coeffs.iter().enumerate().skip(i) {
            let b = Poly::as_poly(&binomial(&int(j as i64), &int(i as i64)), n)
                .expect("a number is a polynomial");
            polys[i] = polys[i].add(&coeff.mul(&b));
        }

        if !polys[i].is_zero() {
            let (exp, coeff) = polys[i].LT();
            terms[i] = (coeff, Some(exp[0]));
        }
    }

    let Some(first) = terms.first() else {
        raise(ErrorKind::IndexError, "list index out of range");
    };
    let mut d = first.1;
    let mut b = first.1;
    for (i, (_, exp)) in terms.iter().enumerate().skip(1) {
        d = d.max(*exp);
        b = b.max(exp.map(|e| e - i as i64));
    }

    let (Some(d), Some(b)) = (d, b) else {
        // int(S.NegativeInfinity)
        type_error("Cannot convert -oo to int");
    };

    let x = dummy(Some("x"), &[]);

    let mut degree_poly = s::zero();

    for (i, (coeff, exp)) in terms.iter().enumerate() {
        if exp.map(|e| e - i as i64) == Some(b) {
            degree_poly = ops::add(&degree_poly, &ops::mul(coeff, &ff(&x, &int(i as i64))));
        }
    }

    let nni_roots = need::nonnegative_integer_roots(&degree_poly, one(&x));

    let mut n_: Vec<i64> = Vec::new();
    if !nni_roots.is_empty() {
        n_.push(small_int(&max(&nni_roots)));
    }
    if !homogeneous {
        let f = Poly::as_poly(f, n).expect("f is a polynomial");
        if let Some(degree) = f.degree() {
            n_.push(degree - b);
        }
    }
    n_.push(-b - 1);

    let n_ = n_.into_iter().max().expect("not empty");

    if n_ < 0 {
        return homogeneous.then(|| (s::zero(), vec![]));
    }

    let constant = |i: i64| symbol(&format!("C{}", i + shift));
    let all: Vec<Expr>; // _C
    let mut c: Vec<Expr>; // C
    let mut result;
    if n_ <= r {
        all = (0..=n_).map(constant).collect();
        let mut y = s::zero();
        let mut e = s::zero();

        for i in 0..=n_ {
            y = ops::add(&y, &ops::mul(&all[i as usize], &ops::pow(n, &int(i))));
        }

        for (i, coeff) in coeffs.iter().enumerate() {
            let term = ops::mul(&coeff.as_expr(), &y.subs(n, &shifted(n, i as i64)));
            e = ops::add(&e, &term);
        }

        // (None: TBD)
        let solutions = need::solve_undetermined_coeffs(&ops::sub(&e, f), &all, one(n))?;

        c = all
            .iter()
            .filter(|c| !solutions.contains_key(*c))
            .cloned()
            .collect();
        let pairs = solutions.into_iter().collect();
        result = subs(&y, SubsArgs::Unordered(pairs), false);
    } else {
        let a_ = r; // A
        let u = n_ + a_ + b + 1; // U

        let nni_roots = need::nonnegative_integer_roots(&polys[count - 1].0, &[]);

        let a = if !nni_roots.is_empty() {
            shifted(&max(&nni_roots), 1)
        } else {
            s::zero()
        };

        let delta = |p: &Expr, k: i64| -> Expr {
            let mut b = s::one();
            let mut d = p.subs(n, &shifted(&a, k));

            for i in 1..=k {
                b = ops::mul(&b, &Expr::rational(i - k - 1, i));
                let at = ops::sub(&shifted(&a, k), &int(i));
                d = ops::add(&d, &ops::mul(&b, &p.subs(n, &at)));
            }

            d
        };

        // alpha[i] is at i + A
        let mut alpha: Vec<Expr> = Vec::new();

        for i in -a_..=d {
            let mut i_ = vec![s::one()]; // I

            for k in 1..=d {
                let last = &i_[k as usize - 1];
                let factor = shifted(&ops::sub(&shifted(&x, i), &int(k)), 1);
                i_.push(ops::div(&ops::mul(last, &factor), &int(k)));
            }

            let mut sum = s::zero();

            for j in 0..=a_ {
                for k in 0..=d {
                    let b = binomial(&int(k), &int(i + j));
                    let d = delta(&polys[j as usize].as_expr(), k);

                    let term = ops::mul(&ops::mul(&i_[k as usize], &b), &d);
                    sum = ops::add(&sum, &term);
                }
            }
            alpha.push(sum);
        }
        let alpha = |i: i64, at: i64| -> Expr {
            match usize::try_from(i + a_).ok().and_then(|i| alpha.get(i)) {
                Some(e) => e.subs(&x, &int(at)),
                None => raise(ErrorKind::KeyError, i.to_string()),
            }
        };

        let (width, height) = (a_ as usize, u.max(0) as usize);
        let mut v_ = Matrix::from_fn(height, width, |i, j| int(i64::from(i == j)));
        let mut g_ = vec![s::zero(); height]; // G, all 0 when homogeneous

        for i in a_..u {
            let mut v = vec![s::zero(); width];
            let mut g = s::zero();

            for k in 1..=a_ + b {
                if i - k < 0 {
                    break;
                }

                let b = alpha(k - a_, i - k);
                let row = (i - k) as usize;

                for (j, vj) in v.iter_mut().enumerate() {
                    *vj = ops::add(vj, &ops::mul(&b, v_.get(row, j)));
                }

                if !homogeneous {
                    g = ops::add(&g, &ops::mul(&b, &g_[row]));
                }
            }

            let denom = alpha(-a_, i);
            let row = i as usize;

            for (j, vj) in v.iter().enumerate() {
                v_.set(row, j, ops::div(&ops::neg(vj), &denom));
            }

            if !homogeneous {
                g_[row] = ops::div(&ops::sub(&delta(f, i - a_), &g), &denom);
            }
        }

        let mut p = vec![s::one(); height];

        for i in 1..height {
            let factor = shifted(&ops::sub(&ops::sub(n, &a), &int(i as i64)), 1);
            let next = ops::div(&ops::mul(&p[i - 1], &factor), &int(i as i64));
            p[i] = expand(&next);
        }

        let sum = |v: &mut dyn Iterator<Item = &Expr>| {
            add(v.zip(&p).map(|(v, p)| expand(&ops::mul(v, p))).collect())
        };
        let q: Vec<Expr> = (0..width)
            .map(|i| sum(&mut (0..height).map(|j| v_.get(j, i))))
            .collect();

        let h = (!homogeneous).then(|| sum(&mut g_.iter()));

        all = (0..a_).map(constant).collect();

        let equations: Vec<Expr> = (n_ + 1..u)
            .map(|i| {
                let g = add(all
                    .iter()
                    .zip(&q)
                    .map(|(c, q)| ops::mul(c, &delta(q, i)))
                    .collect());
                match &h {
                    None => g,
                    Some(h) => ops::add(&g, &delta(h, i)),
                }
            })
            .collect();

        let solutions = if !equations.is_empty() {
            let solutions = need::solve_linear_equations(&equations, &all);

            if solutions.is_empty() {
                return homogeneous.then(|| (s::zero(), vec![]));
            }
            solutions
        } else {
            PyDict::new()
        };

        result = h.unwrap_or_else(s::zero);

        c = Vec::new();
        for (c_, q) in all.iter().zip(&q) {
            let term = match solutions.get(c_) {
                Some(v) => ops::mul(v, q),
                None => {
                    c.push(c_.clone());
                    ops::mul(c_, q)
                }
            };

            result = ops::add(&result, &expand(&term));
        }
    }

    if c != all {
        // renumber so they are contiguous
        let rule: PyDict<Expr, Expr> = c.iter().cloned().zip(all.iter().cloned()).collect();
        result = result.xreplace(&rule);
        c = all[..c.len()].to_vec();
    }

    Some((result, c))
}

/// `rsolve_ratio(coeffs, f, n, symbols=True)`
pub fn rsolve_ratio(coeffs: &[Expr], f: &Expr, n: &Expr) -> Option<Solution> {
    if f.is_polynomial(one(n)) != Some(true) {
        return None;
    }

    let count = coeffs.len();
    let (Some(first), Some(last)) = (coeffs.first(), coeffs.last()) else {
        raise(ErrorKind::IndexError, "list index out of range");
    };
    let r = count as i64 - 1;

    let mut b = first.clone();
    let mut a = expand(&last.subs(n, &ops::sub(n, &int(r))));

    let h = dummy(Some("h"), &[]);

    let mut res = need::resultant(&a, &b.subs(n, &ops::add(n, &h)), one(n));

    if res.is_polynomial(one(&h)) != Some(true) {
        let (p, q) = res.as_numer_denom();
        res = need::quo(&p, &q, one(&h));
    }

    let nni_roots = need::nonnegative_integer_roots(&res, one(&h));

    if nni_roots.is_empty() {
        return rsolve_poly(coeffs, f, n, 0);
    }
    let mut c = s::one();

    for i in (0..=small_int(&max(&nni_roots))).rev() {
        let d = need::gcd_gens(&a, &b.subs(n, &shifted(n, i)), one(n));

        a = need::quo(&a, &d, one(n));
        b = need::quo(&b, &d.subs(n, &ops::sub(n, &int(i))), one(n));

        let factors = (0..=i).map(|j| d.subs(n, &ops::sub(n, &int(j)))).collect();
        c = ops::mul(&c, &mul(factors));
    }

    let mut denoms: Vec<Expr> = (0..=r).map(|i| c.subs(n, &shifted(n, i))).collect();
    let mut numers = Vec::new();

    for (i, denom) in denoms.iter_mut().enumerate() {
        let g = need::gcd_gens(&coeffs[i], denom, one(n));

        numers.push(need::quo(&coeffs[i], &g, one(n)));
        *denom = need::quo(denom, &g, one(n));
    }

    for (i, numer) in numers.iter_mut().enumerate() {
        *numer = ops::mul(numer, &product_without(&denoms, i));
    }

    let (result, symbols) = rsolve_poly(&numers, &ops::mul(f, &mul(denoms)), n, 0)?;
    Some((need::simplify(&ops::div(&result, &c)), symbols))
}

/// `Mul(*(denoms[:i] + denoms[i + 1:]))`
fn product_without(denoms: &[Expr], i: usize) -> Expr {
    let others = denoms.iter().enumerate().filter(|(j, _)| *j != i);
    mul(others.map(|(_, d)| d.clone()).collect())
}

/// `self.is_hypergeometric(k)`
fn is_hypergeometric(e: &Expr, k: &Expr) -> bool {
    if e.has_cls(C::Piecewise) {
        return false; // None
    }
    need::hypersimp(e, k).is_some()
}

fn roots(f: &Expr, gen_: &Expr) -> Vec<Expr> {
    need::roots(f, one(gen_), &[]).keys().cloned().collect()
}

/// `rsolve_hyper(coeffs, f, n, symbols=True)`. (SymPy returns the symbols in
/// the order of a set; here they are in the order C0, C1, ...)
pub fn rsolve_hyper(coeffs: &[Expr], f: &Expr, n: &Expr) -> Option<Solution> {
    let count = coeffs.len();
    let r = count as i64 - 1;
    let mut kernel: Vec<Expr> = Vec::new();

    let mut result;
    if f.is_zero() != Some(true) {
        let mut inhomogeneous: Vec<Expr>;
        if f.is_Add() {
            let mut similar: PyDict<Expr, Expr> = PyDict::new();

            for g in expand(f).args() {
                if !is_hypergeometric(g, n) {
                    return None;
                }

                let known = similar
                    .keys()
                    .find(|h| need::hypersimilar(g, h, n) == Some(true))
                    .cloned();
                match known {
                    Some(h) => {
                        let sum = ops::add(similar.get(&h).expect("a key"), g);
                        similar.insert(h, sum);
                    }
                    None => {
                        similar.insert(g.clone(), s::zero());
                    }
                }
            }

            inhomogeneous = similar.iter().map(|(g, h)| ops::add(g, h)).collect();
        } else if is_hypergeometric(f, n) {
            inhomogeneous = vec![f.clone()];
        } else {
            return None;
        }

        result = None;
        for i in 0..inhomogeneous.len() {
            let g = inhomogeneous[i].clone();
            let mut coeff = s::one();
            let mut polys = coeffs.to_vec();
            let mut denoms = vec![s::one(); count];

            let ratio = need::hypersimp(&g, n);

            for j in 1..count {
                let Some(ratio) = &ratio else {
                    raise(
                        ErrorKind::AttributeError,
                        "'NoneType' object has no attribute 'subs'",
                    );
                };
                // s.subs(n, n + j - 1)
                let at = ops::sub(&shifted(n, j as i64), &s::one());
                coeff = ops::mul(&coeff, &ratio.subs(n, &at));

                let (p, q) = coeff.as_numer_denom();

                polys[j] = ops::mul(&polys[j], &p);
                denoms[j] = q;
            }

            for (j, p) in polys.iter_mut().enumerate() {
                *p = ops::mul(p, &product_without(&denoms, j));
            }

            // FIXME: The call to rsolve_ratio below should suffice (rsolve_poly
            // call can be removed) but the XFAIL test_rsolve_ratio_missed must
            // be fixed first.
            let all = mul(denoms);
            let r = match rsolve_ratio(&polys, &all, n) {
                Some((r, syms)) if !syms.is_empty() => {
                    // R.subs(zip(syms, [0]*len(syms)))
                    let pairs = syms.into_iter().map(|s_| (s_, s::zero())).collect();
                    Some(subs(&r, SubsArgs::Sequence(pairs), false))
                }
                Some((r, _)) => Some(r),
                None => rsolve_poly(&polys, &all, n, 0).map(|(r, _)| r),
            };

            let r = r.filter(Expr::truthy)?;
            inhomogeneous[i] = ops::mul(&inhomogeneous[i], &r);

            result = Some(need::simplify(&add(inhomogeneous.clone())));
        }
    } else {
        result = Some(s::zero());
    }
    // (None: the independent term expands to an atom; SymPy goes on until it
    // reads `result`)
    let mut result = result.unwrap_or_else(|| {
        raise(
            ErrorKind::UnboundLocalError,
            "cannot access local variable 'result'",
        )
    });

    let z_ = dummy(Some("Z"), &[]);

    let (Some(p), Some(q)) = (coeffs.first(), coeffs.last()) else {
        raise(ErrorKind::IndexError, "list index out of range");
    };
    let q = q.subs(n, &shifted(&ops::sub(n, &int(r)), 1));

    let p_factors = roots(p, n);
    let q_factors = roots(&q, n);

    let minus = |p: &Expr| ops::sub(n, p);
    // p + factors + q
    let mut factors: Vec<(Expr, Expr)> = p_factors.iter().map(|p| (minus(p), s::one())).collect();
    factors.push((s::one(), s::one()));

    for p in &p_factors {
        for q in &q_factors {
            if p.is_integer() == Some(true)
                && q.is_integer() == Some(true)
                && ops::le(p, q).truthy()
            {
                continue;
            }
            factors.push((minus(p), minus(q)));
        }
    }
    factors.extend(q_factors.iter().map(|q| (s::one(), minus(q))));

    for (a_, b_) in &factors {
        let mut polys: Vec<Poly> = Vec::new();
        let mut degrees = Vec::new();
        // D = A*B.subs(n, n + r - 1)
        let at = ops::sub(&shifted(n, r), &s::one());
        let d = ops::mul(a_, &b_.subs(n, &at));

        for (i, coeff) in coeffs.iter().enumerate() {
            let i = i as i64;
            let a = mul((0..i).map(|j| a_.subs(n, &shifted(n, j))).collect());
            let b = mul((i..r).map(|j| b_.subs(n, &shifted(n, j))).collect());

            let poly = need::quo(&ops::mul(&ops::mul(coeff, &a), &b), &d, one(n));
            let as_poly = Poly::as_poly(&poly, n);
            // (SymPy goes on with None until a method of it is called)
            let as_poly = as_poly.unwrap_or_else(|| {
                raise(
                    ErrorKind::AttributeError,
                    "'NoneType' object has no attribute 'degree'",
                )
            });

            if poly.is_zero() != Some(true) {
                degrees.push(as_poly.degree());
            }
            polys.push(as_poly);
        }

        let d = degrees.into_iter().max()?;
        let d = d.unwrap_or_else(|| type_error("the degree -oo as an index"));
        let mut poly = s::zero();

        for (i, p) in polys.iter().enumerate() {
            let coeff = p.nth(d);

            if !coeff.is_cls(C::Zero) {
                let term = ops::mul(&coeff, &ops::pow(&z_, &int(i as i64)));
                poly = ops::add(&poly, &term);
            }
        }

        for z in roots(&poly, &z_) {
            if z.is_zero() == Some(true) {
                continue;
            }

            let recurr_coeffs: Vec<Expr> = polys
                .iter()
                .enumerate()
                .map(|(i, p)| ops::mul(&p.as_expr(), &ops::pow(&z, &int(i as i64))))
                .collect();
            let weighted = || {
                add(recurr_coeffs
                    .iter()
                    .enumerate()
                    .skip(1)
                    .map(|(j, c)| ops::mul(c, &int(j as i64)))
                    .collect())
            };
            // (`len(symbols)`, the shift of the names, is always 0: SymPy
            // adds to that set after the loops only)
            let sol: Vec<Expr> = if d == 0 && !is_zero(&weighted()) {
                // faster inline check (than calling rsolve_poly) for a
                // constant solution to a constant coefficient recurrence.
                vec![symbol("C0")]
            } else {
                let Some((sol, syms)) = rsolve_poly(&recurr_coeffs, &s::zero(), n, 0) else {
                    type_error("cannot unpack non-iterable NoneType object");
                };
                let sol = collect(&sol, &syms, None, false);
                syms.iter().map(|s_| sol.coeff(s_, 1, false)).collect()
            };

            for c in sol {
                // z * A * C.subs(n, n + 1) / B / C
                let ratio = ops::mul(&ops::mul(&z, a_), &c.subs(n, &shifted(n, 1)));
                let ratio = need::simplify(&ops::div(&ops::div(&ratio, b_), &c));
                // If there is a nonnegative root in the denominator of the ratio,
                // this indicates that the term y(n_root) is zero, and one should
                // start the product with the term y(n_root + 1).
                let mut n0 = s::zero();
                for n_root in roots(&ratio.as_numer_denom().1, n) {
                    if n_root.has(&s::imaginary_unit()) {
                        return None;
                    }
                    let next = shifted(&n_root, 1);
                    if eq_py_bool(&ops::lt(&n0, &next), true) {
                        n0 = next;
                    }
                }
                let mut k = need::product(&ratio, n, &n0, &ops::sub(n, &s::one()));
                let special = [C::Factorial, C::FallingFactorial, C::RisingFactorial];
                if has(&k, &special.map(Pattern::Class)) {
                    k = need::simplify(&k);
                }

                kernel.push(k);
                if is_zero(&need::casoratian(&kernel, n, false)) {
                    kernel.pop();
                }
            }
        }
    }

    sorted_default(&mut kernel);

    let symbols: Vec<Expr> = (0..kernel.len())
        .map(|i| symbol(&format!("C{i}")))
        .collect();
    for (c, ker) in symbols.iter().zip(&kernel) {
        result = ops::add(&result, &ops::mul(c, ker));
    }

    Some((result, symbols))
}

/// A recurrence as `rsolve_hyper` takes it.
struct Recurrence {
    n: Expr,
    coeffs: Vec<Expr>,
    /// What does not depend on `y`; the equation is `L y + i_part = 0`.
    i_part: Expr,
}

/// The first half of `rsolve(f, y)`: reads the coefficients off and makes
/// them polynomials.
fn parse_recurrence(f: &Expr, y: &Expr) -> Recurrence {
    let f = if f.is_cls(C::Equality) {
        ops::sub(&lhs(f), &rhs(f))
    } else {
        f.clone()
    };

    let Some(n) = y.args().first().cloned() else {
        raise(ErrorKind::IndexError, "tuple index out of range");
    };
    let func = Pattern::type_of(y);
    let k_ = wild_with("k", vec![Pattern::Expr(n.clone())], vec![], &[]);

    // Preprocess user input to allow things like
    // y(n) + a*(y(n + 1) + y(n - 1))/2
    let m = y.func(vec![wild("m", &[(Fact::Integer, true)])]);
    let f = collect(&expand(&f), &[m], None, false);

    let mut parts: PyDict<i64, Vec<Expr>> = PyDict::new();
    let mut i_part = Vec::new();
    let pattern = ops::add(&n, &k_);
    for g in f.add_args() {
        let (coeff, dep) = g.as_coeff_mul_deps(std::slice::from_ref(&func));
        if dep.is_empty() {
            i_part.push(coeff);
            continue;
        }
        for h in dep {
            if h.is_Function()
                && Pattern::type_of(&h) == func
                && let Some(result) = h.arg(0).match_(&pattern)
            {
                let k = small_int(result.get(&k_).expect("the wild is in the pattern"));
                parts.setdefault_with(k, Vec::new).push(coeff.clone());
                continue;
            }
            raise(
                ErrorKind::ValueError,
                format!("'{}({n} + k)' expected, got '{h}'", y.class_name()),
            );
        }
    }
    let h_part: PyDict<i64, Expr> = parts.into_iter().map(|(k, v)| (k, add(v))).collect();
    let mut i_part = add(i_part);

    let mut h_part: PyDict<i64, Expr> = h_part
        .into_iter()
        .map(|(k, c)| (k, need::simplify(&c)))
        .collect();

    let mut common = s::one();

    if i_part.is_zero() != Some(true)
        && !is_hypergeometric(&i_part, &n)
        && !(i_part.is_Add()
            && expand(&i_part)
                .args()
                .iter()
                .all(|x| is_hypergeometric(x, &n)))
    {
        raise(
            ErrorKind::ValueError,
            format!(
                "The independent term should be a sum of hypergeometric functions, got '{i_part}'"
            ),
        );
    }

    for coeff in h_part.values() {
        if coeff.is_rational_function(one(&n)) == Some(true) {
            if coeff.is_polynomial(one(&n)) != Some(true) {
                common = need::lcm_gens(&common, &coeff.as_numer_denom().1, one(&n));
            }
        } else {
            raise(
                ErrorKind::ValueError,
                format!("Polynomial or rational function expected, got '{coeff}'"),
            );
        }
    }

    let (i_numer, i_denom) = i_part.as_numer_denom();

    if i_denom.is_polynomial(one(&n)) == Some(true) {
        common = need::lcm_gens(&common, &i_denom, one(&n));
    }

    if !common.is_cls(C::One) {
        for (_, coeff) in h_part.iter_mut() {
            let (numer, denom) = coeff.as_numer_denom();
            *coeff = ops::mul(&numer, &need::quo(&common, &denom, one(&n)));
        }

        i_part = ops::mul(&i_numer, &need::quo(&common, &i_denom, one(&n)));
    }

    let Some(k_min) = h_part.keys().copied().min() else {
        raise(ErrorKind::ValueError, "min() iterable argument is empty");
    };

    if k_min < 0 {
        let at = shifted(&n, -k_min);

        i_part = expand(&i_part.subs(&n, &at));

        h_part = h_part
            .iter()
            .map(|(k, coeff)| (k - k_min, expand(&coeff.subs(&n, &at))))
            .collect();
    }

    let k_max = h_part.keys().copied().max().expect("not empty");
    let coeffs = (0..=k_max)
        .map(|i| h_part.get(&i).cloned().unwrap_or_else(s::zero))
        .collect();
    Recurrence { n, coeffs, i_part }
}

/// A key of the initial conditions: `n_0` or `y(n_0)`.
pub type Init = [(Expr, Expr)];

/// `rsolve(f, y, init)`: `init` is None or has the pairs of the dict (a list
/// `[v_0, v_1, ...]` stands for `{0: v_0, 1: v_1, ...}`).
pub fn rsolve(f: &Expr, y: &Expr, init: Option<&Init>) -> Option<Expr> {
    let Recurrence { n, coeffs, i_part } = parse_recurrence(f, y);

    let (mut solution, symbols) = rsolve_hyper(&coeffs, &ops::neg(&i_part), &n)?;

    if let Some(init) = init.filter(|i| !i.is_empty())
        && !symbols.is_empty()
    {
        let mut equations = Vec::new();

        for (k, v) in init {
            let i = catch_kind(ErrorKind::TypeError, || expr_int(k)).unwrap_or_else(|| {
                if k.is_Function() && Pattern::type_of(k) == Pattern::type_of(y) {
                    expr_int(k.arg(0))
                } else {
                    raise(
                        ErrorKind::ValueError,
                        format!("Integer or term expected, got '{k}'"),
                    )
                }
            });
            let i = Expr::integer(i);

            let mut eq = ops::sub(&solution.subs(&n, &i), v);
            if eq.has(&s::nan()) {
                eq = ops::sub(&need::limit(&solution, &n, &i, "+"), v);
            }
            equations.push(eq);
        }

        let result = need::solve_linear_equations(&equations, &symbols);

        if result.is_empty() {
            return None;
        }
        let pairs = result.into_iter().collect();
        solution = subs(&solution, SubsArgs::Unordered(pairs), false);
    }

    Some(solution)
}

// ---------------------------------------------------------------------------

/// What SymPy returns: the solution, with its constants if `symbols` is set.
fn answer(r: Option<Solution>, symbols: bool) -> Obj {
    match r {
        None => Obj::None,
        Some((e, _)) if !symbols => Obj::Expr(e),
        Some((e, c)) => Obj::tuple(vec![
            Obj::Expr(e),
            Obj::list(c.into_iter().map(Obj::Expr).collect()),
        ]),
    }
}

/// The functions of this module, by the name after `sympy.solvers.recurr.`.
pub(crate) fn route(name: &str, mut args: Args) -> Result<Obj, Args> {
    let exprs = |o: &Obj| -> Vec<Expr> { iterate(o).iter().map(sympify_expr).collect() };
    Ok(match name {
        "rsolve_poly" | "rsolve_ratio" | "rsolve_hyper" => {
            // **hints: the others are not looked at
            let symbols = args.take("symbols").is_some_and(|s| s.truthy());
            args.kw
                .retain(|(k, _)| ["coeffs", "f", "n", "shift"].contains(&k.as_str()));
            let [coeffs, f, n, shift] = if name == "rsolve_poly" {
                args.bind(["coeffs", "f", "n", "shift"], 3)
            } else {
                args.kw.retain(|(k, _)| k != "shift");
                let [a, b, c] = args.bind(["coeffs", "f", "n"], 3);
                [a, b, c, None]
            };
            let f = sympify_expr(&f.expect("required"));
            let n = sympify_expr(&n.expect("required"));
            // (SymPy looks at f first here)
            if name == "rsolve_poly" && f.is_polynomial(one(&n)) != Some(true) {
                return Ok(Obj::None);
            }
            let coeffs = exprs(&coeffs.expect("required"));
            let r = match name {
                "rsolve_poly" => {
                    let shift = shift.map_or(0, |s_| small_int(&sympify_expr(&s_)));
                    rsolve_poly(&coeffs, &f, &n, shift)
                }
                "rsolve_ratio" => rsolve_ratio(&coeffs, &f, &n),
                _ => rsolve_hyper(&coeffs, &f, &n),
            };
            answer(r, symbols)
        }
        "rsolve" => {
            let [f, y, init] = args.bind(["f", "y", "init"], 2);
            let f = crate::deutils::equation_arg(f, "rsolve");
            let y = sympify_expr(&y.expect("required"));
            let init: Option<Vec<(Expr, Expr)>> = match init {
                None | Some(Obj::None) => None,
                Some(Obj::List(l)) => Some(
                    l.borrow()
                        .iter()
                        .enumerate()
                        .map(|(i, v)| (int(i as i64), sympify_expr(v)))
                        .collect(),
                ),
                Some(Obj::Dict(d)) => Some(
                    d.borrow()
                        .iter()
                        .map(|(k, v)| (sympify_expr(k), sympify_expr(v)))
                        .collect(),
                ),
                Some(o) => not_ported(format!("initial conditions in a {}", type_name(&o))),
            };
            rsolve(&f, &y, init.as_deref()).map_or(Obj::None, Obj::Expr)
        }
        _ => return Err(args),
    })
}
