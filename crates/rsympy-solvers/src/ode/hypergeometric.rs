//! `sympy.solvers.ode.hypergeometric`: second order linear equations that
//! the substitution `x -> (alpha*x + beta)/(gamma*x + delta)`, after a power
//! of `x`, turns into the equation of `2F1`.

use rsympy_core::compare::py_sort_by;
use rsympy_core::error::{ErrorKind, raise};
use rsympy_core::expr::Expr;
use rsympy_core::parsing::Obj;
use rsympy_core::parsing::dispatch::iterate;
use rsympy_core::parsing::eval::{Args, sympify_expr};
use rsympy_core::parsing::protocol::dict_get;
use rsympy_core::py::PyDict;
use rsympy_core::simplify::logcombine;
use rsympy_core::simptools::{collect, collect_dict};
use rsympy_core::{Tag, s};

use super::need_single::{Poly, cancel, factor, gcd, hyper, hyperexpand, powdenest, simplify};
use super::ode::{expand, get_numbered_constants};
use super::single::{Attr, arg0, diff_n, eq, exp, get, integral, inv, is_gt, sqrt, wild};
use crate::deutils::{Key, expr_arg};

/// `match_2nd_hypergeometric(eq, func)`: `(A, B)` with the equation
/// `y'' + A*y' + B*y = 0`; `None` for SymPy's empty list.
pub(crate) fn match_2nd_hypergeometric(eqn: &Expr, func: &Expr) -> Option<(Expr, Expr)> {
    let x = arg0(func);
    let df = func.diff(&x);
    let d2f = diff_n(func, &x, 2);
    let a3 = wild("a3", &[func, &df, &d2f]);
    let b3 = wild("b3", &[func, &df, &d2f]);
    let c3 = wild("c3", &[func, &df, &d2f]);
    let deq = &a3 * &d2f + &b3 * &df + &c3 * func;
    let syms = [d2f, df, func.clone()];
    let matched = |e: &Expr| {
        collect(e, &syms, None, false)
            .match_(&deq)
            .filter(|r| !r.is_empty())
    };
    let mut r = matched(eqn);
    if let Some(m) = &r
        && !m.values().all(|v| v.is_polynomial(&[]) == Some(true))
    {
        r = matched(&expand(&eqn.as_numer_denom().0));
    }

    let r = r?;
    let ra = get(&r, &a3);
    if ra == s::zero() {
        return None;
    }
    let a = cancel(&(get(&r, &b3) / &ra));
    let b = cancel(&(get(&r, &c3) / &ra));
    Some((a, b))
}

/// What `equivalence_hypergeometric` returns; the type is always `"2F1"`.
pub(crate) struct Equivalence {
    pub i0: Expr,
    pub k: Expr,
    pub sing_point: Vec<Expr>,
}

fn put(set: &mut Vec<Expr>, e: Expr) {
    if !set.contains(&e) {
        set.push(e);
    }
}

/// `_power_counting(num)`: the powers of `x` in the expressions `num`, and 0.
fn power_counting(num: &[Expr], x: &Expr) -> Vec<Expr> {
    let mut pow = vec![s::zero()];
    for val in num.iter().filter(|v| v.has(x)) {
        if val.is_Pow() && val.as_base_exp().0 == *x || val == x {
            put(&mut pow, val.as_base_exp().1);
        } else {
            for p in power_counting(val.args(), x) {
                put(&mut pow, p);
            }
        }
    }
    pow
}

/// `list(roots(e, x).keys())[0]`
fn first_root(e: &Expr, x: &Expr) -> Expr {
    let roots = Poly::new(e, x).roots();
    match roots.keys().next() {
        Some(r) => r.clone(),
        None => raise(ErrorKind::IndexError, "list index out of range"),
    }
}

/// `equivalence_hypergeometric(A, B, func)`.
///
/// This method for finding the equivalence is only for 2F1 type.
/// We can extend it for 1F1 and 0F1 type also.
pub(crate) fn equivalence_hypergeometric(a: &Expr, b: &Expr, func: &Expr) -> Option<Equivalence> {
    let x = arg0(func);
    let quarter = Expr::rational(1, 4);
    // making given equation in normal form
    let i1 = factor(&cancel(&(a.diff(&x) / 2 + a.powi(2) / 4 - b)));

    // computing shifted invariant(J1) of the equation
    let j1 = factor(&cancel(&(x.powi(2) * i1 + &quarter)));
    let (num, dem) = j1.as_numer_denom();
    let num = powdenest(&expand(&num), false);
    let dem = powdenest(&expand(&dem), false);

    // the different powers of variable(x) in J1 help in finding the value of
    // k. k is power of x such that we can express J1 = x**k * J0(x**k) then
    // all the powers in J0 become integers.
    let mut pow = power_counting(&[dem], &x);
    for p in power_counting(&[num], &x) {
        put(&mut pow, p);
    }
    // k = gcd(_pow)
    let k = pow
        .iter()
        .skip(1)
        .fold(pow[0].clone(), |acc, p| rational_gcd(&acc, p));

    // computing I0 of the given equation
    let i0 = powdenest(
        &simplify(&factor(&((j1 / k.powi(2) - &quarter) / x.pow(&k).powi(2)))),
        true,
    );
    let i0 = factor(&cancel(&powdenest(&i0.subs(&x, &x.pow(&inv(&k))), true)));

    // Before this point I0, J1 might be functions of e.g. sqrt(x) but replacing
    // x with x**(1/k) should result in I0 being a rational function of x or
    // otherwise the hypergeometric solver cannot be used. Note that k can be a
    // non-integer rational such as 2/7.
    if i0.is_rational_function(std::slice::from_ref(&x)) != Some(true) {
        return None;
    }

    let (num, dem) = i0.as_numer_denom();

    let mut pows = power_counting(&[num], &x).into_iter();
    let mut max_num_pow = pows.next().expect("0");
    for p in pows {
        if is_gt(&p, &max_num_pow) {
            max_num_pow = p;
        }
    }
    let mut sing_point = Vec::new();
    let mut dem_pow = Vec::new();
    // calculating singular point of I0.
    for arg in dem.args().iter().filter(|arg| arg.has(&x)) {
        dem_pow.push(arg.as_base_exp().1);
        if arg.is_Pow() {
            // (x-a)**n
            sing_point.push(first_root(&arg.as_base_exp().0, &x));
        } else {
            // (x-a) type
            sing_point.push(first_root(arg, &x));
        }
    }

    py_sort_by(&mut dem_pow, |a, b| is_gt(b, a));
    // checking if equivalence is exists or not.
    equivalence(&max_num_pow, &dem_pow).then_some(Equivalence { i0, k, sing_point })
}

/// `gcd` of two numbers that are Rationals, else of polynomials.
fn rational_gcd(a: &Expr, b: &Expr) -> Expr {
    if a.is_Rational() && b.is_Rational() {
        rsympy_core::numbers::number_gcd(a, b)
    } else {
        gcd(a, b)
    }
}

/// `match_2nd_2F1_hypergeometric(I, k, sing_point, func)`: the parameters
/// `a`, `b`, `c` and the transformation `mobius`.
pub(crate) fn match_2nd_2f1_hypergeometric(
    i: &Expr,
    k: &Expr,
    sing_point: &[Expr],
    func: &Expr,
) -> PyDict<Key, Attr> {
    let x = arg0(func);
    let [a, b, c] = ["a", "b", "c"].map(|n| wild(n, &[]));
    let [s_, r] = ["s", "r"].map(|n| wild(n, &[]));
    let [alpha, beta, gamma, delta] = ["alpha", "beta", "gamma", "delta"].map(|n| wild(n, &[]));
    let one = s::one();
    let two = Expr::integer(2);
    // I0 of the standard 2F1 equation.
    let i0 = ((&a - &b + &one) * (&a - &b - &one) * x.powi(2)
        + &two * ((&one - &a - &b) * &c + &two * &a * &b) * &x
        + &c * (&c - &two))
        / (Expr::integer(4) * x.powi(2) * (&x - &one).powi(2));
    let (mob, t) = if sing_point != [s::zero(), one.clone()] {
        // If singular point is [0, 1] then we have standard equation.
        // (SymPy also builds the equations `eqs` for the transformation, and
        // then does not use them.)
        if sing_point.len() < 2 {
            raise(ErrorKind::IndexError, "list index out of range");
        }

        // solving above equations for the mobius transformation
        let beta_ = -&alpha * &sing_point[0];
        let delta_ = -&gamma * &sing_point[1];
        let mut gamma_ = alpha.clone();
        if let [_, p1, p2] = sing_point {
            gamma_ = (&beta_ + p2 * &alpha) / (p2 - p1);
        }
        let place = |e: Expr| {
            cancel(
                &e.subs(&beta, &beta_)
                    .subs(&delta, &delta_)
                    .subs(&gamma, &gamma_),
            )
        };
        (
            place((&alpha * &x + &beta) / (&gamma * &x + &delta)),
            place((&beta - &delta * &x) / (&gamma * &x - &alpha)),
        )
    } else {
        (x.clone(), x.clone())
    };

    // applying mobius transformation in I to make it into I0.
    let i = i.subs(&x, &t);
    let i = i * t.diff(&x).powi(2);
    let i = factor(&i);

    let x2 = x.powi(2);
    let i0_dem = i0.as_numer_denom().1;
    // collecting coeff of (x**2, x), of the standard equation.
    // substituting (a-b) = s, (a+b) = r
    let standard = [
        s_.powi(2) - &one,
        &two * (&one - &r) * &c + (&r + &s_) * (&r - &s_),
        &c * (&c - &two),
    ];
    // collecting coeff of (x**2, x) from I0 of the given equation.
    let given = collect_dict(
        &expand(&cancel(&(i * i0_dem))),
        &[x2.clone(), x.clone()],
        false,
    );
    // We are comparing the coeff of powers of different x, for finding the values of
    // parameters of standard equation.
    let eqs: Vec<Expr> = [&x2, &x, &one]
        .into_iter()
        .zip(&standard)
        .map(|(key, std)| {
            let e = eq(&given.get(key).cloned().unwrap_or_else(s::zero), std);
            if !e.is_a(Tag::Relational) {
                // eqs[i].lhs
                raise(ErrorKind::AttributeError, "'BooleanAtom' has no 'lhs'");
            }
            e
        })
        .collect();

    // We can have many possible roots for the equation.
    // I am selecting the root on the basis that when we have
    // standard equation eq = x*(x-1)*f(x).diff(x, 2) + ((a+b+1)*x-c)*f(x).diff(x) + a*b*f(x)
    // then root should be a, b, c.
    let mut c_ = &one - factor(&sqrt(&(&one + eqs[2].arg(0))));
    if !c_.has_a(Tag::Symbol) {
        // min(list(roots(eqs[2], c)))
        let e = eqs[2].arg(0) - eqs[2].arg(1);
        let roots = Poly::new(&e, &c).roots();
        let mut roots = roots.keys();
        let Some(first) = roots.next() else {
            raise(ErrorKind::ValueError, "min() iterable argument is empty");
        };
        c_ = first.clone();
        for r in roots {
            if is_gt(&c_, r) {
                c_ = r.clone();
            }
        }
    }
    let s_ = factor(&sqrt(&(eqs[0].arg(0) + &one)));
    let r_ = &c_
        - factor(&sqrt(
            &(c_.powi(2) + s_.powi(2) + eqs[1].arg(0) - &two * &c_),
        ));
    let a_ = (&r_ + &s_) / 2;
    let b_ = (&r_ - &s_) / 2;

    [
        ("a", Attr::Expr(simplify(&a_))),
        ("b", Attr::Expr(simplify(&b_))),
        ("c", Attr::Expr(simplify(&c_))),
        ("k", Attr::Expr(k.clone())),
        ("mobius", Attr::Expr(mob)),
        ("type", Attr::Str("2F1")),
    ]
    .into_iter()
    .map(|(k, v)| (Key::Str(k), v))
    .collect()
}

/// `equivalence(max_num_pow, dem_pow) == "2F1"`.
///
/// Checks the equivalence with 2F1 type of equation. `max_num_pow` is the
/// value of maximum power of x in numerator and `dem_pow` is list of powers
/// of different factor of form (a*x b). Reference from table 1 in paper -
/// "Non-Liouvillian solutions for second order linear ODEs" by L. Chan,
/// E.S. Cheb-Terrab. We can extend it for 1F1 and 0F1 type also.
pub(crate) fn equivalence(max_num_pow: &Expr, dem_pow: &[Expr]) -> bool {
    let int = |e: &Expr| e.as_int().and_then(|i| i.as_i64());
    let table: &[&[i64]] = match int(max_num_pow) {
        Some(2) => &[&[2, 2], &[2, 2, 2]],
        Some(1) => &[&[1, 2, 2], &[2, 2, 2], &[1, 2], &[2, 2]],
        Some(0) => &[&[1, 1, 2], &[2, 2], &[1, 2, 2], &[1, 1], &[2], &[1, 2]],
        _ => &[],
    };
    let dem: Option<Vec<i64>> = dem_pow.iter().map(int).collect();
    dem.is_some_and(|d| table.contains(&&d[..]))
}

/// `get_sol_2F1_hypergeometric(eq, func, match_object)`, with
/// `match_object[key]` as a function.
pub(crate) fn get_sol_2f1_hypergeometric(
    eqn: &Expr,
    func: &Expr,
    m: &dyn Fn(&'static str) -> Expr,
) -> Option<Expr> {
    let x = arg0(func);
    let one = s::one();
    let mut cs = get_numbered_constants(std::slice::from_ref(eqn), 2, 1, "C");
    let (c1, c0) = (cs.remove(1), cs.remove(0));
    let [a, b, c, big_a] = ["a", "b", "c", "A"].map(m);
    let k = m("k");

    let minus_x = &one - &x;
    let f21 = |p: &Expr, q: &Expr, r: &Expr, z: &Expr| {
        hyper(&[p.clone(), q.clone()], std::slice::from_ref(r), z)
    };
    let sol = if c.is_integer() == Some(false) {
        &c0 * f21(&a, &b, &c, &x)
            + &c1
                * f21(
                    &(&a - &c + &one),
                    &(&b - &c + &one),
                    &(Expr::integer(2) - &c),
                    &x,
                )
                * x.pow(&(&one - &c))
    } else if c == one {
        let inner = integral(&((-(&a + &b + &one) * &x + &c) / (x.powi(2) - &x)), &x);
        let y2 = integral(
            &(exp(&inner) / hyperexpand(&f21(&a, &b, &c, &x)).powi(2)),
            &x,
        ) * f21(&a, &b, &c, &x);
        &c0 * f21(&a, &b, &c, &x) + &c1 * y2
    } else if (&c - &a - &b).is_integer() == Some(false) {
        &c0 * f21(&a, &b, &(&one + &a + &b - &c), &minus_x)
            + &c1
                * f21(&(&c - &a), &(&c - &b), &(&one + &c - &a - &b), &minus_x)
                * minus_x.pow(&(&c - &a - &b))
    } else {
        return None;
    };

    // applying transformation in the solution
    let subs = m("mobius");
    let dtdx = simplify(&inv(&subs.diff(&x)));
    let quad = x.powi(2) - &x;
    let b_ = ((&a + &b + &one) * &x - &c).subs(&x, &subs) * &dtdx;
    let b_ = factor(&(b_ + quad.subs(&x, &subs) * (dtdx.diff(&x) * &dtdx)));
    let a_ = factor(&(quad.subs(&x, &subs) * dtdx.powi(2)));
    let two = Expr::integer(2);
    let e = exp(&logcombine(
        &integral(&cancel(&(b_ / (&two * a_))), &x),
        true,
    ));
    let sol = sol.subs(&x, &subs);
    let xk = x.pow(&k);
    let sol = sol.subs(&x, &xk);
    let mut e = e.subs(&x, &xk);

    if big_a.is_zero() != Some(true) {
        let e1 = integral(&(big_a / 2), &x);
        e = e / exp(&logcombine(&e1, true));
    }
    let sol = cancel(&(e * x.pow(&((-k + one) / 2)))) * sol;
    Some(eq(func, &sol))
}

/// The functions of this module, by the name after `sympy.solvers.ode.hypergeometric.`.
pub(crate) fn route(name: &str, mut args: Args) -> Result<Obj, Args> {
    let list = |v: Vec<Expr>| Obj::list(v.into_iter().map(Obj::Expr).collect());
    let numbers = |o: Option<Obj>| -> Vec<Expr> {
        let items = iterate(&o.expect("required"));
        items.iter().map(sympify_expr).collect()
    };
    let dict =
        |v: Vec<(&str, Obj)>| Obj::dict(v.into_iter().map(|(k, v)| (Obj::str(k), v)).collect());
    Ok(match name {
        "match_2nd_hypergeometric" => {
            let [eqn, func] = args.bind(["eq", "func"], 2).map(|o| expr_arg(o, name));
            list(match_2nd_hypergeometric(&eqn, &func).map_or(vec![], |(a, b)| vec![a, b]))
        }
        "equivalence_hypergeometric" => {
            let [a, b, func] = (args.bind(["A", "B", "func"], 3)).map(|o| expr_arg(o, name));
            match equivalence_hypergeometric(&a, &b, &func) {
                Some(e) => dict(vec![
                    ("I0", Obj::Expr(e.i0)),
                    ("k", Obj::Expr(e.k)),
                    ("sing_point", list(e.sing_point)),
                    ("type", Obj::str("2F1")),
                ]),
                None => Obj::None,
            }
        }
        "match_2nd_2F1_hypergeometric" => {
            let [i, k, sing_point, func] = args.bind(["I", "k", "sing_point", "func"], 4);
            let (i, func) = (expr_arg(i, name), expr_arg(func, name));
            let k = sympify_expr(&k.expect("required"));
            let found = match_2nd_2f1_hypergeometric(&i, &k, &numbers(sing_point), &func);
            let pair = |(k, v): (Key, Attr)| match (k, v) {
                (Key::Str(k), Attr::Expr(v)) => (k, Obj::Expr(v)),
                (Key::Str(k), Attr::Str(v)) => (k, Obj::str(v)),
                _ => unreachable!("strings and expressions"),
            };
            dict(found.into_iter().map(pair).collect())
        }
        "equivalence" => {
            let [max_num_pow, dem_pow] = args.bind(["max_num_pow", "dem_pow"], 2);
            // (only a list equals a list)
            let dem_pow = match &dem_pow {
                Some(Obj::List(_)) => numbers(dem_pow),
                _ => vec![],
            };
            let max_num_pow = sympify_expr(&max_num_pow.expect("required"));
            match equivalence(&max_num_pow, &dem_pow) {
                true => Obj::str("2F1"),
                false => Obj::None,
            }
        }
        "get_sol_2F1_hypergeometric" => {
            let [eqn, func, found] = args.bind(["eq", "func", "match_object"], 3);
            let [eqn, func] = [eqn, func].map(|o| expr_arg(o, name));
            let found = found.expect("required");
            let value = |k: &'static str| match dict_get(found.as_dict(), &Obj::str(k)) {
                Some(v) => sympify_expr(&v),
                None => raise(ErrorKind::KeyError, format!("'{k}'")),
            };
            get_sol_2f1_hypergeometric(&eqn, &func, &value).map_or(Obj::None, Obj::Expr)
        }
        _ => return Err(args),
    })
}
