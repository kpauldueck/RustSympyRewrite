//! The power series solvers of `sympy.solvers.ode.ode`.

use rsympy_core::basic::{SubsArgs, subs};
use rsympy_core::compare::ordered;
use rsympy_core::error::{ErrorKind, raise};
use rsympy_core::expand::expand_mul;
use rsympy_core::expr::Expr;
use rsympy_core::functions::factorials::factorial;
use rsympy_core::functions::{call_undefined, core_mod::py_int, undefined_function};
use rsympy_core::order::order as big_o;
use rsympy_core::powsimp::{Combine, powsimp};
use rsympy_core::py::PyDict;
use rsympy_core::relational::equality;
use rsympy_core::simptools::collect;
use rsympy_core::symbol::{dummy, symbol, wild, wild_with};
use rsympy_core::{Fact, add::add, basic::Pattern, ops, s};

use super::alg::X;
use super::{expand, get_numbered_constants, get_wild, has_infinite};
use crate::deutils::{MatchDict, applied_undefs, item};
use crate::need::{self, SolveFlags};

fn int_item(m: &MatchDict, key: &'static str) -> i64 {
    item(m, key)
        .as_int()
        .and_then(|i| i.as_i64())
        .unwrap_or_else(|| raise(ErrorKind::TypeError, format!("{key} is not an int")))
}

/// `max(items, key=lambda x: x.args[0])`, or `min` with `greatest` false.
fn extreme(items: &[Expr], greatest: bool) -> Expr {
    let mut it = items.iter();
    let Some(mut best) = it.next() else {
        raise(ErrorKind::ValueError, "iterable argument is empty");
    };
    for i in it {
        let better = if greatest {
            ops::gt(i.arg(0), best.arg(0))
        } else {
            ops::lt(i.arg(0), best.arg(0))
        };
        if better.truthy() {
            best = i;
        }
    }
    best.clone()
}

/// `solve(eq, x)[0]`
fn solve_first(eq: &Expr, x: &Expr) -> Expr {
    need::solve_one(eq, x, SolveFlags::default())
        .into_iter()
        .next()
        .unwrap_or_else(|| raise(ErrorKind::IndexError, "list index out of range"))
}

/// `ode_2nd_power_series_ordinary(eq, func, order, match)`.
pub fn ode_2nd_power_series_ordinary(eq: &Expr, func: &Expr, m: &MatchDict) -> Expr {
    let x = func.arg(0);
    let cs = get_numbered_constants(std::slice::from_ref(eq), 2, 1, "C");
    let (c0, c1) = (&cs[0], &cs[1]);
    let n = X(dummy(Some("n"), &[(Fact::Integer, true)]));
    let sw = wild("s", &[]);
    let k = wild_with("k", vec![Pattern::Expr(x.clone())], vec![], &[]);
    let x0 = X(item(m, "x0"));
    let terms = int_item(m, "terms");
    let p = item(m, &item(m, "a3"));
    let q = item(m, &item(m, "b3"));
    let r = item(m, &item(m, "c3"));
    let mut seriesdict: PyDict<Expr, i64> = PyDict::new();
    let recurr_class = undefined_function("r", &[]);
    let recurr = |i: &Expr| X(call_undefined(&recurr_class, vec![i.clone()]));
    let xx = X(x.clone());

    // Generating the recurrence relation (see SymPy's comments)
    let coefflist = [
        (recurr(&n), r),
        (&n * recurr(&n), q),
        (&n * (&n - X::int(1)) * recurr(&n), p),
    ];
    for (index, coeff) in coefflist.iter().enumerate() {
        if !coeff.1.truthy() {
            continue;
        }
        let index = X::int(index as i64);
        let inner = X(coeff.1.clone()) * (&xx - &x0).pw(&(&n - &index));
        let f2 = powsimp(&expand(&inner.subs(x, &(&xx + &x0))), Combine::All);
        let addargs = if f2.is_Add() {
            f2.args().to_vec()
        } else {
            vec![f2]
        };
        for arg in &addargs {
            let powm = arg.match_(&ops::mul(&sw, &ops::pow(x, &k)));
            let mut term = &coeff.0 * X(get_wild(&powm, &sw));
            let powk = X(get_wild(&powm, &k));
            let independent = |e: &Expr| X(e.as_independent(&[Pattern::Expr(n.0.clone())], None).0);
            if !powk.is_Symbol() {
                term = term.sub_s(&n, &(&n - independent(&powk)));
            }
            let startind = powk.subs(&n, &index);
            // Seeing if the startterm can be reduced further.
            // If it vanishes for n lesser than startind, it is
            // equal to summation from n.
            if startind.truthy() {
                let Some(startind) = startind.as_int().and_then(|i| i.as_i64()) else {
                    raise(
                        ErrorKind::TypeError,
                        "object cannot be interpreted as an integer",
                    );
                };
                for i in (0..startind).rev() {
                    if !term.subs(&n, &Expr::integer(i)).truthy() {
                        seriesdict.insert(term.0.clone(), i);
                    } else {
                        seriesdict.insert(term.0.clone(), i + 1);
                        break;
                    }
                }
            } else {
                seriesdict.insert(term.0, 0);
            }
        }
    }

    // Stripping of terms so that the sum starts with the same number.
    let mut teq = X::int(0);
    let req = add(seriesdict.keys().cloned().collect());
    if seriesdict.values().any(|v| *v != 0) {
        let maxval = *seriesdict.values().max().expect("not empty");
        for (term, &val) in seriesdict.iter() {
            for _ in val..maxval {
                teq = teq + X(term.subs(&n, &Expr::integer(val)));
            }
        }
    }

    let mut finaldict: PyDict<Expr, Expr> = PyDict::new();
    if teq.truthy() {
        let fargs = applied_undefs(&teq);
        if let [f] = fargs.as_slice() {
            finaldict.insert(f.clone(), s::zero());
        } else {
            let maxf = extreme(&fargs, true);
            let sol = solve_first(&teq, &maxf);
            finaldict.insert(maxf, sol);
        }
    }

    // Finding the recurrence relation in terms of the largest term.
    let fargs = applied_undefs(&req);
    let maxf = extreme(&fargs, true);
    let minf = extreme(&fargs, false);
    let mut startiter = if minf.arg(0).is_Symbol() {
        X::int(0)
    } else {
        -X(minf
            .arg(0)
            .as_independent(&[Pattern::Expr(n.0.clone())], None)
            .0)
    };
    let rhs = solve_first(&req, &maxf);
    let lhs = maxf;

    let dict = |d: &PyDict<Expr, Expr>| {
        SubsArgs::Unordered(d.iter().map(|(k, v)| (k.clone(), v.clone())).collect())
    };
    // Checking how many values are already present
    let tcounter = finaldict.values().filter(|t| t.truthy()).count() as i64;
    for _ in tcounter..terms - 3 {
        // Assuming c0 and c1 to be arbitrary
        let check = rhs.subs(&n, &startiter);
        let nlhs = lhs.subs(&n, &startiter);
        let nrhs = subs(&check, dict(&finaldict), false);
        finaldict.insert(nlhs, nrhs);
        startiter = startiter + X::int(1);
    }

    // Post processing
    let mut series = X(c0.clone()) + X(c1.clone()) * (&xx - &x0);
    for (term, value) in finaldict.iter() {
        if value.truthy() {
            let fact = term.arg(0);
            let reps = vec![
                (recurr(&s::zero()).0, c0.clone()),
                (recurr(&s::one()).0, c1.clone()),
            ];
            series =
                series + X(subs(value, SubsArgs::Sequence(reps), false)) * (&xx - &x0).pw(fact);
        }
    }
    let series = collect(&expand_mul(&series, true), &cs, None, false);
    let series = ops::add(&series, &big_o(&xx.pw(&Expr::integer(terms)), &[]));
    equality(func, &series)
}

/// `ode_2nd_power_series_regular(eq, func, order, match)`; SymPy falls off
/// the end (`None`) when the indicial equation has no real roots.
pub fn ode_2nd_power_series_regular(eq: &Expr, func: &Expr, mdict: &MatchDict) -> Option<Expr> {
    let x = func.arg(0);
    let cs = get_numbered_constants(std::slice::from_ref(eq), 2, 1, "C");
    let (c0, c1) = (&cs[0], &cs[1]);
    let m = X(dummy(Some("m"), &[])); // for solving the indicial equation
    let x0 = item(mdict, "x0");
    let terms = int_item(mdict, "terms");
    let p = item(mdict, "p");
    let q = item(mdict, "q");

    // Generating the indicial equation
    let mut indicial: Vec<Expr> = Vec::new();
    for term in [&p, &q] {
        if !term.has(x) {
            indicial.push(term.clone());
            continue;
        }
        let term = need::series(term, x, &x0, 1);
        if term.is_Order() {
            indicial.push(s::zero());
        } else if let Some(arg) = term.args().iter().find(|arg| !arg.has(x)) {
            indicial.push(arg.clone());
        }
    }
    let [p0, q0] = indicial.as_slice() else {
        raise(ErrorKind::ValueError, "not enough values to unpack");
    };
    let quadratic = &m * (&m - X::int(1)) + &m * X(p0.clone()) + X(q0.clone());
    let sollist = need::solve_one(&quadratic, &m, SolveFlags::default());
    if sollist.is_empty() || sollist.iter().any(|sol| sol.is_real() != Some(true)) {
        return None;
    }
    let count = |root: &Expr| X::int(terms) - X(root.clone()) - X::int(1);
    let frobenius = |root: &Expr, c: &Expr, check: Option<&Expr>| {
        _frobenius(&count(root), root, [p0, q0], [&p, &q], &x0, x, c, check)
    };
    let serdict1;
    let mut serdict2 = None;
    let (m1, m2);
    if let [only] = sollist.as_slice() {
        // Only one series solution exists in this case.
        (m1, m2) = (only.clone(), only.clone());
        if ops::le(&count(&m1), &s::zero()).truthy() {
            return Some(equality(func, &big_o(&Expr::integer(terms), &[])));
        }
        serdict1 = frobenius(&m1, c0, None);
    } else {
        (m1, m2) = if ops::lt(&sollist[0], &sollist[1]).truthy() {
            (sollist[1].clone(), sollist[0].clone())
        } else {
            (sollist[0].clone(), sollist[1].clone())
        };
        // Irrespective of whether m1 - m2 is an integer or not, one
        // Frobenius series solution exists.
        serdict1 = frobenius(&m1, c0, None);
        serdict2 = if ops::sub(&m1, &m2).is_integer() != Some(true) {
            // Second frobenius series solution exists.
            frobenius(&m2, c1, None)
        } else {
            // Check if second frobenius series solution exists.
            frobenius(&m2, c1, Some(&m1))
        };
    }
    let serdict1 = serdict1.filter(|d| !d.is_empty())?;
    let serdict2 = serdict2.filter(|d| !d.is_empty());

    let shifted = X(x.clone()) - X(x0.clone());
    // sum(serdict[key]*(x - x0)**int(key.name[1:])) added to `start`
    let sum = |start: X, d: &PyDict<Expr, Expr>| {
        d.iter().fold(start, |acc, (key, value)| {
            let power = key.name().and_then(|n| n[1..].parse::<i64>().ok());
            acc + X(value.clone()) * shifted.pw(&Expr::integer(power.expect("C1, C2, ...")))
        })
    };
    let finalseries1 = shifted.pw(&m1) * sum(X(c0.clone()), &serdict1);
    let finalseries2 = match &serdict2 {
        Some(d) => shifted.pw(&m2) * (sum(X::int(0), d) + X(c1.clone())),
        None => X::int(0),
    };
    let series = collect(&(finalseries1 + finalseries2), &cs, None, false);
    let series = ops::add(&series, &big_o(&ops::pow(x, &Expr::integer(terms)), &[]));
    Some(equality(func, &series))
}

/// `_frobenius(n, m, p0, q0, p, q, x0, x, c, check=None)`: the coefficients
/// in terms of C0, or `None` for SymPy's `False`.
#[allow(clippy::too_many_arguments)]
fn _frobenius(
    n: &Expr,
    m: &Expr,
    [p0, q0]: [&Expr; 2],
    pq: [&Expr; 2],
    x0: &Expr,
    x: &Expr,
    c: &Expr,
    check: Option<&Expr>,
) -> Option<PyDict<Expr, Expr>> {
    let Some(n) = py_int(n).and_then(|n| n.as_i64()) else {
        raise(ErrorKind::TypeError, "Cannot convert symbols to int");
    };
    let d = X(dummy(Some("d"), &[]));
    let mut serlist: Vec<PyDict<i64, Expr>> = Vec::new();
    for ser in pq {
        // Order term not present
        let polynomial = ser.is_polynomial(std::slice::from_ref(x)) == Some(true)
            && need::poly_degree(ser, x).is_none_or(|deg| deg <= n);
        let mut dict = if polynomial {
            let ser = if x0.truthy() {
                ser.subs(x, &ops::add(x, x0))
            } else {
                ser.clone()
            };
            need::poly_as_dict(&ser, x)
        } else {
            // Order term present. (SymPy passes x0 as `x`. For a number other
            // than 0 what happens depends on whether it is a Python int.)
            if x0.is_Number() && x0.truthy() {
                rsympy_core::error::not_ported("series with a number as the variable");
            }
            let tseries = need::series(ser, x0, &s::zero(), n + 1);
            // Removing order
            let mut args = ordered(tseries.args().to_vec());
            args.pop();
            need::poly_from_list_as_dict(&args, x)
        };
        // Fill in with zeros, if coefficients are zero.
        for i in 0..=n {
            dict.setdefault_with(i, s::zero);
        }
        serlist.push(dict);
    }
    let pseries = |i: i64| X(serlist[0].get(&i).expect("filled in").clone());
    let qseries = |i: i64| X(serlist[1].get(&i).expect("filled in").clone());
    let indicial = &d * (&d - X::int(1)) + &d * X(p0.clone()) + X(q0.clone());
    let m = X(m.clone());
    let numsyms = |i: i64| symbol(&format!("C{i}"));
    let mut frobdict: PyDict<Expr, Expr> = PyDict::new();
    for i in 1..=n {
        let mut num = X(c.clone()) * (&m * pseries(i) + qseries(i));
        for j in 1..i {
            let known = X(frobdict.get(&numsyms(j)).expect("set before").clone());
            num = num + known * ((&m + X::int(j)) * pseries(i - j) + qseries(i - j));
        }
        // Checking for cases when m1 - m2 is an integer. If num equals zero
        // then a second Frobenius series solution cannot be found. If num
        // is not zero then set constant as zero and proceed.
        let difference = check.map(|m2| X(m2.clone()) - &m);
        if difference.is_some_and(|diff| diff.0 == Expr::integer(i)) {
            if num.truthy() {
                return None;
            }
            frobdict.insert(numsyms(i), s::zero());
        } else {
            let value = -num / indicial.sub_s(&d, &(&m + X::int(i)));
            frobdict.insert(numsyms(i), value.0);
        }
    }
    Some(frobdict)
}

/// `ode_1st_power_series(eq, func, order, match)`.
pub fn ode_1st_power_series(func: &Expr, m: &MatchDict) -> Expr {
    let x = func.arg(0);
    let y = item(m, "y");
    let h = -X(item(m, &item(m, "d"))) / X(item(m, &item(m, "e")));
    let point = item(m, "f0");
    let value = item(m, "f0val");
    let terms = int_item(m, "terms");

    // First term
    let mut f = h.clone();
    if !h.truthy() {
        return equality(func, &value);
    }
    let at_point = |e: &Expr| {
        let reps = vec![(x.clone(), point.clone()), (y.clone(), value.clone())];
        X(subs(e, SubsArgs::Unordered(reps), false))
    };
    let shifted = X(x.clone()) - X(point.clone());

    // Initialization
    let mut series = X(value.clone());
    if terms > 1 {
        let hc = at_point(&h);
        if hc.has(&s::infinity()) || hc.has(&s::nan()) || hc.has(&s::complex_infinity()) {
            // Derivative does not exist, not analytic
            return equality(func, &s::infinity());
        } else if hc.truthy() {
            series = series + hc * &shifted;
        }
    }
    for factcount in 2..terms {
        let fnew = f.d(x) + f.d(&y) * &h;
        let fnewc = at_point(&fnew);
        // Same logic as above
        if has_infinite(&fnewc) {
            return equality(func, &s::infinity());
        }
        let count = Expr::integer(factcount);
        series = series + fnewc * shifted.pw(&count) / X(factorial(&count));
        f = fnew;
    }
    let series = series + X(big_o(&ops::pow(x, &Expr::integer(terms)), &[]));
    equality(func, &series)
}
