//! The counting functions of `sympy.functions.combinatorial.numbers` (`nP`,
//! `nC`, `nT`, `nD`, `stirling`), and the static methods of `carmichael`
//! and `motzkin`.

use rsympy_num::{Int, Rational};

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions;
use crate::generated::{CLASSES, ClassId as C};
use crate::numbers::s;

use super::super::ast::Kind;
use super::super::dispatch;
use super::super::eval::{self, Args, index, py_eq, type_error, type_name};
use super::super::pyobj::Obj;
use super::super::utilities::enumerative;
use super::{expr, function, int, is_none, required};

const MODULE: &str = "sympy.functions.combinatorial.numbers.";

fn value_error(m: impl Into<String>) -> ! {
    raise(ErrorKind::ValueError, m)
}

fn small(i: &Int) -> i64 {
    match i.as_i64() {
        Some(i) if i.abs() < 1 << 40 => i,
        _ => not_ported("counting numbers of this size"),
    }
}

fn small_obj(o: &Obj) -> i64 {
    match o {
        o => match index(o) {
            Some(i) => small(&i),
            None => not_ported(format!("a {} as a count", type_name(o))),
        },
    }
}

/// `as_int(o)`, or `None` for its `ValueError`.
fn as_int(o: &Obj) -> Option<Int> {
    match o {
        Obj::Bool(_) => None,
        o => index(o),
    }
}

/// `_multiset_histogram(n)`: how often each item occurs.
fn histogram(o: &Obj) -> Vec<i64> {
    if let Obj::Dict(d) = o {
        let d = d.borrow();
        let counts: Vec<i64> = (d.iter())
            .map(|(_, v)| match v {
                Obj::Int(i) if !i.is_negative() => small(i),
                Obj::Bool(b) => i64::from(*b),
                _ => value_error(""),
            })
            .collect();
        return counts.into_iter().filter(|c| *c > 0).collect();
    }
    let mut seen: Vec<(Obj, i64)> = vec![];
    for x in list(o) {
        eval::check_hashable(&x);
        match seen.iter_mut().find(|(y, _)| py_eq(y, &x)) {
            Some((_, n)) => *n += 1,
            None => seen.push((x, 1)),
        }
    }
    seen.into_iter().map(|(_, n)| n).collect()
}

/// `list(o)`.
fn list(o: &Obj) -> Vec<Obj> {
    match o {
        Obj::Str(s) => s.chars().map(|c| Obj::str(&c.to_string())).collect(),
        Obj::Int(_) | Obj::Float(_) | Obj::None | Obj::Bool(_) => {
            type_error(format!("'{}' object is not iterable", type_name(o)))
        }
        o => dispatch::iterate(o),
    }
}

fn factorial(n: i64) -> Int {
    (2..=n).fold(Int::ONE, |a, i| &a * &Int::from(i))
}

/// `binomial(n, k)` of integers `n >= 0`.
fn binomial(n: i64, k: i64) -> Int {
    if k < 0 || k > n {
        return Int::ZERO;
    }
    let k = k.min(n - k);
    let mut r = Int::ONE;
    for i in 0..k {
        r = divided(&(&r * &Int::from(n - i)), i + 1);
    }
    r
}

/// `n/d`, which is an integer.
fn divided(n: &Int, d: i64) -> Int {
    n.floor_div(&Int::from(d)).expect("not 0")
}

fn pow(b: i64, e: i64) -> Int {
    (0..e).fold(Int::ONE, |a, _| &a * &Int::from(b))
}

fn sum(v: impl Iterator<Item = Int>) -> Int {
    v.fold(Int::ZERO, |a, b| &a + &b)
}

/// `_nP(n, k, replacement)` of an integer.
fn permutations(n: i64, k: Option<i64>, replacement: bool) -> Int {
    let Some(k) = k else {
        return sum((0..=n).map(|i| permutations(n, Some(i), replacement)));
    };
    match k {
        0 => Int::ONE,
        _ if replacement => {
            if k < 0 {
                not_ported("nP of a negative number of items");
            }
            pow(n, k)
        }
        _ if k > n => Int::ZERO,
        _ if k < 0 => not_ported("nP of a negative number of items"),
        _ => (n - k + 1..=n).fold(Int::ONE, |a, i| &a * &Int::from(i)),
    }
}

/// `_nP` of a multiset: `k!` times the coefficient of `x**k` in the product
/// of `1 + x + ... + x**m/m!`, for its multiplicities `m`.
fn multiset_permutations(m: &[i64], k: Option<i64>, replacement: bool) -> Int {
    let total: i64 = m.iter().sum();
    let Some(k) = k else {
        return sum((0..=total).map(|i| multiset_permutations(m, Some(i), replacement)));
    };
    if k == 0 {
        return Int::ONE;
    }
    if k < 0 {
        not_ported("nP of a negative number of items");
    }
    if replacement {
        return pow(m.len() as i64, k);
    }
    if k > total {
        return Int::ZERO;
    }
    // by the items placed so far: C(i + j, j) ways to add j equal ones
    let mut ways = vec![Int::ZERO; k as usize + 1];
    ways[0] = Int::ONE;
    for &n in m {
        let mut next = vec![Int::ZERO; ways.len()];
        for (i, w) in ways.iter().enumerate() {
            for j in 0..=n.min(k - i as i64) {
                let at = i + j as usize;
                next[at] = &next[at] + &(w * &binomial(at as i64, j));
            }
        }
        ways = next;
    }
    ways.pop().expect("k + 1 numbers")
}

/// `_AOP_product(n)[k]`: how many multisets of `k` items `n` holds.
fn combinations(m: &[i64], k: i64) -> Int {
    let total: i64 = m.iter().sum();
    if k < 0 || k > total {
        return Int::ZERO;
    }
    let mut ways = vec![Int::ZERO; k as usize + 1];
    ways[0] = Int::ONE;
    for &n in m {
        let mut next = vec![Int::ZERO; ways.len()];
        for (i, w) in ways.iter().enumerate() {
            for j in 0..=n.min(k - i as i64) {
                let at = i + j as usize;
                next[at] = &next[at] + w;
            }
        }
        ways = next;
    }
    ways.pop().expect("k + 1 numbers")
}

/// `nC(n, k, replacement)` of an integer.
fn nc_int(n: i64, k: Option<i64>, replacement: bool) -> Obj {
    let Some(k) = k else {
        if !replacement {
            if n < 0 {
                not_ported("nC of a negative number");
            }
            return int(pow(2, n));
        }
        if n < 0 {
            return int(0);
        }
        return expr(Expr::integer(sum(
            (0..=n).map(|i| binomial(n + i - 1, i).max(Int::from(i64::from(i == 0))))
        )));
    };
    if k < 0 {
        value_error("k cannot be negative");
    }
    let top = if replacement { n + k - 1 } else { n };
    expr(functions::call(
        C::Binomial,
        vec![Expr::integer(top), Expr::integer(k)],
    ))
}

/// The same for a multiset.
fn nc_multiset(m: &[i64], k: Option<i64>, replacement: bool) -> Obj {
    let total: i64 = m.iter().sum();
    let items = m.len() as i64;
    match k {
        None if !replacement => int(m.iter().fold(Int::ONE, |a, n| &a * &Int::from(n + 1))),
        None => {
            let all = (0..=total).map(|i| nc_int(items, Some(i), true));
            all.fold(int(0), |a, b| eval::binop(Kind::Add, &a, &b))
        }
        Some(k) if replacement => nc_int(items, Some(k), true),
        Some(k) if k == 1 || k == total - 1 => int(items),
        Some(k) if k == 0 || k == total => int(1),
        Some(k) => int(combinations(m, k)),
    }
}

/// A row of Stirling numbers: `row[k]` after `n` steps.
fn stirling_row(n: i64, k: i64, factor: impl Fn(i64, i64) -> i64) -> Int {
    // [0, 1] + [0]*(k - 1)
    let len = 2 + (k - 1).max(0) as usize;
    let mut row = vec![Int::ZERO; len];
    row[1] = Int::ONE;
    for i in 2..=n {
        for j in (1..=k.min(i)).rev() {
            let j_ = j as usize;
            row[j_] = &(&row[j_] * &Int::from(factor(i, j))) + &row[j_ - 1];
        }
    }
    match row.get(k as usize) {
        Some(v) if k >= 0 => v.clone(),
        _ => not_ported("a Stirling number of a negative number"),
    }
}

fn stirling1(n: i64, k: i64) -> Int {
    stirling_row(n, k, |i, _| i - 1)
}

fn stirling2(n: i64, k: i64) -> Int {
    stirling_row(n, k, |_, j| j)
}

/// `_eval_stirling1` and `_eval_stirling2`.
fn eval_stirling(n: i64, k: i64, second: bool) -> Int {
    if n == k {
        return Int::ONE;
    }
    if n == 0 || k == 0 {
        return Int::ZERO;
    }
    if second {
        stirling2(n, k)
    } else {
        stirling1(n, k)
    }
}

/// `stirling(n, k, d, kind, signed)`.
fn stirling(mut args: Args) -> Obj {
    let [n, k, d, kind, signed] = args.bind(["n", "k", "d", "kind", "signed"], 2);
    let whole = |o: Option<Obj>| match as_int(&required(o)) {
        Some(i) => small(&i),
        None => value_error("not an integer"),
    };
    let (n, k) = (whole(n), whole(k));
    if n < 0 {
        value_error("n must be nonnegative");
    }
    if k > n {
        return expr(s::zero());
    }
    if let Some(d) = d.filter(Obj::truthy) {
        let d = small_obj(&d);
        return expr(Expr::integer(eval_stirling(n - d + 1, k - d + 1, true)));
    }
    if signed.is_some_and(|v| v.truthy()) {
        let v = eval_stirling(n, k, false);
        return expr(Expr::integer(if (n - k) % 2 == 0 { v } else { -&v }));
    }
    match kind.as_ref().map_or(2, small_obj) {
        1 => expr(Expr::integer(eval_stirling(n, k, false))),
        2 => expr(Expr::integer(eval_stirling(n, k, true))),
        _ => value_error(format!("kind must be 1 or 2, not {k}")),
    }
}

/// `nT(n, k)`: partitions of a number, a set or a multiset.
fn nt(n: &Obj, k: Option<Int>, k_obj: &Obj) -> Obj {
    if let Obj::Int(_) = n {
        match k {
            None if is_none(k_obj) => {
                return function(&format!("{MODULE}partition"), vec![n.clone()]);
            }
            None => not_ported("nT of an integer into this many parts"),
            Some(k) => match function(&format!("{MODULE}_nT"), vec![n.clone(), int(k)]) {
                Obj::Int(i) => return expr(Expr::integer(i)),
                _ => unreachable!("_nT gives an int"),
            },
        }
    }
    let m = if let Obj::Dict(_) = n {
        // len(set(n)) is of its keys
        let keys = list(n);
        if keys.len() <= 1 {
            return nt(&int(keys.len() as i64), k, k_obj);
        }
        histogram(n)
    } else {
        let m = histogram(n);
        if m.len() <= 1 {
            return nt(&int(m.iter().sum::<i64>()), k, k_obj);
        }
        m
    };
    let k = k.as_ref().map(small);
    if k.is_none() && !is_none(k_obj) {
        not_ported("nT into this many parts");
    }
    let total: i64 = m.iter().sum();
    if (k.is_none() && total == 1) || k == Some(1) || k == Some(total) {
        return int(1);
    }
    if k == Some(2) || (total == 2 && k.is_none()) {
        let half = total / 2;
        let count = |i: i64| match nc_multiset(&m, Some(i), false) {
            Obj::Int(i) => i,
            _ => unreachable!("of a multiset"),
        };
        let mut rv = sum((1..=half).map(count));
        if total % 2 == 0 {
            rv = &rv - &divided(&count(half), 2);
        }
        if k.is_none() {
            rv = &rv + &Int::ONE;
        }
        return int(rv);
    }
    if total == m.len() as i64 {
        return expr(match k {
            None => functions::call(C::Bell, vec![Expr::integer(total)]),
            Some(k) if k < 0 => not_ported("nT into this many parts"),
            Some(k) if k > total => s::zero(),
            Some(k) => Expr::integer(eval_stirling(total, k, true)),
        });
    }
    if total > 16 {
        not_ported("nT of a multiset this large");
    }
    let mut count = 0;
    enumerative::enum_all(&m, &mut |state| {
        if k.is_none_or(|k| state.lpart as i64 + 1 == k) {
            count += 1;
        }
    });
    int(count)
}

/// `nD(i, brute, n=None, m=None)`: derangements.
fn nd(mut args: Args) -> Obj {
    let given = |o: Option<Obj>| o.filter(|o| !is_none(o));
    let n = given(args.take("n"));
    let m = given(args.take("m"));
    let [i, _brute] = args.bind(["i", "brute"], 0);
    let i = given(i);
    if [&i, &n, &m].iter().filter(|o| o.is_some()).count() != 1 {
        value_error("enter only 1 of i, n, or m");
    }
    let ok = |o: &Obj| -> i64 {
        match o {
            Obj::Int(v) if v.is_negative() => value_error("value must not be negative"),
            Obj::Int(v) => small(v),
            Obj::Bool(b) => i64::from(*b),
            _ => type_error("expecting integer values"),
        }
    };
    let subfactorial = |n: i64| expr(functions::call(C::Subfactorial, vec![Expr::integer(n)]));
    let zero = || expr(s::zero());
    if let Some(n) = n {
        let n = ok(&n);
        return if n == 0 { zero() } else { subfactorial(n) };
    }
    // the multiplicities of the items
    let counts: Vec<i64> = if let Some(i) = i {
        if matches!(i, Obj::Int(_) | Obj::Bool(_)) {
            type_error("items must be a list or dictionary");
        }
        if !i.truthy() {
            return zero();
        }
        match &i {
            Obj::Dict(d) => {
                let v: Vec<i64> = d.borrow().iter().map(|(_, v)| ok(v)).collect();
                v.into_iter().filter(|v| *v != 0).collect()
            }
            i => histogram(i),
        }
    } else {
        let m = m.expect("one of them");
        match &m {
            Obj::Dict(d) => {
                let mut v = vec![];
                for (i, j) in d.borrow().iter() {
                    let (i, j) = (ok(i), ok(j));
                    if i != 0 {
                        v.extend((0..j).map(|_| i));
                    }
                }
                v
            }
            Obj::Str(_) | Obj::List(_) | Obj::Tuple(_) | Obj::Set(_) | Obj::PyRange(..) => {
                let v: Vec<i64> = list(&m).iter().map(ok).collect();
                v.into_iter().filter(|v| *v != 0).collect()
            }
            _ => type_error("expecting iterable"),
        }
    };
    let Some(&big) = counts.iter().max() else {
        return zero();
    };
    let total: i64 = counts.iter().sum();
    let kinds = counts.len() as i64;
    if big == 1 {
        return subfactorial(kinds);
    }
    if big * 2 > total {
        return zero();
    }
    if total > 400 {
        not_ported("nD of this many items");
    }
    // abs(integrate(exp(-x)*Mul(*[laguerre(i, x)**m ...]), (x, 0, oo)))
    let mut p = vec![Rational::from_int(Int::ONE)];
    for &c in &counts {
        // laguerre(c, x) = sum((-1)**j*binomial(c, j)/j!*x**j)
        let l: Vec<Rational> = (0..=c)
            .map(|j| {
                let b = binomial(c, j);
                Rational::new(if j % 2 == 0 { b } else { -&b }, factorial(j)).expect("j! > 0")
            })
            .collect();
        let mut next = vec![Rational::from_int(Int::ZERO); p.len() + l.len() - 1];
        for (i, a) in p.iter().enumerate() {
            for (j, b) in l.iter().enumerate() {
                next[i + j] = &next[i + j] + &(a * b);
            }
        }
        p = next;
    }
    let mut value = Rational::from_int(Int::ZERO);
    for (i, a) in p.iter().enumerate() {
        value = &value + &(a * &Rational::from_int(factorial(i as i64)));
    }
    expr(Expr::integer(value.numer().abs()))
}

pub(super) fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    let Some(name) = target.strip_prefix(MODULE) else {
        return Err(args);
    };
    if let Some((class @ ("motzkin" | "carmichael"), f)) = name.split_once('.') {
        return static_method(class, f, args);
    }
    let replacement = |o: Option<Obj>| o.is_some_and(|v| v.truthy());
    let count = |o: Option<Obj>| o.filter(|k| !is_none(k)).map(|k| small_obj(&k));
    Ok(match name {
        "nP" => {
            let [n, k, r] = args.bind(["n", "k", "replacement"], 1);
            let (n, k, r) = (required(n), count(k), replacement(r));
            expr(Expr::integer(match as_int(&n) {
                Some(n) => permutations(small(&n), k, r),
                None => multiset_permutations(&histogram(&n), k, r),
            }))
        }
        "nC" => {
            let [n, k, r] = args.bind(["n", "k", "replacement"], 1);
            let (n, k, r) = (required(n), count(k), replacement(r));
            match &n {
                Obj::Int(n) => nc_int(small(n), k, r),
                n => nc_multiset(&histogram(n), k, r),
            }
        }
        "stirling" => stirling(args),
        "_stirling1" | "_stirling2" => {
            let [n, k] = args.bind(["n", "k"], 2).map(|o| small_obj(&required(o)));
            expr(Expr::integer(if name == "_stirling1" {
                stirling1(n, k)
            } else {
                stirling2(n, k)
            }))
        }
        "nT" => {
            let [n, k] = args.bind(["n", "k"], 1);
            let k = k.unwrap_or(Obj::None);
            let ki = match &k {
                Obj::Int(i) => Some(i.clone()),
                _ => None,
            };
            nt(&required(n), ki, &k)
        }
        "nD" => nd(args),
        "_AOP_product" => {
            let m: Vec<i64> = match required(args.bind(["n"], 1).into_iter().next().flatten()) {
                Obj::Tuple(v) => v.iter().map(small_obj).collect(),
                o => not_ported(format!("_AOP_product of a {}", type_name(&o))),
            };
            let item = |i: i64| (int(i), int(combinations(&m, i)));
            super::defaultdict(
                "builtins.int",
                (0..=m.iter().sum::<i64>()).map(item).collect(),
            )
        }
        // (what it gives is a tuple of a class of its own)
        "_multiset_histogram" if matches!(args.pos.as_slice(), [Obj::Dict(_)]) => {
            histogram(&args.pos[0]);
            not_ported("a _MultisetHistogram")
        }
        _ => return Err(args),
    })
}

/// `carmichael.<name>` and `motzkin.<name>`.
fn static_method(class: &str, name: &str, mut args: Args) -> Result<Obj, Args> {
    let warned = |target: &str, args: Args| {
        crate::ctx::warn_deprecated();
        Ok(dispatch::call(
            &dispatch::object(target, false),
            args.pos,
            args.kw,
        ))
    };
    Ok(match (class, name) {
        ("carmichael", "is_perfect_square") => {
            return warned("sympy.ntheory.primetest.is_square", args);
        }
        ("carmichael", "is_prime") => return warned("sympy.ntheory.primetest.isprime", args),
        (
            "carmichael",
            "is_carmichael" | "find_carmichael_numbers_in_range" | "find_first_n_carmichaels",
        ) => return warned(&format!("sympy.ntheory.factor_.{name}"), args),
        ("carmichael", "divides") => {
            let [p, n] = args.bind(["p", "n"], 2).map(required);
            crate::ctx::warn_deprecated();
            let r = eval::binop(Kind::Mod, &n, &p);
            Obj::Bool(py_eq(&r, &int(0)))
        }
        ("motzkin", "is_motzkin") => {
            let [n] = args.bind(["n"], 1).map(required);
            let Some(n) = as_int(&n) else {
                return Ok(Obj::Bool(false));
            };
            if n.is_negative() || n.is_zero() {
                return Ok(Obj::Bool(false));
            }
            let n = small(&n) as f64;
            // (Python's floats, as in SymPy)
            let (mut tn1, mut tn, mut i) = (1.0, 2.0, 3.0);
            while tn < n {
                let a = ((2.0 * i + 1.0) * tn + (3.0 * i - 3.0) * tn1) / (i + 2.0);
                i += 1.0;
                (tn1, tn) = (tn, a);
            }
            Obj::Bool(n == 1.0 || tn == n)
        }
        ("motzkin", "find_motzkin_numbers_in_range") => {
            let [x, y] = args.bind(["x", "y"], 2).map(|o| small_obj(&required(o)));
            if !(0 <= x && x <= y) {
                value_error(
                    "The provided range is not valid. This condition should satisfy x <= y",
                );
            }
            let mut v = vec![];
            if x <= 1 && 1 <= y {
                v.push(int(1));
            }
            v.extend(
                motzkins()
                    .take_while(|n| *n <= y)
                    .filter(|n| *n >= x)
                    .map(int),
            );
            Obj::list(v)
        }
        ("motzkin", "find_first_n_motzkins") => {
            let [n] = args.bind(["n"], 1).map(required);
            let n = match as_int(&n) {
                Some(n) if !n.is_negative() => small(&n),
                _ => value_error("The provided number must be a positive integer"),
            };
            let mut v = vec![int(1)];
            if n >= 1 {
                v.push(int(1));
            }
            v.extend(motzkins().take((n - 2).max(0) as usize).map(int));
            Obj::list(v)
        }
        ("motzkin", "eval") => {
            let [n] = args.bind(["n"], 1).map(required);
            let whole = match &n {
                Obj::Expr(e) if e.is_Rational() => (e.q() == Int::ONE).then(|| e.p()),
                n => as_int(n),
            };
            match whole {
                Some(n) if !n.is_negative() => {
                    expr(functions::call(C::Motzkin, vec![Expr::integer(n)]))
                }
                _ => value_error("The provided number must be a positive integer"),
            }
        }
        _ => return Err(args),
    })
}

/// 2, 4, 9, 21, ... by `motzkin`'s recurrence in floats.
fn motzkins() -> impl Iterator<Item = i64> {
    let (mut tn1, mut tn, mut i) = (1i64, 2i64, 3i64);
    std::iter::from_fn(move || {
        let now = tn;
        let a = i128::from(2 * i + 1) * i128::from(tn) + i128::from(3 * i - 3) * i128::from(tn1);
        if a > 1 << 53 {
            not_ported("Motzkin numbers of this size");
        }
        let a = a as f64 / (i + 2) as f64;
        i += 1;
        (tn1, tn) = (tn, a as i64);
        Some(now)
    })
}

pub(super) fn method(o: &Obj, name: &str, args: Args) -> Result<Obj, Args> {
    if let Obj::Entry(e) = o {
        for (cls, class) in [(C::Motzkin, "motzkin"), (C::Carmichael, "carmichael")] {
            if e.target == CLASSES[cls as usize].path {
                return static_method(class, name, args);
            }
        }
    }
    Err(args)
}
