//! The counting functions of `sympy.functions.combinatorial.numbers`
//! (`nP`, `nC`, `nT`, `nD`, `stirling`), and the static methods of its
//! `motzkin` and `carmichael` classes.
//!
//! They give Python ints and SymPy `Integer`s, depending on the path taken:
//! that is what a [`Count`] keeps.

use rsympy_num::HashMap;

use rsympy_num::Int;

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, check_hashable, index, py_eq, type_error, type_name};
use crate::parsing::instance::Inst;
use crate::parsing::objects::facts::default_dict;
use crate::parsing::protocol::ObjectArea;
use crate::parsing::pyobj::Obj;

use super::enumerative;

pub(crate) static OBJECTS: ObjectArea = ObjectArea {
    prefix: "sympy.functions.combinatorial.numbers.",
    function,
    ..ObjectArea::NONE
};

const HISTOGRAM: &str = "sympy.functions.combinatorial.numbers._MultisetHistogram";

/// A number, and whether it is an `Integer` (not a Python int).
#[derive(Clone, Debug)]
struct Count(Int, bool);

impl Count {
    fn int(n: impl Into<Int>) -> Count {
        Count(n.into(), false)
    }

    fn expr(n: impl Into<Int>) -> Count {
        Count(n.into(), true)
    }

    fn plus(&self, o: &Count) -> Count {
        Count(&self.0 + &o.0, self.1 || o.1)
    }

    fn obj(self) -> Obj {
        if self.1 {
            Obj::Expr(Expr::integer(self.0))
        } else {
            Obj::Int(self.0)
        }
    }
}

/// `sum(counts)`.
fn sum(counts: impl IntoIterator<Item = Count>) -> Count {
    let counts = counts.into_iter();
    counts.fold(Count::int(0), |a, b| a.plus(&b))
}

/// What is counted.
enum Items {
    /// `n` different (or, for `nT`, equal) items.
    Number(Count),
    /// How often each item is there: a `_MultisetHistogram` without its
    /// last two entries.
    Multiset(Vec<i64>),
}

fn value_error(m: &str) -> ! {
    raise(ErrorKind::ValueError, m)
}

/// `isinstance(o, SYMPY_INTS)`, which an Integer is not.
fn python_int(o: &Obj) -> Option<Count> {
    whole(o).filter(|_| !matches!(o, Obj::Expr(_)))
}

/// An int or an Integer.
fn whole(o: &Obj) -> Option<Count> {
    match o {
        Obj::Int(i) => Some(Count(i.clone(), false)),
        Obj::Bool(b) => Some(Count::int(i64::from(*b))),
        Obj::Expr(e) if e.is_Integer() => Some(Count(e.p(), true)),
        _ => None,
    }
}

/// `as_int(o)`.
fn as_int(o: &Obj) -> Int {
    index(o).unwrap_or_else(|| crate::parsing::routes::not_an_integer(o))
}

fn small(n: &Int) -> i64 {
    match n.as_i64() {
        Some(i) if i.unsigned_abs() < 1 << 20 => i,
        _ => not_ported("counting with numbers of this size"),
    }
}

/// `k`, `None` or an int.
fn size(k: Option<Obj>) -> Option<i64> {
    let k = k.filter(|k| !matches!(k, Obj::None))?;
    match whole(&k) {
        Some(k) => Some(small(&k.0)),
        None => not_ported(format!("a {} as the number of items", type_name(&k))),
    }
}

/// `_multiset_histogram(n)`, the counts in the order of first appearance.
/// (SymPy's have the order of a set, which no count depends on.)
fn histogram(n: &Obj) -> Vec<i64> {
    if let Obj::Inst(i) = n
        && i.is(HISTOGRAM)
    {
        let mut v: Vec<i64> = i.args().iter().map(|o| small(&as_int(o))).collect();
        v.truncate(v.len() - 2);
        return v;
    }
    if let Obj::Dict(d) = n {
        let counts = d.borrow();
        let count = |v: &Obj| match v {
            Obj::Int(i) if !i.is_negative() => small(i),
            Obj::Bool(b) => i64::from(*b),
            _ => value_error(""),
        };
        let counts: Vec<i64> = counts.iter().map(|(_, v)| count(v)).collect();
        return counts.into_iter().filter(|&v| v > 0).collect();
    }
    grouped(&dispatch::iterate(n))
}

/// How often each different item appears.
fn grouped(items: &[Obj]) -> Vec<i64> {
    let mut seen: Vec<(&Obj, i64)> = Vec::new();
    for o in items {
        check_hashable(o);
        match seen.iter_mut().find(|(x, _)| py_eq(x, o)) {
            Some((_, n)) => *n += 1,
            None => seen.push((o, 1)),
        }
    }
    seen.into_iter().map(|(_, n)| n).collect()
}

fn factorial(n: i64) -> Int {
    crate::functions::factorials::math_factorial(&Int::from(n))
}

/// `binomial(n, k)` for ints.
fn binomial(n: &Int, k: i64) -> Int {
    crate::functions::factorials::binomial(&Expr::integer(n.clone()), &Expr::integer(k)).p()
}

fn power(b: i64, e: i64) -> Int {
    if e < 0 {
        not_ported("a negative number of items");
    }
    Int::from(b).pow(e as u64)
}

/// `nP(n, k, replacement)`.
fn n_p(n: &Obj, k: Option<i64>, replacement: bool) -> Count {
    let items = match index(n) {
        Some(n) => Items::Number(Count(n, true)),
        None => Items::Multiset(histogram(n)),
    };
    let all = match &items {
        Items::Number(n) => small(&n.0),
        Items::Multiset(m) => m.iter().sum(),
    };
    let mut memo = HashMap::default();
    let one = |k: i64, memo: &mut HashMap<_, Int>| match &items {
        _ if k == 0 => Int::ONE,
        // (a power that is a float below 1, or 1)
        _ if k < 0 && replacement && all >= 1 => {
            let n = match &items {
                Items::Number(_) => all,
                Items::Multiset(m) => m.len() as i64,
            };
            Int::from(i64::from(n == 1))
        }
        // (an empty product)
        Items::Number(_) if k < 0 && all >= 0 => Int::ONE,
        // (its recursion ends without an arrangement)
        Items::Multiset(_) if k < 0 && !replacement => Int::ZERO,
        _ if k < 0 || all < 0 => not_ported("nP of a negative number"),
        Items::Number(_) if replacement => power(all, k),
        Items::Multiset(m) if replacement => power(m.len() as i64, k),
        _ if k > all => Int::ZERO,
        Items::Number(_) => (all - k + 1..=all).fold(Int::ONE, |a, i| &a * &Int::from(i)),
        Items::Multiset(m) => {
            let mut m = m.clone();
            m.sort_unstable();
            arrangements(m, k, memo)
        }
    };
    Count::expr(match k {
        Some(k) => one(k, &mut memo),
        None => (0..=all).fold(Int::ZERO, |a, k| &a + &one(k, &mut memo)),
    })
}

/// The arrangements of `k` items of a multiset, with sorted counts.
fn arrangements(m: Vec<i64>, k: i64, memo: &mut HashMap<(Vec<i64>, i64), Int>) -> Int {
    if k == 0 {
        return Int::ONE;
    }
    if k == m.iter().sum() {
        let same = m.iter().fold(Int::ONE, |a, &i| &a * &factorial(i));
        return factorial(k).floor_div(&same).expect("not zero");
    }
    if k == 1 {
        return Int::from(m.len() as i64);
    }
    let key = (m, k);
    if let Some(v) = memo.get(&key) {
        return v.clone();
    }
    let m = &key.0;
    let mut total = Int::ZERO;
    let mut i = 0;
    while i < m.len() {
        // (equal counts give equal numbers)
        let same = m[i..].iter().take_while(|&&c| c == m[i]).count();
        let mut rest = m.clone();
        rest[i] -= 1;
        if rest[i] == 0 {
            rest.remove(i);
        }
        total = &total + &(&Int::from(same as i64) * &arrangements(rest, k - 1, memo));
        i += same;
    }
    memo.insert(key, total.clone());
    total
}

/// `_AOP_product(n)`: the coefficients of the product of
/// `1 + x + ... + x**ni`.
fn aop_product(n: &[i64]) -> Vec<Int> {
    let ord: i64 = n.iter().sum();
    let need = ((ord + 2) / 2) as usize;
    let mut n = n.to_vec();
    let Some(last) = n.pop() else {
        raise(ErrorKind::IndexError, "pop from empty list");
    };
    let mut rv = vec![Int::ONE; (last + 1).max(0) as usize];
    rv.resize(need, Int::ZERO);
    while let Some(ni) = n.pop() {
        let top = ni as usize + 1;
        let was = rv.clone();
        for i in 1..need {
            rv[i] = &rv[i] + &rv[i - 1];
            if i >= top {
                rv[i] = &rv[i] - &was[i - top];
            }
        }
    }
    let rev: Vec<Int> = rv.iter().rev().cloned().collect();
    if ord % 2 == 0 {
        rv.pop();
    }
    rv.extend(rev);
    rv
}

/// `nC(n, k, replacement)`.
fn n_c(items: &Items, k: Option<i64>, replacement: bool) -> Count {
    match items {
        Items::Number(n) => {
            let Some(k) = k else {
                let top = small(&n.0);
                if !replacement {
                    return Count(power(2, top), n.1);
                }
                return sum((0..=top).map(|i| n_c(items, Some(i), true)));
            };
            if k < 0 {
                value_error("k cannot be negative");
            }
            let n = if replacement {
                &n.0 + &Int::from(k - 1)
            } else {
                n.0.clone()
            };
            Count::expr(binomial(&n, k))
        }
        Items::Multiset(m) => {
            let all: i64 = m.iter().sum();
            let kinds = m.len() as i64;
            match k {
                None if !replacement => {
                    Count::int(m.iter().fold(Int::ONE, |a, i| &a * &Int::from(i + 1)))
                }
                None => sum((0..=all).map(|i| n_c(items, Some(i), true))),
                Some(k) if replacement => n_c(&Items::Number(Count::int(kinds)), Some(k), true),
                Some(k) if k == 1 || k == all - 1 => Count::int(kinds),
                Some(k) if k == 0 || k == all => Count::int(1),
                // (a defaultdict)
                Some(k) => {
                    let row = aop_product(m);
                    let place = usize::try_from(k).ok();
                    Count::int(place.and_then(|k| row.get(k).cloned()).unwrap_or(Int::ZERO))
                }
            }
        }
    }
}

/// `_stirling1(n, k)` or `_stirling2(n, k)`: the triangle's row by row.
fn stirling_row(kind: i64, n: i64, k: i64) -> Int {
    if n > 1 << 12 || k < 0 {
        not_ported("Stirling numbers of this size");
    }
    let mut row = vec![Int::ZERO, Int::ONE];
    row.resize(k as usize + 1, Int::ZERO);
    for i in 2..=n {
        for j in (1..=k.min(i)).rev() {
            let by = Int::from(if kind == 1 { i - 1 } else { j });
            let j = j as usize;
            row[j] = &(&by * &row[j]) + &row[j - 1];
        }
    }
    row[k as usize].clone()
}

/// `_eval_stirling1(n, k)` or `_eval_stirling2(n, k)`.
fn eval_stirling(kind: i64, n: i64, k: i64) -> Int {
    if n == k {
        return Int::ONE;
    }
    if n == 0 || k == 0 {
        return Int::ZERO;
    }
    // (k is negative for stirling(n, k, d) with a large d)
    if n > 0 && k < 0 {
        // row[k] of `[0, 1] + [0]*(k - 1)`, after the special values of
        // kind 1: a product with binomial(1, 3) or binomial(2, 4)
        return match k {
            _ if kind == 1 && (k == n - 2 || k == n - 3) => Int::ZERO,
            -1 => Int::ONE,
            -2 => Int::ZERO,
            _ => raise(ErrorKind::IndexError, "list index out of range"),
        };
    }
    if k < 0 && k != n - 1 {
        not_ported("Stirling numbers of negative numbers");
    }
    stirling_row(kind, n, k)
}

/// `nT(n, k)`.
fn n_t(n: &Obj, k: Option<Obj>) -> Count {
    let k = k.filter(|k| !matches!(k, Obj::None));
    if let Some(n) = python_int(n) {
        match &k {
            None => return Count::expr(partition(&n.0)),
            Some(k) => {
                if let Some(k) = python_int(k) {
                    let v = crate::parsing::routes_misc::partitions_into(small(&n.0), small(&k.0));
                    return Count::expr(v);
                }
            }
        }
    }
    let m = if matches!(n, Obj::Inst(i) if i.is(HISTOGRAM)) {
        histogram(n)
    } else {
        let items = dispatch::iterate(n);
        let kinds = grouped(&items).len();
        if kinds <= 1 {
            return n_t(&Obj::Int(Int::from(items.len() as i64)), k);
        }
        if kinds == items.len() {
            // (a dict too: its counts do not matter to SymPy)
            vec![1; kinds]
        } else {
            histogram(n)
        }
    };
    let all: i64 = m.iter().sum();
    let k = size(k);
    if k.is_none() && all == 1 || k == Some(1) || k == Some(all) {
        return Count::int(1);
    }
    let kinds = m.len() as i64;
    if k == Some(2) || all == 2 && k.is_none() {
        let half = all.div_euclid(2);
        let m = Items::Multiset(m);
        let mut rv = sum((1..=half).map(|i| n_c(&m, Some(i), false)));
        if all % 2 == 0 {
            let Count(both, _) = n_c(&m, Some(half), false);
            rv.0 = &rv.0 - &both.floor_div(&Int::from(2)).expect("not zero");
        }
        return if k.is_none() {
            rv.plus(&Count::int(1))
        } else {
            rv
        };
    }
    if all == kinds {
        return Count::expr(match k {
            None => crate::functions::call(C::Bell, vec![Expr::integer(all)]).p(),
            Some(k) => stirling(all, k, None, 2, false),
        });
    }
    Count::int(match k {
        None => enumerative::count_partitions(&m),
        Some(k) => {
            let mut total = 0;
            let range = enumerative::Which::Range(k - 1, k);
            enumerative::visit(range, &m, &mut |_| total += 1);
            Int::from(total)
        }
    })
}

fn partition(n: &Int) -> Int {
    crate::functions::call(C::Partition, vec![Expr::integer(n.clone())]).p()
}

/// `stirling(n, k, d, kind, signed)`.
fn stirling(n: i64, k: i64, d: Option<i64>, kind: i64, signed: bool) -> Int {
    if n < 0 {
        value_error("n must be nonnegative");
    }
    if k > n {
        return Int::ZERO;
    }
    if let Some(d) = d.filter(|&d| d != 0) {
        return eval_stirling(2, n - d + 1, k - d + 1);
    }
    if signed {
        let v = eval_stirling(1, n, k);
        return if (n - k) % 2 == 0 { v } else { -v };
    }
    if kind != 1 && kind != 2 {
        value_error(&format!("kind must be 1 or 2, not {k}"));
    }
    eval_stirling(kind, n, k)
}

/// `nD(i, brute, n, m)`.
fn n_d(i: Option<Obj>, n: Option<Obj>, m: Option<Obj>) -> Int {
    /// `ok(x)`.
    fn ok(o: &Obj) -> i64 {
        let Some(n) = whole(o) else {
            type_error("expecting integer values");
        };
        if n.0.is_negative() {
            value_error("value must not be negative");
        }
        small(&n.0)
    }
    let given = [&i, &n, &m].iter().filter(|o| o.is_some()).count();
    if given != 1 {
        value_error("enter only 1 of i, n, or m");
    }
    // the sizes of the groups of equal items, and how many have each
    let counts: Vec<(i64, i64)> = if let Some(i) = i {
        if whole(&i).is_some() {
            type_error("items must be a list or dictionary");
        }
        let sizes: Vec<i64> = match &i {
            Obj::Dict(d) => d.borrow().iter().map(|(_, v)| ok(v)).collect(),
            i => grouped(&dispatch::iterate(i)),
        };
        sizes.into_iter().map(|s| (s, 1)).collect()
    } else if let Some(n) = n {
        vec![(1, ok(&n))]
    } else {
        match m.expect("one is given") {
            Obj::Dict(d) => d.borrow().iter().map(|(i, j)| (ok(i), ok(j))).collect(),
            m @ (Obj::Int(_) | Obj::Float(_) | Obj::Bool(_)) => {
                type_error(format!("expecting iterable, not {m:?}"))
            }
            m => dispatch::iterate(&m).iter().map(|i| (ok(i), 1)).collect(),
        }
    };
    let counts: Vec<(i64, i64)> = counts.into_iter().filter(|(a, b)| a * b > 0).collect();
    if counts.is_empty() {
        return Int::ZERO;
    }
    derangements(&counts)
}

/// `abs(integrate(exp(-x)*Mul(*[laguerre(i, x)**m for i, m in counts]), (x, 0, oo)))`,
/// which also is what SymPy's shortcuts and its enumeration give.
fn derangements(counts: &[(i64, i64)]) -> Int {
    let mut poly = vec![Int::ONE];
    let mut scale = Int::ONE;
    for &(i, m) in counts {
        // i! laguerre(i, x)
        let top = factorial(i);
        let own: Vec<Int> = (0..=i)
            .map(|j| {
                let c =
                    &binomial(&Int::from(i), j) * &top.floor_div(&factorial(j)).expect("not zero");
                if j % 2 == 0 { c } else { -c }
            })
            .collect();
        for _ in 0..m {
            let mut next = vec![Int::ZERO; poly.len() + own.len() - 1];
            for (a, x) in poly.iter().enumerate() {
                for (b, y) in own.iter().enumerate() {
                    next[a + b] = &next[a + b] + &(x * y);
                }
            }
            poly = next;
            scale = &scale * &top;
        }
    }
    let mut total = Int::ZERO;
    let mut fact = Int::ONE;
    for (k, c) in poly.iter().enumerate() {
        if k > 0 {
            fact = &fact * &Int::from(k as i64);
        }
        total = &total + &(c * &fact);
    }
    total.abs().floor_div(&scale).expect("not zero")
}

fn flag(o: Option<Obj>) -> bool {
    o.is_some_and(|o| o.truthy())
}

fn required(o: Option<Obj>) -> Obj {
    o.expect("a required argument")
}

fn function(path: &str, args: &mut Args) -> Option<Obj> {
    Some(match path.rsplit('.').next()? {
        "_multiset_histogram" => {
            let n = required(args.bind(["n"], 1)[0].take());
            let v = histogram(&n);
            if !matches!(n, Obj::Dict(_)) && v.iter().any(|&i| i != v[0]) {
                crate::error::needs_set_order("the order of a set");
            }
            let last = [v.len() as i64, v.iter().sum()];
            let v = v.into_iter().chain(last).map(|i| Obj::Int(Int::from(i)));
            Obj::Inst(Inst::with_base(HISTOGRAM, Obj::tuple(v.collect())))
        }
        name @ ("nP" | "_nP") => {
            let [n, k, replacement] = args.bind(["n", "k", "replacement"], 1);
            let n = required(n);
            let v = n_p(&n, size(k), flag(replacement));
            if name == "nP" {
                v.obj()
            } else {
                not_ported("_nP, which keeps Python ints")
            }
        }
        "_AOP_product" => {
            let [n] = args.bind(["n"], 1);
            let n: Vec<i64> = dispatch::iterate(&required(n))
                .iter()
                .map(|o| small(&as_int(o)))
                .collect();
            let row = aop_product(&n).into_iter().enumerate();
            default_dict(
                "int",
                row.map(|(i, c)| (Obj::Int(Int::from(i as i64)), Obj::Int(c)))
                    .collect(),
            )
        }
        "nC" => {
            let [n, k, replacement] = args.bind(["n", "k", "replacement"], 1);
            let n = required(n);
            let items = match python_int(&n) {
                Some(n) => Items::Number(n),
                None => Items::Multiset(histogram(&n)),
            };
            n_c(&items, size(k), flag(replacement)).obj()
        }
        "nT" => {
            let [n, k] = args.bind(["n", "k"], 1);
            n_t(&required(n), k).obj()
        }
        "nD" => {
            let given = |o: Option<Obj>| o.filter(|o| !matches!(o, Obj::None));
            let (n, m) = (given(args.take("n")), given(args.take("m")));
            let [i, _brute] = args.bind(["i", "brute"], 0);
            Count::expr(n_d(given(i), n, m)).obj()
        }
        "stirling" => {
            let [n, k, d, kind, signed] = args.bind(["n", "k", "d", "kind", "signed"], 2);
            let [n, k] = [n, k].map(|o| small(&as_int(&required(o))));
            let kind = kind.map_or(2, |k| small(&as_int(&k)));
            Count::expr(stirling(n, k, size(d), kind, flag(signed))).obj()
        }
        name @ ("_stirling1" | "_stirling2") => {
            let [n, k] = args
                .bind(["n", "k"], 2)
                .map(|o| small(&as_int(&required(o))));
            let kind = if name == "_stirling1" { 1 } else { 2 };
            Count::expr(stirling_row(kind, n, k)).obj()
        }
        _ => return None,
    })
}

// ---------------------------------------------------------------------------
// motzkin and carmichael

const NOT_POSITIVE: &str = "The provided number must be a positive integer";

/// `((2*i + 1)*tn + (3*i - 3)*tn1)/(i + 2)`, a Python float.
fn next_motzkin(i: i64, tn: &Int, tn1: &Int) -> f64 {
    let top = &(&Int::from(2 * i + 1) * tn) + &(&Int::from(3 * i - 3) * tn1);
    match dispatch::binary("/", &Obj::Int(top), &Obj::Int(Int::from(i + 2))) {
        Obj::Float(x) => x,
        _ => not_ported("a Motzkin number of this size"),
    }
}

/// `int(x)`.
fn truncated(x: f64) -> Int {
    let int = dispatch::object("builtins.int", true);
    match dispatch::call(&int, vec![Obj::Float(x)], vec![]) {
        Obj::Int(i) => i,
        _ => unreachable!("int gives an int"),
    }
}

fn list(v: Vec<Int>) -> Obj {
    Obj::list(v.into_iter().map(Obj::Int).collect())
}

/// `motzkin.is_motzkin(n)`.
fn is_motzkin(n: &Int) -> bool {
    if !n.is_positive() {
        return false;
    }
    let Some(n) = n.as_i64().filter(|n| *n < 1 << 53) else {
        not_ported("is_motzkin of a number of this size");
    };
    // (the numbers become floats, which are exact up to here)
    let (mut tn1, mut tn, mut i) = (Int::ONE, Int::from(2), 3);
    while tn < n {
        let a = truncated(next_motzkin(i, &tn, &tn1));
        i += 1;
        tn1 = std::mem::replace(&mut tn, a);
    }
    n == 1 || tn == n
}

/// `cls.name(*args)` for the static methods of these two classes.
pub(in crate::parsing) fn class_method(cls: &str, name: &str, args: &mut Args) -> Option<Obj> {
    let nt = |name: &str, args: &mut Args| {
        let f = dispatch::object(&format!("sympy.ntheory.{name}"), false);
        dispatch::call(
            &f,
            std::mem::take(&mut args.pos),
            std::mem::take(&mut args.kw),
        )
    };
    Some(match (cls, name) {
        (
            "carmichael",
            "is_carmichael" | "find_carmichael_numbers_in_range" | "find_first_n_carmichaels",
        ) => {
            crate::ctx::warn_deprecated();
            nt(&format!("factor_.{name}"), args)
        }
        ("carmichael", "is_prime") => {
            crate::ctx::warn_deprecated();
            nt("primetest.isprime", args)
        }
        ("carmichael", "is_perfect_square") => {
            crate::ctx::warn_deprecated();
            nt("primetest.is_square", args)
        }
        ("carmichael", "divides") => {
            crate::ctx::warn_deprecated();
            let [p, n] = args.bind(["p", "n"], 2).map(required);
            Obj::Bool(py_eq(&dispatch::binary("%", &n, &p), &Obj::Int(Int::ZERO)))
        }
        ("motzkin", "is_motzkin") => {
            let [n] = args.bind(["n"], 1).map(required);
            Obj::Bool(index(&n).is_some_and(|n| is_motzkin(&n)))
        }
        ("motzkin", "find_motzkin_numbers_in_range") => {
            let [x, y] = args.bind(["x", "y"], 2).map(|o| {
                let o = required(o);
                index(&o).unwrap_or_else(|| not_ported(format!("a range from a {}", type_name(&o))))
            });
            if x.is_negative() || x > y {
                value_error(
                    "The provided range is not valid. This condition should satisfy x <= y",
                );
            }
            let mut found = Vec::new();
            if x <= Int::ONE && Int::ONE <= y {
                found.push(Int::ONE);
            }
            let (mut tn1, mut tn, mut i) = (Int::ONE, Int::from(2), 3);
            while tn <= y {
                if tn >= x {
                    found.push(tn.clone());
                }
                let a = truncated(next_motzkin(i, &tn, &tn1));
                i += 1;
                tn1 = std::mem::replace(&mut tn, a);
            }
            list(found)
        }
        ("motzkin", "find_first_n_motzkins") => {
            let [n] = args.bind(["n"], 1).map(required);
            let n = index(&n).unwrap_or_else(|| value_error(NOT_POSITIVE));
            if n.is_negative() {
                value_error(NOT_POSITIVE);
            }
            let n = small(&n);
            let mut found = vec![Int::ONE];
            if n >= 1 {
                found.push(Int::ONE);
            }
            let (mut tn1, mut tn) = (Int::ONE, Int::from(2));
            for i in 3..=n {
                found.push(tn.clone());
                let a = truncated(next_motzkin(i, &tn, &tn1));
                tn1 = std::mem::replace(&mut tn, a);
            }
            list(found)
        }
        ("motzkin", "eval") => {
            let [n] = args.bind(["n"], 1).map(required);
            let n = index(&n).filter(|n| !n.is_negative());
            let n = Expr::integer(n.unwrap_or_else(|| value_error(NOT_POSITIVE)));
            Obj::Expr(crate::functions::call(C::Motzkin, vec![n]))
        }
        _ => return None,
    })
}
