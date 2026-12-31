//! `sympy.ntheory.generate`: `Sieve` objects other than `sympy.sieve`,
//! whose lists of numbers grow, and `cycle_length`.

use std::cell::Cell;
use std::rc::Rc;

use crate::error::{ErrorKind, not_ported, raise};

use super::super::eval::{self, Args, index, py_eq};
use super::super::instance::Instance;
use super::super::objects::ARRAY;
use super::super::pyobj::{Obj, PyIter};
use super::super::routes::{flag, given};
use super::{int, required};

pub(super) const SIEVE: &str = "sympy.ntheory.generate.Sieve";
const CYCLE_LENGTH: &str = "sympy.ntheory.generate.cycle_length";

pub(super) const CLASSES: &[&str] = &[SIEVE];

fn number(o: &Obj) -> i64 {
    match index(o).and_then(|i| i.as_i64()) {
        Some(i) => i,
        None => not_ported("a Sieve with this number"),
    }
}

fn array(typecode: &str, v: Vec<i64>) -> Obj {
    let typecode = vec![("typecode", Obj::str(typecode))];
    let v = Obj::list(v.into_iter().map(int).collect());
    Obj::Inst(Instance::new(ARRAY, v, typecode))
}

/// The numbers in an attribute that is an array.
fn numbers(sieve: &Instance, name: &str) -> Vec<i64> {
    let Obj::Inst(a) = sieve.get(name) else {
        not_ported("a Sieve with another kind of list");
    };
    super::super::dispatch::iterate(&a.base())
        .iter()
        .map(number)
        .collect()
}

fn new(mut args: Args) -> Obj {
    let [interval] = args.bind(["sieve_interval"], 0);
    let interval = interval.map_or(1_000_000, |o| number(&o));
    if interval <= 0 {
        raise(
            ErrorKind::ValueError,
            "sieve_interval should be a positive integer",
        );
    }
    Obj::Inst(Instance::new(
        SIEVE,
        Obj::None,
        vec![
            ("_n", int(6)),
            ("_list", array("L", vec![2, 3, 5, 7, 11, 13])),
            ("_tlist", array("L", vec![0, 1, 1, 2, 2, 4])),
            ("_mlist", array("i", vec![0, 1, -1, -1, 0, -1])),
            ("sieve_interval", int(interval)),
        ],
    ))
}

/// `_primerange(a, b)`: the primes from the even number `a` on, below `b`,
/// found with the primes in `known`.
fn sieved(known: &[i64], interval: i64, mut a: i64, mut b: i64) -> Vec<i64> {
    let mut out = vec![];
    // (odd numbers only)
    if b % 2 != 0 {
        b -= 1;
    }
    while a < b {
        let size = interval.min((b - a) / 2);
        let mut block = vec![true; size as usize];
        let top = ((a + 2 * size + 1) as f64).sqrt();
        let end = known.partition_point(|p| *p as f64 <= top);
        for p in known.iter().take(end).skip(1) {
            rsympy_num::limit::tick();
            let start = (-(a + 1 + p)).div_euclid(2).rem_euclid(*p);
            for t in (start..size).step_by(*p as usize) {
                block[t as usize] = false;
            }
        }
        let primes = block.iter().enumerate().filter(|(_, p)| **p);
        rsympy_num::limit::tick();
        out.extend(primes.map(|(i, _)| a + 2 * i as i64 + 1));
        a += 2 * size;
    }
    out
}

/// `extend(n)`: all primes up to `n`.
fn extend(sieve: &Instance, n: i64) {
    let interval = number(&sieve.get("sieve_interval"));
    let mut list = numbers(sieve, "_list");
    let mut num = list.last().expect("it is never empty") + 1;
    if n < num {
        return;
    }
    let mut num2 = num * num;
    while num2 <= n {
        let more = sieved(&list, interval, num, num2);
        list.extend(more);
        (num, num2) = (num2, num2 * num2);
    }
    let more = sieved(&list, interval, num, n + 1);
    list.extend(more);
    sieve.set("_list", array("L", list));
}

/// `extend_to_no(i)`: at least `i` primes.
fn extend_to_no(sieve: &Instance, i: i64) {
    loop {
        let list = numbers(sieve, "_list");
        if list.len() as i64 >= i {
            return;
        }
        let last = *list.last().expect("it is never empty");
        extend(sieve, (last as f64 * 1.5) as i64);
    }
}

/// `_as_int_ceiling(a)`.
fn ceiling(o: &Obj) -> i64 {
    match o {
        Obj::Float(x) => x.ceil() as i64,
        o => number(o),
    }
}

fn starts_at_1() -> ! {
    raise(ErrorKind::IndexError, "Sieve indices start at 1.")
}

fn item(sieve: &Instance, i: &Obj) -> Obj {
    if let Obj::Slice(s) = i {
        let (start, stop, step) = &**s;
        extend_to_no(sieve, number(stop));
        let start = if matches!(start, Obj::None) {
            0
        } else {
            number(start)
        };
        if start < 1 {
            starts_at_1();
        }
        let Obj::Inst(list) = sieve.get("_list") else {
            unreachable!("it was just read");
        };
        let part = Obj::Slice(Rc::new((
            int(start - 1),
            int(number(stop) - 1),
            step.clone(),
        )));
        let v = eval::subscript(&list.base(), &part);
        return Obj::Inst(Instance::new(ARRAY, v, vec![("typecode", Obj::str("L"))]));
    }
    let n = number(i);
    if n < 1 {
        starts_at_1();
    }
    extend_to_no(sieve, n);
    int(numbers(sieve, "_list")[n as usize - 1])
}

/// `search(n)`: the places of the primes around `n`.
fn search(sieve: &Instance, n: &Obj) -> (i64, i64) {
    let (test, n) = (ceiling(n), number(n));
    if n < 2 {
        raise(
            ErrorKind::ValueError,
            format!("n should be >= 2 but got: {n}"),
        );
    }
    extend(sieve, n);
    let list = numbers(sieve, "_list");
    let b = list.partition_point(|p| *p <= n);
    let b1 = b as i64;
    if list[b - 1] == test {
        (b1, b1)
    } else {
        (b1, b1 + 1)
    }
}

/// An iterator over what `f` makes when the first item is asked for.
fn later(f: impl FnOnce() -> Vec<i64> + 'static) -> Obj {
    let mut f = Some(f);
    let mut items = vec![].into_iter();
    Obj::Iter(Rc::new(PyIter::new(std::iter::from_fn(move || {
        if let Some(f) = f.take() {
            items = f().into_iter();
        }
        items.next().map(int)
    }))))
}

/// `totientrange` and `mobiusrange` both start with this.
fn small_range(a: &Obj, b: &Obj) -> std::ops::Range<i64> {
    ceiling(a).max(1)..ceiling(b)
}

pub(super) fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    match target {
        SIEVE => Ok(new(args)),
        CYCLE_LENGTH => {
            let [f, x0, nmax, values] = args.bind(["f", "x0", "nmax", "values"], 2);
            let nmax = given(nmax).filter(Obj::truthy).map_or(0, |n| number(&n));
            Ok(cycle_length(
                &required(f),
                &required(x0),
                nmax,
                flag(values, false),
            ))
        }
        _ => Err(args),
    }
}

/// `cycle_length(f, x0, nmax, values)`: Brent's search for a cycle in
/// `x0, f(x0), f(f(x0)), ...`.
fn cycle_length(f: &Obj, x0: &Obj, nmax: i64, values: bool) -> Obj {
    enum Next {
        Start,
        Step,
        End,
    }
    let (f, x0) = (f.clone(), x0.clone());
    let next = move |x: &Obj| eval::call(&f, vec![x.clone()], vec![]);
    let (mut power, mut lam, mut i) = (1i64, 1i64, 1i64);
    let (mut tortoise, mut hare) = (x0.clone(), Obj::None);
    let mut state = Next::Start;
    Obj::Iter(Rc::new(PyIter::new(std::iter::from_fn(move || {
        loop {
            match state {
                Next::Start => {
                    hare = next(&x0);
                    state = Next::Step;
                    if values {
                        return Some(tortoise.clone());
                    }
                }
                Next::Step if !py_eq(&tortoise, &hare) && (nmax == 0 || i < nmax) => {
                    i += 1;
                    if power == lam {
                        tortoise = hare.clone();
                        power *= 2;
                        lam = 0;
                    }
                    let old = std::mem::replace(&mut hare, Obj::None);
                    hare = next(&old);
                    lam += 1;
                    if values {
                        return Some(old);
                    }
                }
                Next::Step => {
                    state = Next::End;
                    if values {
                        return None;
                    }
                    if nmax != 0 && i == nmax {
                        return Some(Obj::tuple(vec![int(nmax), Obj::None]));
                    }
                    // the distance to the first repeated value
                    let mut mu = 0;
                    (tortoise, hare) = (x0.clone(), x0.clone());
                    for _ in 0..lam {
                        hare = next(&hare);
                    }
                    while !py_eq(&tortoise, &hare) {
                        tortoise = next(&tortoise);
                        hare = next(&hare);
                        mu += 1;
                    }
                    return Some(Obj::tuple(vec![int(lam), int(mu)]));
                }
                Next::End => return None,
            }
        }
    }))))
}

thread_local! {
    /// What of `sympy.sieve` can be seen: how far `extend` and the like have
    /// made it grow. (The primes that rsympy works with are kept elsewhere.)
    static SHARED: Rc<Instance> = match new(Args::new(vec![], vec![])) {
        Obj::Inst(i) => i,
        _ => unreachable!("it makes an instance"),
    };
}

thread_local! {
    /// Whether something that uses `sympy.sieve` may have run since `_reset()`:
    /// it does not say how far it made the sieve grow.
    static USED: Cell<bool> = const { Cell::new(true) };
}

pub(in crate::parsing) fn used() {
    USED.set(true);
}

/// `sympy.sieve.extend(n)`, for a call that does that.
pub(in crate::parsing) fn grow(n: i64) {
    if n <= 1_000_000 {
        SHARED.with(|s| extend(s, n));
    } else {
        used();
    }
}

/// `sympy.sieve.extend_to_no(n)`, likewise.
pub(in crate::parsing) fn grow_to_no(n: i64) {
    if n <= 80_000 {
        SHARED.with(|s| extend_to_no(s, n));
    } else {
        used();
    }
}

/// `prime(nth)`: how it makes the sieve grow.
pub(in crate::parsing) fn grow_for(nth: i64) {
    let known = SHARED.with(|s| numbers(s, "_list").len() as i64);
    if nth > known && nth < 1000 {
        grow(8 * nth);
    }
}

/// A method of `sympy.sieve` that shows or changes how far it has grown.
pub(in crate::parsing) fn shared_method(name: &str, args: Args) -> Option<Obj> {
    if name == "_reset" && args.pos.is_empty() && args.kw.iter().all(|(k, _)| k == "prime") {
        USED.set(false);
    }
    let o = Obj::Inst(SHARED.with(Rc::clone));
    method(&o, name, args).ok()
}

/// An attribute of `sympy.sieve`.
pub(in crate::parsing) fn shared_attribute(name: &str) -> Option<Obj> {
    if USED.get() && name == "_list" {
        not_ported("how far SymPy's functions have made the sieve grow");
    }
    SHARED.with(|s| s.find(name))
}

/// From here on nothing is known of what `sympy.sieve` was used for.
pub(in crate::parsing) fn reset() {
    used();
}

/// `repr(sympy.sieve)`.
pub(in crate::parsing) fn shared_text() -> String {
    SHARED.with(|s| {
        if USED.get() {
            not_ported("how far SymPy's functions have made the sieve grow");
        }
        text(s)
    })
}

/// `repr(sieve)`.
pub(in crate::parsing) fn text(s: &Rc<Instance>) -> String {
    let part = |(kind, name): (&str, &str)| {
        let v = numbers(s, name);
        let n = v.len();
        format!(
            "{kind} sieve ({n}): {}, {}, {}, ... {}, {}",
            v[0],
            v[1],
            v[2],
            v[n - 2],
            v[n - 1]
        )
    };
    let parts = [
        ("prime", "_list"),
        ("totient", "_tlist"),
        ("mobius", "_mlist"),
    ]
    .map(part);
    format!("<{}>", parts.join("\n"))
}

fn of(o: &Obj) -> Option<&Rc<Instance>> {
    match o {
        Obj::Inst(i) if i.is(SIEVE) => Some(i),
        _ => None,
    }
}

pub(super) fn method(o: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    let Some(sieve) = of(o).cloned() else {
        return Err(args);
    };
    Ok(match name {
        "extend" | "extend_to_no" => {
            let [n] = args.bind(["n"], 1);
            let n = required(n);
            if name == "extend" {
                extend(&sieve, ceiling(&n));
            } else {
                extend_to_no(&sieve, number(&n));
            }
            Obj::None
        }
        "_primerange" => {
            let [a, b] = args.bind(["a", "b"], 2).map(|o| number(&required(o)));
            later(move || {
                let interval = number(&sieve.get("sieve_interval"));
                sieved(&numbers(&sieve, "_list"), interval, a, b)
            })
        }
        "primerange" => {
            let [a, b] = args.bind(["a", "b"], 1);
            let a = ceiling(&required(a));
            let range = match given(b) {
                None => 2..a,
                Some(b) => a.max(2)..ceiling(&b),
            };
            later(move || {
                if range.is_empty() {
                    return vec![];
                }
                extend(&sieve, range.end);
                let mut list = numbers(&sieve, "_list");
                list.retain(|p| range.contains(p));
                list
            })
        }
        "totientrange" | "mobiusrange" => {
            let [a, b] = args.bind(["a", "b"], 2).map(required);
            let range = small_range(&a, &b);
            let totient = name == "totientrange";
            later(move || {
                if range.is_empty() {
                    return vec![];
                }
                let name = if totient { "_tlist" } else { "_mlist" };
                let mut list = numbers(&sieve, name);
                let n = list.len() as i64;
                if range.end > n {
                    if totient {
                        extend_totients(&mut list, n, range.end);
                    } else {
                        extend_mobius(&mut list, n, range.end);
                    }
                    let code = if totient { "L" } else { "i" };
                    sieve.set(name, array(code, list.clone()));
                }
                list[range.start as usize..range.end as usize].to_vec()
            })
        }
        "search" => {
            let [n] = args.bind(["n"], 1);
            let (a, b) = search(&sieve, &required(n));
            Obj::tuple(vec![int(a), int(b)])
        }
        "_reset" => {
            let names = ["_list", "_tlist", "_mlist"];
            let given = args.bind(["prime", "totient", "mobius"], 0).map(given);
            let all = given.iter().all(Option::is_none);
            for ((name, which), code) in names.iter().zip(given).zip(["L", "L", "i"]) {
                if all || which.is_some_and(|o| o.truthy()) {
                    let mut list = numbers(&sieve, name);
                    list.truncate(6);
                    sieve.set(name, array(code, list));
                }
            }
            Obj::None
        }
        _ => return Err(args),
    })
}

fn extend_totients(list: &mut Vec<i64>, n: i64, b: i64) {
    list.extend(n..b);
    for i in 1..b {
        let ti = list[i as usize];
        let (prime, start) = if i < n {
            (ti == i - 1, (n + i - 1) / i * i)
        } else {
            (ti == i, i)
        };
        if prime {
            for j in (start..b).step_by(i as usize) {
                list[j as usize] -= list[j as usize] / i;
            }
        }
    }
}

fn extend_mobius(list: &mut Vec<i64>, n: i64, b: i64) {
    list.resize(b as usize, 0);
    for i in 1..b {
        let mi = list[i as usize];
        let start = if i < n { (n + i - 1) / i * i } else { 2 * i };
        for j in (start..b).step_by(i as usize) {
            list[j as usize] -= mi;
        }
    }
}

pub(super) fn subscript(o: &Obj, i: &Obj) -> Option<Obj> {
    if let Obj::Inst(a) = o
        && a.is(ARRAY)
        && !matches!(i, Obj::Slice(_))
    {
        return Some(super::super::dispatch::subscript(&a.base(), i));
    }
    of(o).map(|sieve| item(sieve, i))
}

pub(super) fn contains(o: &Obj, x: &Obj) -> Option<bool> {
    let sieve = of(o)?;
    let Some(n) = index(x).filter(|n| *n >= 2) else {
        return Some(false);
    };
    if !n.is_odd() {
        return Some(n == 2);
    }
    let (a, b) = search(sieve, x);
    Some(a == b)
}
