//! The additive number theory at the end of `diophantine.py`: partitions
//! and sums of powers. All of it is on plain `int`s.
//!
//! SymPy's generators are functions here that hand each item to `emit`,
//! which can stop them (`ControlFlow::Break`).

use rsympy_num::InOrder;
use std::ops::ControlFlow;

use rsympy_core::ctx::with_nt;
use rsympy_core::error::{ErrorKind, raise};
use rsympy_num::Int;

use super::pell::factorint;
use super::value::nt;

/// Takes the next item of a generator.
pub type Emit<'a> = &'a mut dyn FnMut(Vec<Int>) -> ControlFlow<()>;

fn int(i: i64) -> Int {
    Int::from(i)
}

fn md(n: &Int, m: i64) -> i64 {
    let r = n.py_mod(&int(m)).expect("not zero");
    r.as_i64().expect("small")
}

/// `integer_nthroot(n, p)` for `n >= 0`
fn nthroot(n: &Int, p: u64) -> (Int, bool) {
    nt(rsympy_ntheory::integer_nthroot(n, p))
}

/// `remove(n, 4)`
fn remove4(n: &Int) -> (Int, u64) {
    nt(rsympy_ntheory::remove(n, &int(4)))
}

/// `ordered_partitions(n, m)` with `sort=True`.
pub fn ordered_partitions(n: &Int, m: Option<&Int>, emit: Emit) -> ControlFlow<()> {
    if !n.is_positive() || m.is_some_and(|m| !m.is_positive()) {
        return emit(vec![]);
    }
    if let Some(m) = m {
        if m > n {
            // (the recursion below would find nothing)
            return ControlFlow::Continue(());
        }
        return partitions_of_size(n, m.as_usize().expect("a list this long"), emit);
    }
    let size = n.as_usize().expect("a list this long");
    let mut a = vec![1i64; size];
    let mut y = -1i64;
    let mut v = size;
    let ints = |a: &[i64]| a.iter().map(|i| int(*i)).collect();
    while v > 0 {
        v -= 1;
        let mut x = a[v] + 1;
        while y >= 2 * x {
            a[v] = x;
            y -= x;
            v += 1;
        }
        let w = v + 1;
        while x <= y {
            a[v] = x;
            a[w] = y;
            emit(ints(&a[..w + 1]))?;
            x += 1;
            y -= 1;
        }
        a[v] = x + y;
        y = a[v] - 1;
        emit(ints(&a[..w]))?;
    }
    ControlFlow::Continue(())
}

fn partitions_of_size(n: &Int, m: usize, emit: Emit) -> ControlFlow<()> {
    let big_m = int(m as i64);
    if m == 1 {
        return emit(vec![n.clone()]);
    }
    if *n == big_m {
        return emit(vec![Int::ONE; m]);
    }
    // recursively generate partitions of size m
    let mut b = Int::ONE;
    let end = n.floor_div(&big_m).expect("not zero");
    while b <= end {
        let x = n - &(&b * &big_m);
        if x.is_zero() {
            emit(vec![b.clone(); m])?;
        } else {
            for mi in 1..m {
                if x < int(mi as i64) {
                    break;
                }
                partitions_of_size(&x, mi, &mut |ax| {
                    let mut a = vec![b.clone(); m - mi];
                    a.extend(ax.iter().map(|i| i + &b));
                    emit(a)
                })?;
            }
        }
        b = &b + &Int::ONE;
    }
    ControlFlow::Continue(())
}

/// `partition(n, k, zeros)`
pub fn partition(n: &Int, k: Option<&Int>, zeros: bool, emit: Emit) -> ControlFlow<()> {
    match k {
        Some(k) if zeros => {
            let mut m = Int::ONE;
            while m <= *k {
                ordered_partitions(n, Some(&m), &mut |i| {
                    let pad = k - &int(i.len() as i64);
                    let mut v = vec![Int::ZERO; pad.as_usize().unwrap_or(0)];
                    v.extend(i);
                    emit(v)
                })?;
                m = &m + &Int::ONE;
            }
            ControlFlow::Continue(())
        }
        k => ordered_partitions(n, k, emit),
    }
}

/// `prime_as_sum_of_two_squares(p)`
pub fn prime_as_sum_of_two_squares(p: &Int) -> Option<(Int, Int)> {
    if md(p, 4) != 1 {
        return None;
    }
    if !rsympy_ntheory::isprime(p) {
        raise(ErrorKind::ValueError, "p should be a prime number");
    }
    let b = if md(p, 8) == 5 {
        int(2)
    } else if md(p, 12) == 5 {
        int(3)
    } else if [2, 3].contains(&md(p, 5)) {
        int(5)
    } else {
        let mut b = int(7);
        while nt(rsympy_ntheory::jacobi(&b, p)) == 1 {
            b = rsympy_ntheory::nextprime(&b);
        }
        b
    };
    let mut b = b.pow_mod(&(p >> 2), p).expect("not zero");
    let mut a = p.clone();
    let rem = |a: &Int, b: &Int| a.py_mod(b).expect("not zero");
    while &(&b * &b) > p {
        (a, b) = (b.clone(), rem(&a, &b));
    }
    Some((rem(&a, &b), b))
}

const SPECIAL: [(i64, [i64; 3]); 18] = [
    (1, [0, 0, 1]),
    (2, [0, 1, 1]),
    (3, [1, 1, 1]),
    (10, [0, 1, 3]),
    (34, [3, 3, 4]),
    (58, [0, 3, 7]),
    (85, [0, 6, 7]),
    (130, [0, 3, 11]),
    (214, [3, 6, 13]),
    (226, [8, 9, 9]),
    (370, [8, 9, 15]),
    (526, [6, 7, 21]),
    (706, [15, 15, 16]),
    (730, [0, 1, 27]),
    (1414, [6, 17, 33]),
    (1906, [13, 21, 36]),
    (2986, [21, 32, 39]),
    (9634, [56, 57, 57]),
];

fn sorted(mut v: Vec<Int>) -> Vec<Int> {
    v.in_order();
    v
}

/// `sum_of_three_squares(n)`
pub fn sum_of_three_squares(n: &Int) -> Option<Vec<Int>> {
    if n.is_negative() {
        raise(ErrorKind::ValueError, "n should be a non-negative integer");
    }
    if n.is_zero() {
        return Some(vec![Int::ZERO; 3]);
    }
    let (n, v) = remove4(n);
    let v = &Int::ONE << v;
    if md(&n, 8) == 7 {
        return None;
    }
    if let Some((_, t)) = SPECIAL.iter().find(|(k, _)| n == *k) {
        return Some(t.iter().map(|i| &v * &int(*i)).collect());
    }
    let (mut s, exact) = nthroot(&n, 2);
    if exact {
        return Some(vec![Int::ZERO, Int::ZERO, &v * &s]);
    }
    let two = int(2);
    let three = md(&n, 8) == 3;
    // (n % 4 is 1 or 2 if not)
    if (three && s.is_even()) || (!three && n.is_odd() == s.is_odd()) {
        s = &s - &Int::ONE;
    }
    while !s.is_negative() {
        let rest = &n - &(&s * &s);
        let m = if three { &rest >> 1 } else { rest };
        if rsympy_ntheory::isprime(&m) {
            let (y, z) = prime_as_sum_of_two_squares(&m).unwrap_or_else(|| {
                raise(
                    ErrorKind::TypeError,
                    "cannot unpack non-iterable NoneType object",
                )
            });
            let parts = if three {
                [s, &y + &z, (&y - &z).abs()]
            } else {
                [s, y, z]
            };
            return Some(sorted(parts.iter().map(|i| &v * i).collect()));
        }
        s = &s - &two;
    }
    // We will never reach this point because there must be a solution.
    raise(ErrorKind::AssertionError, "")
}

/// `sum_of_four_squares(n)`
pub fn sum_of_four_squares(n: &Int) -> Vec<Int> {
    if n.is_negative() {
        raise(ErrorKind::ValueError, "n should be a non-negative integer");
    }
    if n.is_zero() {
        return vec![Int::ZERO; 4];
    }
    let (n, v) = remove4(n);
    let v = &Int::ONE << v;
    let (d, n) = match md(&n, 8) {
        7 => (2, &n - &int(4)),
        2 | 6 => (1, &n - &Int::ONE),
        _ => (0, n),
    };
    let mut parts = vec![int(d)];
    parts.extend(sum_of_three_squares(&n).expect("n % 8 is not 7"));
    sorted(parts.iter().map(|i| &v * i).collect())
}

/// `power_representation(n, p, k, zeros)`
pub fn power_representation(n: &Int, p: &Int, k: &Int, zeros: bool, emit: Emit) -> ControlFlow<()> {
    let done = ControlFlow::Continue(());
    if n.is_negative() {
        if p.is_odd() {
            return power_representation(&-n, p, k, zeros, &mut |t| {
                emit(t.iter().map(|i| -i).collect())
            });
        }
        return done;
    }
    if !p.is_positive() || !k.is_positive() {
        raise(
            ErrorKind::ValueError,
            format!("Expecting positive integers for `(p, k)`, but got `({p}, {k})`"),
        );
    }
    let ku = || k.as_usize().expect("a tuple this long");
    if n.is_zero() {
        if zeros {
            return emit(vec![Int::ZERO; ku()]);
        }
        return done;
    }
    if k.is_one() {
        if p.is_one() {
            return emit(vec![n.clone()]);
        } else if n.is_one() {
            return emit(vec![Int::ONE]);
        }
        if let Some((b, e)) = with_nt(|c| rsympy_ntheory::perfect_power(c, n)) {
            let (d, r) = Int::from(e).div_mod(p).expect("not zero");
            if r.is_zero() {
                return emit(vec![b.pow(d.as_u64().expect("small"))]);
            }
        }
        return done;
    }
    if p.is_one() {
        return partition(n, Some(k), zeros, emit);
    }
    if *p == 2 {
        if *k == 3 {
            let (n, v) = remove4(n);
            if v > 0 {
                let v = &Int::ONE << v;
                return power_representation(&n, p, k, zeros, &mut |t| {
                    emit(t.iter().map(|i| i * &v).collect())
                });
            }
        }
        let feasible = can_do_sum_of_squares(n, k);
        if feasible == Feasible::No {
            return done;
        }
        let among = |v: &[i64]| v.iter().any(|i| *n == *i);
        if !zeros {
            let rest = n - k;
            if *n > 33 && *k >= 5 && k <= n && [13, 10, 7, 5, 4, 2, 1].iter().any(|i| rest == *i) {
                return done;
            }
            // quick tests since feasibility includes the possibility of 0
            if *k == 4
                && (among(&[1, 3, 5, 9, 11, 17, 29, 41])
                    || [2, 6, 14].iter().any(|i| remove4(n).0 == *i))
            {
                // A000534
                return done;
            }
            if *k == 3 && among(&[1, 2, 5, 10, 13, 25, 37, 58, 85, 130]) {
                // A051952
                return done;
            }
        }
        if feasible == Feasible::Prime {
            // it's prime and k == 2
            let (a, b) = prime_as_sum_of_two_squares(n).expect("n % 4 == 1");
            return emit(vec![a, b]);
        }
    }
    if *k == 2
        && *p > 2
        && let Some((_, e)) = with_nt(|c| rsympy_ntheory::perfect_power(c, n))
        && Int::from(e).py_mod(p).expect("not zero").is_zero()
    {
        // Fermat: a**n + b**n = c**n has no solution for n > 2
        return done;
    }
    let Some(e) = p.as_u64() else {
        rsympy_core::error::not_ported("power_representation with a huge power")
    };
    if n >= k {
        let a = nthroot(&(n - &(k - &Int::ONE)), e).0;
        pow_rep(&a, ku(), n, &mut vec![], e, &mut |t| {
            emit(t.iter().rev().cloned().collect())
        })?;
    }
    if zeros {
        let a = nthroot(n, e).0;
        let k = ku();
        for i in 1..k {
            pow_rep(&a, i, n, &mut vec![], e, &mut |t| {
                let mut v = vec![Int::ZERO; k - i];
                v.extend(t.iter().rev().cloned());
                emit(v)
            })?;
        }
    }
    done
}

/// `pow_rep_recursive(n_i, k, n_remaining, terms, p)`
pub fn pow_rep(
    n_i: &Int,
    k: usize,
    n_remaining: &Int,
    terms: &mut Vec<Int>,
    p: u64,
    emit: &mut dyn FnMut(&[Int]) -> ControlFlow<()>,
) -> ControlFlow<()> {
    let done = ControlFlow::Continue(());
    // Invalid arguments
    if !n_i.is_positive() || k == 0 {
        return done;
    }
    // No solutions may exist
    let big_k = int(k as i64);
    if *n_remaining < big_k || &(&big_k * &n_i.pow(p)) < n_remaining {
        return done;
    }
    if k == 1 {
        // next_term^p must equal to n_remaining
        let (next_term, exact) = nthroot(n_remaining, p);
        if exact && next_term <= *n_i {
            terms.push(next_term);
            let flow = emit(terms);
            terms.pop();
            return flow;
        }
        return done;
    }
    let mut next_term = Int::ONE;
    while next_term <= *n_i {
        let residual = n_remaining - &next_term.pow(p);
        if residual.is_negative() {
            break;
        }
        terms.push(next_term.clone());
        let flow = pow_rep(&next_term, k - 1, &residual, terms, p, emit);
        terms.pop();
        flow?;
        next_term = &next_term + &Int::ONE;
    }
    done
}

/// What `_can_do_sum_of_squares` returns: `False`, `True`, or 1 as a signal
/// that the number is a prime (and k is 2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Feasible {
    No,
    Yes,
    Prime,
}

/// `_can_do_sum_of_squares(n, k)`
pub fn can_do_sum_of_squares(n: &Int, k: &Int) -> Feasible {
    let yes = |b: bool| if b { Feasible::Yes } else { Feasible::No };
    if !k.is_positive() || n.is_negative() {
        return Feasible::No;
    }
    if n.is_zero() {
        return Feasible::Yes;
    }
    if k.is_one() {
        return yes(rsympy_ntheory::is_square(n));
    }
    if *k == 2 {
        if *n == 1 || *n == 2 {
            return Feasible::Yes;
        }
        if rsympy_ntheory::isprime(n) {
            return if md(n, 4) == 1 {
                Feasible::Prime
            } else {
                Feasible::No
            };
        }
        // we can proceed iff no prime factor in the form 4*k + 3
        // has an odd multiplicity
        return yes(factorint(n)
            .iter()
            .all(|(p, m)| md(p, 4) != 3 || m % 2 == 0));
    }
    if *k == 3 {
        return yes(md(&remove4(n).0, 8) != 7);
    }
    // every number can be written as a sum of 4 squares
    Feasible::Yes
}
