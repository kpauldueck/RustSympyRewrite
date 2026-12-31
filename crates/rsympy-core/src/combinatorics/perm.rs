//! `combinatorics.permutations` on array forms.

use std::sync::Arc;

use rsympy_num::Int;

use crate::construct::raw;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::{Data, Expr};
use crate::generated::{ClassId, ClassId as C, Tag};
use crate::numbers::s;
use crate::relational::{CmpOp, richcmp};

/// `Permutation._array_form`.
pub type Af = Vec<usize>;

/// `_af_new`: the `Permutation` with this array form.
pub fn permutation(af: Af) -> Expr {
    Expr::make(ClassId::Permutation, Data::Perm(Arc::new(af)), vec![])
}

fn index_error() -> ! {
    raise(ErrorKind::IndexError, "list index out of range")
}

fn value_error(m: impl Into<String>) -> ! {
    raise(ErrorKind::ValueError, m)
}

fn at(a: &[usize], i: usize) -> usize {
    a.get(i).copied().unwrap_or_else(|| index_error())
}

pub fn identity(n: usize) -> Af {
    rsympy_num::limit::room_of::<usize>(n);
    (0..n).collect()
}

/// `_af_rmul(a, b)`: `b` first.
pub fn rmul(a: &[usize], b: &[usize]) -> Af {
    b.iter().map(|&i| at(a, i)).collect()
}

/// `_af_rmuln(*abc)`.
pub fn rmuln(abc: &[&[usize]]) -> Af {
    match abc {
        [] => value_error("String must not be empty"),
        [a] => a.to_vec(),
        [a, b] => rmul(a, b),
        [rest @ .., last] => (last.iter())
            .map(|&i| rest.iter().rev().fold(i, |i, p| at(p, i)))
            .collect(),
    }
}

/// `_af_parity(pi)`.
pub fn parity(pi: &[usize]) -> usize {
    let mut seen = vec![false; pi.len()];
    let mut cycles = 0;
    for j in 0..pi.len() {
        if !seen[j] {
            cycles += 1;
            seen[j] = true;
            let mut i = j;
            while at(pi, i) != j {
                i = pi[i];
                seen[i] = true;
            }
        }
    }
    (pi.len() - cycles) % 2
}

/// `_af_invert(a)`.
pub fn invert(a: &[usize]) -> Af {
    let mut inv = vec![0; a.len()];
    for (i, &ai) in a.iter().enumerate() {
        match inv.get_mut(ai) {
            Some(slot) => *slot = i,
            None => raise(ErrorKind::IndexError, "list assignment index out of range"),
        }
    }
    inv
}

/// `_af_pow(a, n)`.
pub fn pow(a: &[usize], n: &Int) -> Af {
    let a = if n.is_negative() {
        invert(a)
    } else {
        a.to_vec()
    };
    // (each cycle turns by n)
    let n = n.abs();
    let mut out = identity(a.len());
    let mut done = vec![false; a.len()];
    for i in 0..a.len() {
        if done[i] {
            continue;
        }
        let mut cycle = vec![i];
        done[i] = true;
        let mut j = a[i];
        while j != i {
            done[j] = true;
            cycle.push(j);
            j = a[j];
        }
        let len = cycle.len();
        let by = n
            .py_mod(&Int::from(len as i64))
            .ok()
            .and_then(|r| r.as_usize())
            .expect("a remainder");
        for (k, &c) in cycle.iter().enumerate() {
            out[c] = cycle[(k + by) % len];
        }
    }
    out
}

/// `_af_commutes_with(a, b)`.
pub fn commutes(a: &[usize], b: &[usize]) -> bool {
    (0..a.len().saturating_sub(1)).all(|i| at(a, at(b, i)) == at(b, a[i]))
}

/// `self * other` for permutations: `self` first, sizes made equal.
pub fn mul(a: &[usize], b: &[usize]) -> Af {
    if b.is_empty() {
        return a.to_vec();
    }
    let ext = |i: usize| if i < b.len() { b[i] } else { i };
    let mut out: Af = a.iter().map(|&i| ext(i)).collect();
    out.extend(b.iter().skip(a.len()));
    out
}

/// `h**-1 * p * h`, for two of equal size: `p ^ h`.
pub fn conjugate(p: &[usize], h: &[usize]) -> Af {
    if p.len() != h.len() {
        value_error("The permutations must be of equal size.");
    }
    let mut a = vec![0; p.len()];
    for i in 0..p.len() {
        a[h[i]] = h[p[i]];
    }
    a
}

pub fn is_identity(a: &[usize]) -> bool {
    a.iter().enumerate().all(|(i, &x)| i == x)
}

/// `Permutation.cyclic_form`.
pub fn cyclic_form(a: &[usize]) -> Vec<Vec<usize>> {
    full_cyclic_form(a)
        .into_iter()
        .filter(|c| c.len() > 1)
        .collect()
}

/// `Permutation.full_cyclic_form`.
pub fn full_cyclic_form(a: &[usize]) -> Vec<Vec<usize>> {
    let mut unchecked = vec![true; a.len()];
    let mut out = Vec::new();
    for i in 0..a.len() {
        if !unchecked[i] {
            continue;
        }
        let mut cycle = vec![i];
        unchecked[i] = false;
        let mut j = i;
        while unchecked[at(a, j)] {
            j = a[j];
            cycle.push(j);
            unchecked[j] = false;
        }
        out.push(cycle);
    }
    out
}

/// The array form of a product of cycles, the first one first, each a list
/// of points that may repeat only between cycles.
pub fn from_cycles(cycles: &[Vec<usize>], size: Option<usize>) -> Af {
    let n = cycles.iter().flatten().max().map_or(0, |m| m + 1);
    let mut a = identity(n.max(size.unwrap_or(0)));
    for c in cycles {
        let mut b = identity(a.len());
        for k in 0..c.len() {
            b[c[k]] = c[(k + 1) % c.len()];
        }
        a = a.iter().map(|&i| b[i]).collect();
    }
    a
}

pub fn support(a: &[usize]) -> Vec<usize> {
    (0..a.len()).filter(|&i| a[i] != i).collect()
}

/// `Permutation.transpositions()`.
pub fn transpositions(a: &[usize]) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    for c in cyclic_form(a) {
        for &y in c[1..].iter().rev() {
            out.push((c[0], y));
        }
    }
    out
}

/// `Permutation.next_lex()`.
pub fn next_lex(a: &[usize]) -> Option<Af> {
    let mut perm = a.to_vec();
    let n = perm.len();
    if n < 2 {
        // (Python's perm[i + 1] with i = n - 2)
        if n == 0 {
            index_error();
        }
        return None;
    }
    let mut i = n - 1;
    loop {
        if i == 0 {
            // (Python's last comparison is perm[0] < perm[-1], with i == -1)
            return None;
        }
        i -= 1;
        if perm[i + 1] >= perm[i] {
            break;
        }
    }
    let mut j = n - 1;
    while perm[j] < perm[i] {
        j -= 1;
    }
    perm.swap(i, j);
    perm[i + 1..].reverse();
    Some(perm)
}

pub fn factorial(n: usize) -> Int {
    let mut f = Int::ONE;
    for i in 2..=n {
        f = &f * &Int::from(i as i64);
    }
    f
}

fn rem(r: &Int, n: &Int) -> Int {
    r.py_mod(n).unwrap_or_else(|_| {
        raise(
            ErrorKind::ZeroDivisionError,
            "integer division or modulo by zero",
        )
    })
}

fn quot(r: &Int, n: &Int) -> Int {
    r.floor_div(n).unwrap_or_else(|_| {
        raise(
            ErrorKind::ZeroDivisionError,
            "integer division or modulo by zero",
        )
    })
}

fn us(i: &Int) -> usize {
    i.as_usize()
        .unwrap_or_else(|| not_ported("a permutation of this size"))
}

fn big(i: usize) -> Int {
    Int::from(i as i64)
}

/// `Permutation.unrank_nonlex(n, r)`.
pub fn unrank_nonlex(n: usize, r: &Int) -> Af {
    let mut a = identity(n);
    let mut r = rem(r, &factorial(n));
    for n in (1..=n).rev() {
        let m = big(n);
        a.swap(n - 1, us(&rem(&r, &m)));
        r = quot(&r, &m);
    }
    a
}

/// `Permutation.rank_nonlex(inv_perm)`.
pub fn rank_nonlex(a: &[usize], inv: Option<Af>) -> Int {
    let mut inv = inv.unwrap_or_else(|| invert(a));
    if inv.is_empty() {
        return Int::ZERO;
    }
    let mut perm = a.to_vec();
    let mut parts = Vec::new();
    for n in (2..=perm.len()).rev() {
        let s = perm[n - 1];
        let t = at(&inv, n - 1);
        perm.swap(n - 1, t);
        inv.swap(n - 1, s);
        parts.push((s, n));
    }
    (parts.iter().rev()).fold(Int::ZERO, |r, &(s, n)| &big(s) + &(&big(n) * &r))
}

pub fn next_nonlex(a: &[usize]) -> Option<Af> {
    let r = rank_nonlex(a, None);
    let next = &r + &Int::ONE;
    if next == factorial(a.len()) {
        return None;
    }
    Some(unrank_nonlex(a.len(), &next))
}

/// `Permutation.rank()`.
pub fn rank(a: &[usize]) -> Int {
    let mut rho = a.to_vec();
    let size = a.len();
    let mut rank = Int::ZERO;
    for j in 0..size.saturating_sub(1) {
        let psize = factorial(size - 1 - j);
        rank = &rank + &(&big(rho[j]) * &psize);
        for i in j + 1..size {
            if rho[i] > rho[j] {
                rho[i] -= 1;
            }
        }
    }
    rank
}

/// `Permutation.unrank_lex(size, rank)`.
pub fn unrank_lex(size: usize, rank: &Int) -> Af {
    let mut a = vec![0usize; size];
    let mut rank = rank.clone();
    let mut psize = Int::ONE;
    for i in 0..size {
        let new = &psize * &big(i + 1);
        let d = quot(&rem(&rank, &new), &psize);
        rank = &rank - &(&d * &psize);
        let d = us(&d);
        a[size - i - 1] = d;
        for x in &mut a[size - i..] {
            if *x >= d {
                *x += 1;
            }
        }
        psize = new;
    }
    a
}

/// `Permutation.inversions()`.
pub fn inversions(a: &[usize]) -> usize {
    let n = a.len();
    let mut count = 0;
    for i in 0..n {
        count += a[i + 1..].iter().filter(|&&c| a[i] > c).count();
    }
    count
}

/// `x**-1 * a**-1 * x * a`: `a.commutator(x)`.
pub fn commutator(a: &[usize], b: &[usize]) -> Af {
    if a.len() != b.len() {
        value_error("The permutations must be of equal size.");
    }
    let (inva, invb) = (invert(a), invert(b));
    invb.iter().map(|&i| a[b[inva[i]]]).collect()
}

/// `Permutation.order()`.
pub fn order(a: &[usize]) -> Int {
    let mut o = Int::ONE;
    for c in cyclic_form(a) {
        o = o.lcm(&big(c.len()));
    }
    o
}

/// `Permutation.cycle_structure`, in the order of its keys.
pub fn cycle_structure(a: &[usize]) -> Vec<(usize, usize)> {
    let mut out: Vec<(usize, usize)> = Vec::new();
    let mut singletons = a.len();
    for c in cyclic_form(a) {
        singletons -= c.len();
        match out.iter_mut().find(|(k, _)| *k == c.len()) {
            Some(slot) => slot.1 += 1,
            None => out.push((c.len(), 1)),
        }
    }
    if singletons > 0 {
        out.push((1, singletons));
    }
    out
}

/// `Permutation.rank_trotterjohnson()`.
pub fn rank_trotterjohnson(a: &[usize]) -> Int {
    if is_identity(a) {
        return Int::ZERO;
    }
    if a == [1, 0] {
        return Int::ONE;
    }
    let mut rank = Int::ZERO;
    for j in 1..a.len() {
        let k = 1 + a
            .iter()
            .take_while(|&&x| x != j)
            .filter(|&&x| x < j)
            .count();
        let base = &big(j + 1) * &rank;
        rank = if rank.is_even() {
            &base + &big(j + 1 - k)
        } else {
            &base + &big(k - 1)
        };
    }
    rank
}

/// `Permutation.unrank_trotterjohnson(size, rank)`.
pub fn unrank_trotterjohnson(size: usize, rank: &Int) -> Af {
    let mut perm = vec![0usize; size];
    let n = factorial(size);
    let mut r2 = Int::ZERO;
    let mut pj = Int::ONE;
    for j in 2..=size {
        pj = &pj * &big(j);
        let r1 = quot(&(rank * &pj), &n);
        let k = &r1 - &(&big(j) * &r2);
        let Some(k) = k.as_usize().filter(|k| *k < j) else {
            not_ported("unrank_trotterjohnson of a rank that is too large");
        };
        let to = if r2.is_even() { j - k - 1 } else { k };
        for i in (to + 1..j).rev() {
            perm[i] = perm[i - 1];
        }
        perm[to] = j - 1;
        r2 = r1;
    }
    perm
}

/// `Permutation.next_trotterjohnson()`.
pub fn next_trotterjohnson(a: &[usize]) -> Option<Af> {
    let mut pi = a.to_vec();
    let mut rho = pi.clone();
    let mut st = 0;
    let mut m = pi.len().saturating_sub(1);
    while m > 0 {
        let d = (rho.iter().position(|&x| x == m)).expect("a permutation");
        for i in d..m {
            rho[i] = rho[i + 1];
        }
        if parity(&rho[..m]) == 1 {
            if d == m {
                m -= 1;
            } else {
                pi.swap(st + d, st + d + 1);
                return Some(pi);
            }
        } else if d == 0 {
            m -= 1;
            st += 1;
        } else {
            pi.swap(st + d, st + d - 1);
            return Some(pi);
        }
    }
    None
}

/// `Permutation.get_precedence_distance(other)`.
pub fn precedence_distance(a: &[usize], b: &[usize]) -> i64 {
    if a.len() != b.len() {
        value_error("The permutations must be of equal size.");
    }
    let (ia, ib) = (invert(a), invert(b));
    let n = a.len();
    let mut same = 0;
    for i in 0..n {
        for j in 0..n {
            if i != j && ia[i] < ia[j] && ib[i] < ib[j] {
                same += 1;
            }
        }
    }
    (n * n.saturating_sub(1) / 2) as i64 - same
}

/// `Permutation.get_adjacency_distance(other)`.
pub fn adjacency_distance(a: &[usize], b: &[usize]) -> i64 {
    if a.len() != b.len() {
        value_error("The permutations must be of the same size.");
    }
    let pairs: Vec<&[usize]> = b.windows(2).collect();
    let same = a.windows(2).filter(|w| pairs.contains(w)).count();
    a.len() as i64 - same as i64 - 1
}

/// `Permutation.get_positional_distance(other)`.
pub fn positional_distance(a: &[usize], b: &[usize]) -> usize {
    if a.len() != b.len() {
        value_error("The permutations must be of the same size.");
    }
    a.iter().zip(b).map(|(x, y)| x.abs_diff(*y)).sum()
}

/// `Permutation.from_inversion_vector(inversion)`.
pub fn from_inversion_vector(inversion: &[i64]) -> Af {
    let mut left = identity(inversion.len() + 1);
    let mut perm = Vec::new();
    for &i in inversion {
        let k = if i < 0 { i + left.len() as i64 } else { i };
        if k < 0 || k as usize >= left.len() {
            value_error("The inversion vector is not valid.");
        }
        perm.push(left.remove(k as usize));
    }
    perm.extend(left);
    perm
}

/// `Permutation.resize(n)`.
pub fn resize(a: &[usize], n: usize) -> Af {
    if n >= a.len() {
        rsympy_num::limit::room_of::<usize>(n);
        let mut a = a.to_vec();
        a.extend(a.len()..n);
        return a;
    }
    let mut cycles = Vec::new();
    for c in full_cyclic_form(a) {
        let (min, max) = (c[0], *c.iter().max().expect("a cycle"));
        if min < n {
            if max >= n {
                value_error(format!(
                    "The permutation cannot be resized to {n} because the cycle ({}) may break.",
                    c.iter()
                        .map(usize::to_string)
                        .collect::<Vec<_>>()
                        .join(", ")
                ));
            }
            cycles.push(c);
        }
    }
    from_cycles(&cycles, None)
}

// ---------------------------------------------------------------------------
// printing

/// `(0, 1)(2, 3)`: the cycles, and at the end the last point if no cycle
/// has it. (`Cycle.__repr__` without the name.)
pub fn cycles_text(a: &[usize]) -> String {
    let cycles = cyclic_form(a);
    let mut out: String = (cycles.iter())
        .map(|c| {
            let points: Vec<String> = c.iter().map(usize::to_string).collect();
            format!("({})", points.join(", "))
        })
        .collect();
    let last = a.len().saturating_sub(1);
    if a.last() == Some(&last) {
        out.push_str(&format!("({last})"));
    }
    out
}

/// What the printers show of `Permutation` in cyclic notation: as
/// [`cycles_text`], but a single last point goes first.
pub fn cyclic_text(a: &[usize]) -> String {
    let s = cycles_text(a);
    match s.rfind('(') {
        Some(last) if last != 0 && !s[last..].contains(',') => {
            format!("{}{}", &s[last..], &s[..last])
        }
        _ => s,
    }
}

/// `Permutation([1, 0], size=5)`, the text for `perm_cyclic=False`.
pub fn array_text(a: &[usize]) -> String {
    let Some(last) = support(a).last().copied() else {
        if a.len() < 5 {
            return format!("Permutation({a:?})");
        }
        return format!("Permutation([], size={})", a.len());
    };
    let trim = format!("{:?}, size={}", &a[..=last], a.len());
    let full = format!("{a:?}");
    let short = if trim.len() < full.len() { trim } else { full };
    format!("Permutation({short})")
}

/// `LatexPrinter._print_Cycle`.
pub fn cycles_latex(a: &[usize]) -> String {
    if a.is_empty() {
        return r"\left( \right)".to_string();
    }
    let mut cycles = cyclic_form(a);
    if a.last() == Some(&(a.len() - 1)) {
        cycles.push(vec![a.len() - 1]);
    }
    let cycle = |c: &Vec<usize>| {
        let points: Vec<String> = c.iter().map(usize::to_string).collect();
        format!(r"\left( {}\right)", points.join(r"\; "))
    };
    cycles.iter().map(cycle).collect()
}

/// The same with `perm_cyclic=False`: two rows.
pub fn array_latex(a: &[usize]) -> String {
    if a.is_empty() {
        return r"\left( \right)".to_string();
    }
    let row = |v: &mut dyn Iterator<Item = usize>| {
        let points: Vec<String> = v.map(|i| i.to_string()).collect();
        points.join(" & ")
    };
    format!(
        r"\begin{{pmatrix}} {} \\ {} \end{{pmatrix}}",
        row(&mut (0..a.len())),
        row(&mut a.iter().copied())
    )
}

/// `p.apply(i)`.
pub fn apply(p: &Expr, i: &Expr) -> Expr {
    let a = p.permutation().expect("a Permutation");
    let n = a.len() as i64;
    let fail = || {
        raise(
            ErrorKind::NotImplementedError,
            format!("{i:?} should be an integer between 0 and {}", n - 1),
        )
    };
    if i.is_integer() == Some(false) {
        fail();
    }
    if i.is_a(Tag::Integer) {
        return match i.p().as_usize().and_then(|i| a.get(i)) {
            Some(&k) => Expr::integer(Int::from(k as i64)),
            None => fail(),
        };
    }
    let holds = |b: &Expr, op| richcmp(i, b, op) == s::true_();
    if holds(&s::zero(), CmpOp::Lt) || holds(&Expr::integer(Int::from(n)), CmpOp::Ge) {
        fail();
    }
    raw(C::AppliedPermutation, vec![p.clone(), i.clone()])
}

/// `AppliedPermutation(p, x, evaluate=evaluate)`.
pub fn applied(p: &Expr, x: &Expr, evaluate: bool) -> Expr {
    if p.permutation().is_none() {
        raise(
            ErrorKind::ValueError,
            format!("{p:?} must be a Permutation instance."),
        );
    }
    if evaluate && x.is_a(Tag::Integer) {
        return apply(p, x);
    }
    raw(C::AppliedPermutation, vec![p.clone(), x.clone()])
}
