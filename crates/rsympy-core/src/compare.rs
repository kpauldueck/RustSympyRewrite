//! Canonical orderings: `Basic.compare` (the order of `Add`/`Mul` args),
//! `sort_key`/`default_sort_key` (printing order, `ordered`), and a port of
//! CPython's `list.sort`, since SymPy's results depend on its exact
//! behaviour with the keys it is given.
//!
//! Ported from `sympy/core/basic.py` (`compare`, `_cmp_name`, `sort_key`),
//! `sympy/core/expr.py` (`sort_key`, `as_ordered_terms`, `as_terms`,
//! `_parse_order`, `__complex__`), `sympy/core/mul.py`
//! (`as_ordered_factors`), `sympy/core/sorting.py`,
//! `sympy/polys/orderings.py` (`monomial_key`), and CPython 3.13's
//! `Objects/listobject.c` (`list.sort`).
//!
//! Which class's method runs (`Symbol.sort_key` or `Expr.sort_key`, ...)
//! is read from `generated_compare.rs`, which records the method Python's
//! attribute lookup finds for each class.

use rsympy_num::{FxHasher, HashMap};
use std::any::Any;
use std::cell::RefCell;
use std::cmp::Ordering;
use std::hash::{Hash, Hasher};
use std::panic::{self, AssertUnwindSafe};
use std::rc::Rc;
use std::sync::LazyLock;

use rsympy_num::Int;

use crate::basic::Pattern;
use crate::error::{ErrorKind, catch, not_ported, raise, reraise};
use crate::expr::{Expr, WildProperty};
use crate::generated::{CLASSES, ClassId as C, ORDERING_OF_CLASSES, Tag};
use crate::generated_compare::{COMPARE_INFO, CompareInfo};
use crate::numbers::{self, s};
use crate::places::{Places, places};
use crate::polys::rootoftools::{RootOf, RootSum};
use crate::py::PyDict;

fn info(e: &Expr) -> &'static CompareInfo {
    &COMPARE_INFO[e.cls() as usize]
}

// ===========================================================================
// CPython 3.13 list.sort (Objects/listobject.c)
// ===========================================================================
//
// The sort runs on a permutation of indices into the slice, comparing
// `lt(&v[i], &v[j])`, and applies the permutation at the end. A comparison
// that raises is caught, the C code's failure path runs (which leaves the
// list in some permutation of its items, as CPython does), and the error is
// re-raised once that permutation has been applied.

type Panic = Box<dyn Any + Send + 'static>;
type SortResult<T> = Result<T, Panic>;

/// `MAX_MINRUN`.
const MAX_MINRUN: usize = 64;
/// `MIN_GALLOP`.
const MIN_GALLOP: isize = 7;

/// The comparison by index. Not generic, as the sort is much machine code.
type Less<'a> = &'a mut dyn FnMut(usize, usize) -> bool;

/// `ISLT(X, Y)`: `X < Y`, with an exception as `Err`.
fn islt(lt: Less, x: usize, y: usize) -> SortResult<bool> {
    panic::catch_unwind(AssertUnwindSafe(|| lt(x, y)))
}

/// `binarysort(ms, ss, n, ok)` on `a = keys[..n]`, with `a[:ok]` sorted.
fn binarysort(lt: Less, a: &mut [usize], mut ok: usize) -> SortResult<()> {
    let n = a.len();
    if ok == 0 {
        ok += 1;
    }
    while ok < n {
        // set L to where a[ok] belongs
        let mut l = 0;
        let mut r = ok;
        let pivot = a[ok];
        loop {
            let m = (l + r) >> 1;
            if islt(lt, pivot, a[m])? {
                r = m;
            } else {
                l = m + 1;
            }
            if l >= r {
                break;
            }
        }
        a.copy_within(l..ok, l + 1);
        a[l] = pivot;
        ok += 1;
    }
    Ok(())
}

/// `count_run(ms, slo, nremaining)` on `lo = keys[..nremaining]`: the
/// length of the run at the start, made ascending in place.
fn count_run(lt: Less, lo: &mut [usize]) -> SortResult<usize> {
    let nremaining = lo.len();
    // REVERSE_LAST_NEQ
    fn reverse_last_neq(lo: &mut [usize], n: usize, neq: &mut usize) {
        if *neq > 0 {
            *neq += 1;
            lo[n - *neq..n].reverse();
            *neq = 0;
        }
    }
    // try ascending run first
    let mut n = 1;
    while n < nremaining {
        // IF_NEXT_SMALLER
        if islt(lt, lo[n], lo[n - 1])? {
            break;
        }
        n += 1;
    }
    if n == nremaining {
        return Ok(n);
    }
    // lo[n] is strictly less
    if n > 1 {
        if islt(lt, lo[0], lo[n - 1])? {
            return Ok(n);
        }
        lo[..n].reverse();
    }
    n += 1;
    // Finish descending run.
    let mut neq = 0;
    while n < nremaining {
        if islt(lt, lo[n], lo[n - 1])? {
            reverse_last_neq(lo, n, &mut neq);
        } else if islt(lt, lo[n - 1], lo[n])? {
            // descending run is over
            break;
        } else {
            // not x < y and not y < x implies x == y
            neq += 1;
        }
        n += 1;
    }
    reverse_last_neq(lo, n, &mut neq);
    lo[..n].reverse();
    // extend with a naturally increasing suffix
    while n < nremaining {
        if islt(lt, lo[n], lo[n - 1])? {
            break;
        }
        n += 1;
    }
    Ok(n)
}

/// `gallop_left(ms, key, a, n, hint)` with `n = a.len()`.
fn gallop_left(lt: Less, key: usize, a: &[usize], hint: usize) -> SortResult<usize> {
    let n = a.len() as isize;
    let hint = hint as isize;
    let at = |i: isize| a[i as usize];
    let mut lastofs: isize = 0;
    let mut ofs: isize = 1;
    if islt(lt, at(hint), key)? {
        // a[hint] < key -- gallop right
        let maxofs = n - hint;
        while ofs < maxofs {
            if islt(lt, at(hint + ofs), key)? {
                lastofs = ofs;
                ofs = (ofs << 1) + 1;
            } else {
                break;
            }
        }
        if ofs > maxofs {
            ofs = maxofs;
        }
        lastofs += hint;
        ofs += hint;
    } else {
        // key <= a[hint] -- gallop left
        let maxofs = hint + 1;
        while ofs < maxofs {
            if islt(lt, at(hint - ofs), key)? {
                break;
            }
            lastofs = ofs;
            ofs = (ofs << 1) + 1;
        }
        if ofs > maxofs {
            ofs = maxofs;
        }
        let k = lastofs;
        lastofs = hint - ofs;
        ofs = hint - k;
    }
    lastofs += 1;
    while lastofs < ofs {
        let m = lastofs + ((ofs - lastofs) >> 1);
        if islt(lt, at(m), key)? {
            lastofs = m + 1;
        } else {
            ofs = m;
        }
    }
    Ok(ofs as usize)
}

/// `gallop_right(ms, key, a, n, hint)` with `n = a.len()`.
fn gallop_right(lt: Less, key: usize, a: &[usize], hint: usize) -> SortResult<usize> {
    let n = a.len() as isize;
    let hint = hint as isize;
    let at = |i: isize| a[i as usize];
    let mut lastofs: isize = 0;
    let mut ofs: isize = 1;
    if islt(lt, key, at(hint))? {
        // key < a[hint] -- gallop left
        let maxofs = hint + 1;
        while ofs < maxofs {
            if islt(lt, key, at(hint - ofs))? {
                lastofs = ofs;
                ofs = (ofs << 1) + 1;
            } else {
                break;
            }
        }
        if ofs > maxofs {
            ofs = maxofs;
        }
        let k = lastofs;
        lastofs = hint - ofs;
        ofs = hint - k;
    } else {
        // a[hint] <= key -- gallop right
        let maxofs = n - hint;
        while ofs < maxofs {
            if islt(lt, key, at(hint + ofs))? {
                break;
            }
            lastofs = ofs;
            ofs = (ofs << 1) + 1;
        }
        if ofs > maxofs {
            ofs = maxofs;
        }
        lastofs += hint;
        ofs += hint;
    }
    lastofs += 1;
    while lastofs < ofs {
        let m = lastofs + ((ofs - lastofs) >> 1);
        if islt(lt, key, at(m))? {
            ofs = m;
        } else {
            lastofs = m + 1;
        }
    }
    Ok(ofs as usize)
}

/// A pending run: `struct s_slice`.
struct Run {
    base: usize,
    len: usize,
    power: i32,
}

/// `MergeState` (the arrays are passed alongside it).
struct MergeState {
    min_gallop: isize,
    pending: Vec<Run>,
    listlen: usize,
}

/// Where `merge_lo` / `merge_hi` leave their main loop.
enum Exit {
    Succeed,
    Fail(Panic),
    /// `CopyB` in `merge_lo`, `CopyA` in `merge_hi`.
    Copy,
}

fn ix(i: isize) -> usize {
    i as usize
}

impl MergeState {
    /// `merge_lo(ms, ssa, na, ssb, nb)`: `keys[ssa..ssa+na]` and
    /// `keys[ssb..ssb+nb]`, `ssb == ssa + na`, `na <= nb`.
    fn merge_lo(
        &mut self,
        lt: Less,
        keys: &mut [usize],
        ssa: usize,
        mut na: usize,
        ssb: usize,
        mut nb: usize,
    ) -> SortResult<()> {
        // ms->a holds a copy of run a; dest walks the list.
        let tmp: Vec<usize> = keys[ssa..ssa + na].to_vec();
        let mut dest = ssa;
        let mut pa = 0usize;
        let mut pb = ssb;
        let exit = 'body: {
            keys[dest] = keys[pb];
            dest += 1;
            pb += 1;
            nb -= 1;
            if nb == 0 {
                break 'body Exit::Succeed;
            }
            if na == 1 {
                break 'body Exit::Copy;
            }
            let mut min_gallop = self.min_gallop;
            loop {
                let mut acount: isize = 0; // # of times A won in a row
                let mut bcount: isize = 0; // # of times B won in a row
                loop {
                    match islt(lt, keys[pb], tmp[pa]) {
                        Err(p) => break 'body Exit::Fail(p),
                        Ok(true) => {
                            keys[dest] = keys[pb];
                            dest += 1;
                            pb += 1;
                            bcount += 1;
                            acount = 0;
                            nb -= 1;
                            if nb == 0 {
                                break 'body Exit::Succeed;
                            }
                            if bcount >= min_gallop {
                                break;
                            }
                        }
                        Ok(false) => {
                            keys[dest] = tmp[pa];
                            dest += 1;
                            pa += 1;
                            acount += 1;
                            bcount = 0;
                            na -= 1;
                            if na == 1 {
                                break 'body Exit::Copy;
                            }
                            if acount >= min_gallop {
                                break;
                            }
                        }
                    }
                }
                min_gallop += 1;
                loop {
                    min_gallop -= (min_gallop > 1) as isize;
                    self.min_gallop = min_gallop;
                    let k = match gallop_right(lt, keys[pb], &tmp[pa..pa + na], 0) {
                        Ok(k) => k,
                        Err(p) => break 'body Exit::Fail(p),
                    };
                    acount = k as isize;
                    if k > 0 {
                        keys[dest..dest + k].copy_from_slice(&tmp[pa..pa + k]);
                        dest += k;
                        pa += k;
                        na -= k;
                        if na == 1 {
                            break 'body Exit::Copy;
                        }
                        // na==0 is impossible now if the comparison function
                        // is consistent, but we can't assume that it is.
                        if na == 0 {
                            break 'body Exit::Succeed;
                        }
                    }
                    keys[dest] = keys[pb];
                    dest += 1;
                    pb += 1;
                    nb -= 1;
                    if nb == 0 {
                        break 'body Exit::Succeed;
                    }
                    let k = match gallop_left(lt, tmp[pa], &keys[pb..pb + nb], 0) {
                        Ok(k) => k,
                        Err(p) => break 'body Exit::Fail(p),
                    };
                    bcount = k as isize;
                    if k > 0 {
                        keys.copy_within(pb..pb + k, dest);
                        dest += k;
                        pb += k;
                        nb -= k;
                        if nb == 0 {
                            break 'body Exit::Succeed;
                        }
                    }
                    keys[dest] = tmp[pa];
                    dest += 1;
                    pa += 1;
                    na -= 1;
                    if na == 1 {
                        break 'body Exit::Copy;
                    }
                    if !(acount >= MIN_GALLOP || bcount >= MIN_GALLOP) {
                        break;
                    }
                }
                min_gallop += 1; // penalize it for leaving galloping mode
                self.min_gallop = min_gallop;
            }
        };
        match exit {
            Exit::Copy => {
                // CopyB: the last element of ssa belongs at the end.
                keys.copy_within(pb..pb + nb, dest);
                keys[dest + nb] = tmp[pa];
                Ok(())
            }
            Exit::Succeed | Exit::Fail(_) => {
                // Succeed falls through to Fail's copy-back.
                if na > 0 {
                    keys[dest..dest + na].copy_from_slice(&tmp[pa..pa + na]);
                }
                match exit {
                    Exit::Fail(p) => Err(p),
                    _ => Ok(()),
                }
            }
        }
    }

    /// `merge_hi(ms, ssa, na, ssb, nb)`: like `merge_lo`, `na >= nb`.
    fn merge_hi(
        &mut self,
        lt: Less,
        keys: &mut [usize],
        ssa: usize,
        mut na: usize,
        ssb: usize,
        mut nb: usize,
    ) -> SortResult<()> {
        // ms->a (baseb) holds a copy of run b; pb and pa point at the last
        // elements of the runs, dest at the last slot of the list.
        let tmp: Vec<usize> = keys[ssb..ssb + nb].to_vec();
        let basea = ssa;
        let mut dest = (ssb + nb - 1) as isize;
        let mut pb = nb as isize - 1;
        let mut pa = (ssa + na - 1) as isize;
        let exit = 'body: {
            keys[ix(dest)] = keys[ix(pa)];
            dest -= 1;
            pa -= 1;
            na -= 1;
            if na == 0 {
                break 'body Exit::Succeed;
            }
            if nb == 1 {
                break 'body Exit::Copy;
            }
            let mut min_gallop = self.min_gallop;
            loop {
                let mut acount: isize = 0;
                let mut bcount: isize = 0;
                loop {
                    match islt(lt, tmp[ix(pb)], keys[ix(pa)]) {
                        Err(p) => break 'body Exit::Fail(p),
                        Ok(true) => {
                            keys[ix(dest)] = keys[ix(pa)];
                            dest -= 1;
                            pa -= 1;
                            acount += 1;
                            bcount = 0;
                            na -= 1;
                            if na == 0 {
                                break 'body Exit::Succeed;
                            }
                            if acount >= min_gallop {
                                break;
                            }
                        }
                        Ok(false) => {
                            keys[ix(dest)] = tmp[ix(pb)];
                            dest -= 1;
                            pb -= 1;
                            bcount += 1;
                            acount = 0;
                            nb -= 1;
                            if nb == 1 {
                                break 'body Exit::Copy;
                            }
                            if bcount >= min_gallop {
                                break;
                            }
                        }
                    }
                }
                min_gallop += 1;
                loop {
                    min_gallop -= (min_gallop > 1) as isize;
                    self.min_gallop = min_gallop;
                    let k = match gallop_right(lt, tmp[ix(pb)], &keys[basea..basea + na], na - 1) {
                        Ok(k) => na - k,
                        Err(p) => break 'body Exit::Fail(p),
                    };
                    acount = k as isize;
                    if k > 0 {
                        dest -= k as isize;
                        pa -= k as isize;
                        keys.copy_within(ix(pa + 1)..ix(pa + 1) + k, ix(dest + 1));
                        na -= k;
                        if na == 0 {
                            break 'body Exit::Succeed;
                        }
                    }
                    keys[ix(dest)] = tmp[ix(pb)];
                    dest -= 1;
                    pb -= 1;
                    nb -= 1;
                    if nb == 1 {
                        break 'body Exit::Copy;
                    }
                    let k = match gallop_left(lt, keys[ix(pa)], &tmp[..nb], nb - 1) {
                        Ok(k) => nb - k,
                        Err(p) => break 'body Exit::Fail(p),
                    };
                    bcount = k as isize;
                    if k > 0 {
                        dest -= k as isize;
                        pb -= k as isize;
                        keys[ix(dest + 1)..ix(dest + 1) + k]
                            .copy_from_slice(&tmp[ix(pb + 1)..ix(pb + 1) + k]);
                        nb -= k;
                        if nb == 1 {
                            break 'body Exit::Copy;
                        }
                        // nb==0 is impossible now if the comparison function
                        // is consistent, but we can't assume that it is.
                        if nb == 0 {
                            break 'body Exit::Succeed;
                        }
                    }
                    keys[ix(dest)] = keys[ix(pa)];
                    dest -= 1;
                    pa -= 1;
                    na -= 1;
                    if na == 0 {
                        break 'body Exit::Succeed;
                    }
                    if !(acount >= MIN_GALLOP || bcount >= MIN_GALLOP) {
                        break;
                    }
                }
                min_gallop += 1; // penalize it for leaving galloping mode
                self.min_gallop = min_gallop;
            }
        };
        match exit {
            Exit::Copy => {
                // CopyA: the first element of ssb belongs at the front.
                let na_i = na as isize;
                keys.copy_within(ix(pa + 1 - na_i)..ix(pa + 1), ix(dest + 1 - na_i));
                dest -= na_i;
                keys[ix(dest)] = tmp[ix(pb)];
                Ok(())
            }
            Exit::Succeed | Exit::Fail(_) => {
                if nb > 0 {
                    let start = ix(dest - (nb as isize - 1));
                    keys[start..start + nb].copy_from_slice(&tmp[..nb]);
                }
                match exit {
                    Exit::Fail(p) => Err(p),
                    _ => Ok(()),
                }
            }
        }
    }

    /// `merge_at(ms, i)`: merges pending runs `i` and `i + 1`.
    fn merge_at(&mut self, lt: Less, keys: &mut [usize], i: usize) -> SortResult<()> {
        rsympy_num::limit::steps(self.pending[i].len);
        let mut ssa = self.pending[i].base;
        let mut na = self.pending[i].len;
        let ssb = self.pending[i + 1].base;
        let nb = self.pending[i + 1].len;
        // Record the length of the combined runs; if i is the 3rd-last run
        // now, also slide over the last run. Run i+1 goes away.
        self.pending[i].len = na + nb;
        self.pending.remove(i + 1);
        // Where does b start in a?
        let k = gallop_right(lt, keys[ssb], &keys[ssa..ssa + na], 0)?;
        ssa += k;
        na -= k;
        if na == 0 {
            return Ok(());
        }
        // Where does a end in b?
        let nb = gallop_left(lt, keys[ssa + na - 1], &keys[ssb..ssb + nb], nb - 1)?;
        if nb == 0 {
            return Ok(());
        }
        if na <= nb {
            self.merge_lo(lt, keys, ssa, na, ssb, nb)
        } else {
            self.merge_hi(lt, keys, ssa, na, ssb, nb)
        }
    }

    /// `found_new_run(ms, n2)`: the powersort merge strategy.
    fn found_new_run(&mut self, lt: Less, keys: &mut [usize], n2: usize) -> SortResult<()> {
        if let Some(top) = self.pending.last() {
            let power = powerloop(top.base, top.len, n2, self.listlen);
            while self.pending.len() > 1 && self.pending[self.pending.len() - 2].power > power {
                self.merge_at(lt, keys, self.pending.len() - 2)?;
            }
            let n = self.pending.len();
            self.pending[n - 1].power = power;
        }
        Ok(())
    }

    /// `merge_force_collapse(ms)`.
    fn merge_force_collapse(&mut self, lt: Less, keys: &mut [usize]) -> SortResult<()> {
        while self.pending.len() > 1 {
            let mut n = self.pending.len() - 2;
            if n > 0 && self.pending[n - 1].len < self.pending[n + 1].len {
                n -= 1;
            }
            self.merge_at(lt, keys, n)?;
        }
        Ok(())
    }
}

/// `powerloop(s1, n1, n2, n)`.
fn powerloop(s1: usize, n1: usize, n2: usize, n: usize) -> i32 {
    let mut result = 0;
    let mut a = 2 * s1 + n1; // 2*a
    let mut b = a + n1 + n2; // 2*b
    loop {
        result += 1;
        if a >= n {
            // both quotient bits are 1
            a -= n;
            b -= n;
        } else if b >= n {
            // a/n bit is 0, b/n bit is 1
            break;
        }
        a <<= 1;
        b <<= 1;
    }
    result
}

/// `merge_compute_minrun(n)`.
fn merge_compute_minrun(mut n: usize) -> usize {
    let mut r = 0; // becomes 1 if any 1 bits are shifted off
    while n >= MAX_MINRUN {
        r |= n & 1;
        n >>= 1;
    }
    n + r
}

/// The body of `list_sort_impl` from the reversal to `merge_force_collapse`.
fn sort_runs(lt: Less, keys: &mut [usize]) -> SortResult<()> {
    let n = keys.len();
    let mut ms = MergeState {
        min_gallop: MIN_GALLOP,
        pending: Vec::new(),
        listlen: n,
    };
    let minrun = merge_compute_minrun(n);
    let mut lo = 0;
    let mut nremaining = n;
    loop {
        // Identify next run.
        let mut r = count_run(lt, &mut keys[lo..lo + nremaining])?;
        // If short, extend to min(minrun, nremaining).
        if r < minrun {
            let force = nremaining.min(minrun);
            binarysort(lt, &mut keys[lo..lo + force], r)?;
            r = force;
        }
        // Maybe merge pending runs.
        ms.found_new_run(lt, keys, r)?;
        // Push new run on stack.
        ms.pending.push(Run {
            base: lo,
            len: r,
            power: 0,
        });
        // Advance to find next run.
        lo += r;
        nremaining -= r;
        if nremaining == 0 {
            break;
        }
    }
    ms.merge_force_collapse(lt, keys)
}

/// `list.sort(reverse=reverse)` on `n` items compared by index.
fn list_sort_perm(n: usize, lt: Less, reverse: bool) -> (Vec<usize>, Option<Panic>) {
    let mut keys: Vec<usize> = (0..n).collect();
    if n < 2 {
        return (keys, None);
    }
    // Reverse sort stability achieved by initially reversing the list,
    // applying a stable forward sort, then reversing the final result.
    if reverse {
        keys.reverse();
    }
    let result = sort_runs(lt, &mut keys);
    if reverse {
        keys.reverse();
    }
    (keys, result.err())
}

/// Puts `v[perm[k]]` at position `k`.
fn apply_permutation<T>(v: &mut [T], mut perm: Vec<usize>) {
    for k in 0..perm.len() {
        if perm[k] == k {
            continue;
        }
        let mut j = k;
        loop {
            let next = perm[j];
            perm[j] = j;
            if next == k {
                break;
            }
            v.swap(j, next);
            j = next;
        }
    }
}

fn list_sort<T>(v: &mut [T], mut lt: impl FnMut(&T, &T) -> bool, reverse: bool) {
    let (perm, err) = {
        let items: &[T] = v;
        list_sort_perm(items.len(), &mut |i, j| lt(&items[i], &items[j]), reverse)
    };
    apply_permutation(v, perm);
    if let Some(p) = err {
        panic::resume_unwind(p);
    }
}

/// CPython's `list.sort()` with a `<` predicate (stable, and with the same
/// result as CPython even when the predicate is not a total order). When
/// `lt` raises, the slice is left in the permutation CPython leaves the
/// list in and the error propagates.
pub fn py_sort_by<T>(v: &mut [T], lt: impl FnMut(&T, &T) -> bool) {
    list_sort(v, lt, false);
}

/// `list.sort(reverse=True)` with a `<` predicate.
pub fn py_sort_by_reverse<T>(v: &mut [T], lt: impl FnMut(&T, &T) -> bool) {
    list_sort(v, lt, true);
}

/// `list.sort(key=key, reverse=reverse)` where `keys[i]` is `key(v[i])`
/// (CPython computes every key before sorting).
fn sort_with_keys<T, K>(
    v: &mut Vec<T>,
    keys: Vec<K>,
    mut lt: impl FnMut(&K, &K) -> bool,
    reverse: bool,
) {
    let mut pairs: Vec<(K, T)> = keys.into_iter().zip(v.drain(..)).collect();
    let r = catch(|| list_sort(&mut pairs, |a, b| lt(&a.0, &b.0), reverse));
    v.extend(pairs.into_iter().map(|(_, t)| t));
    if let Err(e) = r {
        reraise(e);
    }
}

// ===========================================================================
// Basic.compare
// ===========================================================================

/// One element of `_hashable_content()`.
#[derive(Clone, Debug)]
enum Hc {
    Basic(Expr),
    Int(Int),
    Str(String),
    Bool(bool),
    Tuple(Vec<Hc>),
    /// A class or a Python function (in `Wild.exclude` and
    /// `Wild.properties`), which only supports `==`.
    Class(Pattern),
    Function(WildProperty),
    /// The representation of a `Poly`.
    Rep(crate::polys::dmp::DMP),
}

/// `tuple(sorted(assumptions0.items()))` of the sorted items.
fn fact_items<'a>(items: Vec<(&'a str, bool)>) -> impl Iterator<Item = Hc> + use<'a> {
    items
        .into_iter()
        .map(|(k, v)| Hc::Tuple(vec![Hc::Str(k.to_string()), Hc::Bool(v)]))
}

/// `Symbol._hashable_content`: `(self.name,) + self._assumptions0`, where
/// `_assumptions0 = tuple(sorted(assumptions0.items()))`.
fn symbol_hashable_content(e: &Expr) -> Vec<Hc> {
    let d = e.symbol_data().expect("a Symbol");
    let mut out = vec![Hc::Str(d.name.to_string())];
    out.extend(fact_items(d.assumptions0_items()));
    out
}

/// `self._hashable_content()`.
fn hashable_content(e: &Expr) -> Vec<Hc> {
    match info(e).hashable_content() {
        "Token._hashable_content" if crate::codegen::ast::is_string(e) => {
            vec![Hc::Str(crate::codegen::ast::text(e).to_string())]
        }
        "Basic._hashable_content"
        | "Expr._hashable_content"
        | "Token._hashable_content"
        | "NoneToken._hashable_content" => e.args().iter().cloned().map(Hc::Basic).collect(),
        // (its args are no args of Basic's)
        "Hyper_Function._hashable_content" | "G_Function._hashable_content" => {
            e.args().iter().cloned().map(Hc::Basic).collect()
        }
        "Pauli._hashable_content" => {
            let (i, label) = crate::physics::paulialgebra::index_and_label(e).expect("a Pauli");
            vec![Hc::Int(Int::from(i)), Hc::Str(label.to_string())]
        }
        "Rational._hashable_content" => vec![Hc::Int(e.p()), Hc::Int(e.q())],
        "Float._hashable_content" => {
            let (m, prec) = e.as_float().expect("a Float");
            let mpf = Hc::Tuple(vec![
                Hc::Int(Int::from(m.sign as i64)),
                Hc::Int(m.man.clone()),
                Hc::Int(m.exp.clone()),
                Hc::Int(Int::from(m.bc)),
            ]);
            vec![mpf, Hc::Int(Int::from(prec))]
        }
        "Symbol._hashable_content" => symbol_hashable_content(e),
        // (self.coord_sys, self.index) + tuple(sorted(self.assumptions0.items()))
        "CoordinateSymbol._hashable_content" => {
            let (sys, index) = crate::diffgeom::coords::system_and_index(e);
            let mut out = vec![Hc::Basic(sys), Hc::Int(Int::from(index))];
            out.extend(symbol_hashable_content(e).into_iter().skip(1));
            out
        }
        // super()._hashable_content() + tuple(sorted(self.assumptions0.items()))
        "Indexed._hashable_content" | "IndexedBase._hashable_content" => {
            let mut out: Vec<Hc> = e.args().iter().cloned().map(Hc::Basic).collect();
            let mut items: Vec<(&str, bool)> = (e.assumptions_kb().items(false).into_iter())
                .map(|(f, v)| (f.name(), v.expect("stored facts are True or False")))
                .collect();
            items.sort();
            out.extend(fact_items(items));
            out
        }
        "Dummy._hashable_content" => {
            let mut out = symbol_hashable_content(e);
            let i = e.symbol_data().and_then(|d| d.dummy_index).expect("index");
            out.push(Hc::Int(Int::from(i)));
            out
        }
        "Wild._hashable_content" => {
            // + (self.exclude, self.properties)
            let mut out = symbol_hashable_content(e);
            let (mut exclude, mut properties) = (vec![], vec![]);
            if let Some(w) = e.wild_data() {
                exclude.extend(w.exclude.iter().map(|x| match x {
                    Pattern::Expr(x) => Hc::Basic(x.clone()),
                    x => Hc::Class(x.clone()),
                }));
                properties.extend(w.properties.iter().cloned().map(Hc::Function));
            }
            out.push(Hc::Tuple(exclude));
            out.push(Hc::Tuple(properties));
            out
        }
        // (the expression, then a tuple for each variable not in it)
        "Subs._hashable_content" => match e.subs_content() {
            Some([expr, rest @ ..]) => {
                let mut out = vec![Hc::Basic(expr.clone())];
                out.extend(
                    rest.iter()
                        .map(|vp| Hc::Tuple(vp.args().iter().cloned().map(Hc::Basic).collect())),
                );
                out
            }
            _ => not_ported("Subs._hashable_content of a malformed Subs"),
        },
        "Tr._hashable_content" => match e.subs_content() {
            Some(v) => v.iter().cloned().map(Hc::Basic).collect(),
            None => not_ported("Tr._hashable_content"),
        },
        "Polygon._hashable_content" => crate::geometry::polygon::hashable_content(e)
            .into_iter()
            .map(Hc::Basic)
            .collect(),
        "Str._hashable_content" => vec![Hc::Str(e.name().expect("Str.name").to_string())],
        "Permutation._hashable_content" => (e.permutation().expect("a Permutation").iter())
            .map(|&i| Hc::Int(Int::from(i as i64)))
            .collect(),
        "PurePoly._hashable_content" => {
            let p = crate::polys::Poly::of(e).expect("a PurePoly");
            vec![Hc::Rep(p.rep.clone())]
        }
        "Poly._hashable_content" => {
            let p = crate::polys::Poly::of(e).expect("a Poly");
            let gens = p.gens.iter().cloned().map(Hc::Basic);
            std::iter::once(Hc::Rep(p.rep.clone()))
                .chain(gens)
                .collect()
        }
        "ComplexRootOf._hashable_content" => {
            let r = RootOf::of(e).expect("a ComplexRootOf");
            vec![Hc::Basic(r.poly.expr()), Hc::Int(Int::from(r.index as i64))]
        }
        "RootSum._hashable_content" => {
            let r = RootSum::of(e).expect("a RootSum");
            vec![Hc::Basic(r.poly.expr()), Hc::Basic(r.fun.clone())]
        }
        other => not_ported(other),
    }
}

/// `f < g` of two `DMP`s: of the nested lists of coefficients.
fn cmp_reps(f: &crate::polys::dmp::DMP, g: &crate::polys::dmp::DMP) -> Ordering {
    use rsympy_poly::El;
    fn lists(f: &[El], g: &[El]) -> Ordering {
        for (a, b) in f.iter().zip(g) {
            let c = match (a, b) {
                (El::Int(a), El::Int(b)) => a.cmp(b),
                (El::Rat(a), El::Rat(b)) => a.cmp(b),
                (El::List(a), El::List(b)) => lists(a, b),
                _ => not_ported("comparing Polys over this domain"),
            };
            if c != Ordering::Equal {
                return c;
            }
        }
        f.len().cmp(&g.len())
    }
    let (f, g) = f.unify(g);
    lists(&f.rep, &g.rep)
}

/// Python's `(l > r) - (l < r)` on non-Basic hashable-content items.
fn py_cmp(l: &Hc, r: &Hc) -> Ordering {
    fn int_of(h: &Hc) -> Option<Int> {
        match h {
            Hc::Int(i) => Some(i.clone()),
            Hc::Bool(b) => Some(Int::from(*b as i64)),
            _ => None,
        }
    }
    match (l, r) {
        (Hc::Str(a), Hc::Str(b)) => a.cmp(b),
        (Hc::Rep(a), Hc::Rep(b)) => cmp_reps(a, b),
        (Hc::Tuple(a), Hc::Tuple(b)) => {
            // tuple_richcompare: the first items that differ decide.
            for (x, y) in a.iter().zip(b) {
                let c = match (x, y) {
                    (Hc::Basic(p), Hc::Basic(q)) if p == q => Ordering::Equal,
                    (Hc::Class(p), Hc::Class(q)) if p == q => Ordering::Equal,
                    (Hc::Function(p), Hc::Function(q)) if p == q => Ordering::Equal,
                    // `l > r` is a Relational (or raises), and Relationals
                    // cannot be subtracted
                    (Hc::Basic(p), Hc::Basic(q)) if p.is_a(Tag::Expr) && q.is_a(Tag::Expr) => {
                        raise(ErrorKind::TypeError, "unsupported operand type(s) for -")
                    }
                    (Hc::Class(_) | Hc::Function(_), _) | (_, Hc::Class(_) | Hc::Function(_)) => {
                        raise(
                            ErrorKind::TypeError,
                            "'>' not supported between these objects",
                        )
                    }
                    (Hc::Basic(_), _) => not_ported("Basic.compare: a Basic inside a tuple"),
                    _ => py_cmp(x, y),
                };
                if c != Ordering::Equal {
                    return c;
                }
            }
            a.len().cmp(&b.len())
        }
        (_, Hc::Basic(_)) => not_ported("Basic.compare: a Python value against a Basic"),
        _ => match (int_of(l), int_of(r)) {
            (Some(a), Some(b)) => a.cmp(&b),
            _ => raise(
                ErrorKind::TypeError,
                "'>' not supported between these hashable-content items",
            ),
        },
    }
}

/// `l.compare(r)` for a Basic `l` and a non-Basic `r`: `_cmp_name` sees a
/// non-Basic class and returns -1.
fn compare_with_non_basic(l: &Expr) -> Ordering {
    if info(l).compare() != "Basic.compare" {
        not_ported(info(l).compare());
    }
    Ordering::Less
}

/// `a.compare(b)`: the `compare` method `a`'s class has.
pub fn compare_method(a: &Expr, b: &Expr) -> Ordering {
    match info(a).compare() {
        "Basic.compare" => compare(a, b),
        // FiniteSet.compare returns hash(self) - hash(other), which depends
        // on Python's string hashing.
        other => not_ported(format!("{other} (hash-based)")),
    }
}

/// `Basic.compare(a, b)`.
pub fn compare(a: &Expr, b: &Expr) -> Ordering {
    // all redefinitions of __cmp__ method should start with the
    // following lines:
    if a.ptr_eq(b) {
        return Ordering::Equal;
    }
    let c = cmp_class(a, b);
    if c != Ordering::Equal {
        return c;
    }
    // `_hashable_content()` without building it, for the frequent classes
    match (info(a).hashable_content(), info(b).hashable_content()) {
        ("Basic._hashable_content", "Basic._hashable_content")
        | ("Expr._hashable_content", "Expr._hashable_content") => {
            let (st, ot) = (a.args(), b.args());
            let c = st.len().cmp(&ot.len());
            if c != Ordering::Equal {
                return c;
            }
            for (l, r) in st.iter().zip(ot) {
                let c = compare_method(l, r);
                if c != Ordering::Equal {
                    return c;
                }
            }
            return Ordering::Equal;
        }
        ("Rational._hashable_content", "Rational._hashable_content") => {
            if let (Some(p), Some(q)) = (a.as_int(), b.as_int()) {
                return p.cmp(q);
            }
        }
        ("Symbol._hashable_content", "Symbol._hashable_content")
        | ("Dummy._hashable_content", "Dummy._hashable_content") => {
            let [d, o] = [a, b].map(|e| e.symbol_data().expect("a Symbol"));
            if d.assumptions0 == o.assumptions0 && d.other_assumptions == o.other_assumptions {
                return d.name.cmp(&o.name).then(d.dummy_index.cmp(&o.dummy_index));
            }
        }
        _ => {}
    }
    let st = hashable_content(a);
    let ot = hashable_content(b);
    let c = st.len().cmp(&ot.len());
    if c != Ordering::Equal {
        return c;
    }
    for (l, r) in st.iter().zip(&ot) {
        let c = match (l, r) {
            (Hc::Basic(l), Hc::Basic(r)) => compare_method(l, r),
            (Hc::Basic(l), _) => compare_with_non_basic(l),
            _ => py_cmp(l, r),
        };
        if c != Ordering::Equal {
            return c;
        }
    }
    Ordering::Equal
}

/// Each class's index in `ordering_of_classes`, as [`cmp_name`] finds it.
static CLASS_RANKS: LazyLock<Vec<usize>> = LazyLock::new(|| {
    CLASSES
        .iter()
        .map(|c| class_rank(c.name).unwrap_or(usize::MAX))
        .collect()
});

/// The index of a class name in `ordering_of_classes`.
fn class_rank(n: &str) -> Option<usize> {
    static PLACES: Places<256> =
        places!(256; i < ORDERING_OF_CLASSES.len() => ORDERING_OF_CLASSES[i]);
    PLACES.find(n, |i| ORDERING_OF_CLASSES[i])
}

/// `_cmp_name(a.__class__, b.__class__)`.
fn cmp_class(a: &Expr, b: &Expr) -> Ordering {
    // (an applied undefined function has the name the user gave it, and a class
    // of Python code its own)
    let named = |e: &Expr| e.is_cls(C::AppliedUndef) || e.python().is_some();
    if named(a) || named(b) {
        return cmp_name(a.class_name(), b.class_name());
    } else if a.cls() == b.cls() {
        return Ordering::Equal;
    }
    let ranks = &*CLASS_RANKS;
    match ranks[a.cls() as usize].cmp(&ranks[b.cls() as usize]) {
        Ordering::Equal => cmp_name(a.class_name(), b.class_name()),
        c => c,
    }
}

/// `_cmp_name(a, b)` on the class names of two Basic classes.
pub fn cmp_name(a: &str, b: &str) -> Ordering {
    if a == b {
        return Ordering::Equal;
    }
    let unknown = ORDERING_OF_CLASSES.len() + 1;
    let index = |n: &str| class_rank(n).unwrap_or(unknown);
    let (i1, i2) = (index(a), index(b));
    if i1 == unknown && i2 == unknown {
        return a.cmp(b);
    }
    i1.cmp(&i2)
}

// ===========================================================================
// sort keys
// ===========================================================================

/// A `sort_key()` value: SymPy's nested tuples of ints, strings and
/// numbers, compared like Python tuples.
#[derive(Clone, Debug)]
pub enum SortKey {
    Int(i64),
    Str(String),
    /// A SymPy Number (the coefficient slot), compared with SymPy's `<`.
    Num(Expr),
    /// (Shared, so that a key with this one in it copies nothing.)
    Tuple(Rc<[SortKey]>),
    /// A Python bool (`as_ordered_terms`' term keys).
    Bool(bool),
    /// A Python float (`as_ordered_terms`' term keys).
    Float(f64),
}

impl SortKey {
    /// `tuple(v)`.
    pub fn tuple(v: impl Into<Rc<[SortKey]>>) -> SortKey {
        SortKey::Tuple(v.into())
    }
}

fn tup(v: impl Into<Rc<[SortKey]>>) -> SortKey {
    SortKey::tuple(v)
}

fn py_int(i: &Int) -> i64 {
    i.as_i64()
        .unwrap_or_else(|| not_ported("sort key: an int beyond i64"))
}

/// `cls.class_key()` as its three entries.
pub fn class_key(e: &Expr) -> (i32, i32, String) {
    if e.is_cls(C::AppliedUndef) {
        // Function.class_key on the UndefinedFunction
        return crate::functions::head_of(e).class_key();
    }
    let (a, b, n) = info(e).class_key();
    if e.python().is_some() && e.is_a(Tag::Function) {
        return crate::functions::head_of(e).class_key();
    }
    let n = if e.is_cls(C::Adjoint)
        || e.python().is_some()
        || matches!(e.data(), crate::expr::Data::Class(_))
    {
        e.class_name()
    } else {
        n
    };
    (a, b, n.to_string())
}

/// `cls.class_key()` for a class.
pub(crate) fn key_of_class(c: C) -> (i32, i32, String) {
    let (a, b, n) = COMPARE_INFO[c as usize].class_key();
    (a, b, n.to_string())
}

fn class_key_value(e: &Expr) -> SortKey {
    thread_local! {
        /// The key of each class whose objects all have the same.
        static OF_CLASS: RefCell<HashMap<u16, SortKey>> = RefCell::default();
    }
    let own = matches!(e.cls(), C::AppliedUndef | C::Adjoint)
        || matches!(e.data(), crate::expr::Data::Class(_))
        || e.python().is_some();
    if own {
        return new_class_key(e);
    }
    let cls = e.cls() as u16;
    if let Some(k) = OF_CLASS.with_borrow(|t| t.get(&cls).cloned()) {
        return k;
    }
    let k = new_class_key(e);
    OF_CLASS.with_borrow_mut(|t| t.insert(cls, k.clone()));
    k
}

fn new_class_key(e: &Expr) -> SortKey {
    let (a, b, n) = class_key(e);
    tup([
        SortKey::Int(a as i64),
        SortKey::Int(b as i64),
        SortKey::Str(n),
    ])
}

/// `S.One.sort_key()`.
/// An empty tuple.
const NONE: [SortKey; 0] = [];

/// `(0, ())`.
fn no_args() -> SortKey {
    thread_local! {
        static NO_ARGS: SortKey = tup([SortKey::Int(0), tup(NONE)]);
    }
    NO_ARGS.with(SortKey::clone)
}

fn one_sort_key() -> SortKey {
    thread_local! {
        static ONE: SortKey = new_sort_key(&s::one(), None);
    }
    ONE.with(SortKey::clone)
}

thread_local! {
    /// The keys made so far (whether `exp` is a power changes them).
    static KEYS: RefCell<HashMap<(Expr, bool), SortKey>> = RefCell::default();
}

/// Forgets the keys of [`sort_key`].
pub(crate) fn clear_sort_keys() {
    KEYS.with(|k| k.borrow_mut().clear());
    let old = LAST_ORDERED.take();
    drop(old);
}

/// How many keys [`sort_key`] keeps now.
pub(crate) fn sort_keys_kept() -> usize {
    KEYS.with_borrow(HashMap::len)
}

/// `expr.sort_key(order)`. SymPy's has `@cacheit`, and that is more than a
/// matter of taste: the key of a sum evaluates its numeric terms, whose
/// functions sort sums again, so without it the work grows exponentially.
pub fn sort_key(e: &Expr, order: Option<&str>) -> SortKey {
    const MOST: usize = 20_000;
    if e.is_cls(C::One) {
        return one_sort_key();
    }
    if order.is_some() || e.args().is_empty() || !crate::ctx::evaluate() {
        return new_sort_key(e, order);
    }
    let of = (e.clone(), crate::ctx::exp_is_pow());
    let known = KEYS.with_borrow(|k| {
        let ((x, _), key) = k.get_key_value(&of)?;
        same_roots(x, e).then(|| key.clone())
    });
    if let Some(key) = known {
        return key;
    }
    let key = new_sort_key(e, order);
    KEYS.with(|k| {
        let mut k = k.borrow_mut();
        if k.len() >= MOST {
            k.clear();
        }
        // (an equal one that is there would stay as the table's key)
        k.remove(&of);
        k.insert(of, key.clone());
    });
    key
}

/// Whether the roots of polynomials in two equal expressions also show the
/// same generator, which is part of their key but not of their equality.
fn same_roots(a: &Expr, b: &Expr) -> bool {
    a.ptr_eq(b)
        || a.args().len() == b.args().len()
            && a.args().iter().zip(b.args()).all(|(x, y)| {
                if a.is_cls(C::ComplexRootOf) {
                    x == y
                } else {
                    same_roots(x, y)
                }
            })
}

fn new_sort_key(e: &Expr, order: Option<&str>) -> SortKey {
    rsympy_num::limit::tick();
    if e.is_cls(C::TypeCast) {
        return sort_key(e.arg(0), order);
    }
    match info(e).sort_key() {
        // Number.sort_key: self.class_key(), (0, ()), (), self
        "Number.sort_key" => tup([
            class_key_value(e),
            no_args(),
            tup(NONE),
            SortKey::Num(e.clone()),
        ]),
        // Atom.sort_key: self.class_key(), (1, (str(self),)),
        // S.One.sort_key(), S.One
        "Atom.sort_key" => tup([
            class_key_value(e),
            tup([
                SortKey::Int(1),
                tup([SortKey::Str(crate::printing::str::sstr(e))]),
            ]),
            one_sort_key(),
            SortKey::Num(s::one()),
        ]),
        // Symbol.sort_key: self.class_key(), (1, (self.name,)),
        // S.One.sort_key(), S.One
        "Symbol.sort_key" => tup([
            class_key_value(e),
            tup([
                SortKey::Int(1),
                tup([SortKey::Str(e.name().expect("a name").to_string())]),
            ]),
            one_sort_key(),
            SortKey::Num(s::one()),
        ]),
        // Dummy.sort_key: self.class_key(), (2, (self.name,
        // self.dummy_index)), S.One.sort_key(), S.One
        "Dummy.sort_key" => {
            let d = e.symbol_data().expect("a Dummy");
            let index = d.dummy_index.expect("a dummy_index");
            let index = i64::try_from(index)
                .unwrap_or_else(|_| not_ported("Dummy.sort_key: dummy_index beyond i64"));
            tup([
                class_key_value(e),
                tup([
                    SortKey::Int(2),
                    tup([SortKey::Str(d.name.to_string()), SortKey::Int(index)]),
                ]),
                one_sort_key(),
                SortKey::Num(s::one()),
            ])
        }
        "TypeCast.sort_key" => sort_key(e.arg(0), order),
        "Expr.sort_key" => expr_sort_key(e, order),
        "Basic.sort_key" => basic_sort_key(e, order),
        other => not_ported(other),
    }
}

/// `Expr.sort_key(order)`.
fn expr_sort_key(e: &Expr, order: Option<&str>) -> SortKey {
    let (coeff, mut expr) = e.as_coeff_Mul(false);
    let exp;
    if expr.is_Pow() {
        let (mut base, mut ex) = expr.as_base_exp();
        if base.is_cls(C::Exp1) {
            // If we remove this, many doctests will go crazy:
            // (keeps E**x sorted like the exp(x) function,
            //  part of exp(x) to E**x transition)
            let f = crate::functions::undefined_function("exp", &[]);
            base = crate::functions::call_undefined(&f, vec![ex]);
            ex = s::one();
        }
        expr = base;
        exp = ex;
    } else {
        exp = s::one();
    }
    let args: Vec<SortKey> = if expr.is_Dummy() {
        vec![sort_key(&expr, None)]
    } else if expr.is_Atom() {
        vec![SortKey::Str(crate::printing::str::sstr(&expr))]
    } else {
        let args = if expr.is_Add() {
            as_ordered_terms(&expr, order)
        } else if expr.is_Mul() {
            as_ordered_factors(&expr, order)
        } else {
            expr.args().to_vec()
        };
        args.iter().map(|a| default_sort_key(a, order)).collect()
    };
    let args = tup([SortKey::Int(args.len() as i64), tup(args)]);
    let exp = sort_key(&exp, order);
    tup([class_key_value(&expr), args, exp, SortKey::Num(coeff)])
}

/// `self._sorted_args`.
pub(crate) fn sorted_args(e: &Expr) -> Vec<Expr> {
    match info(e).sorted_args() {
        "Basic._sorted_args" | "FiniteSet._sorted_args" => e.args().to_vec(),
        // tuple(sorted(self.args, key=default_sort_key))
        "Add._sorted_args" | "Dict._sorted_args" => {
            let mut v = e.args().to_vec();
            sorted_default(&mut v);
            v
        }
        // tuple(self.as_ordered_factors())
        "Mul._sorted_args" => as_ordered_factors(e, None),
        "Atom._sorted_args" => raise(
            ErrorKind::AttributeError,
            "Atoms have no args. It might be necessary to make a check for Atoms in the \
             calling code.",
        ),
        other => not_ported(other),
    }
}

/// `Basic.sort_key(order)`.
fn basic_sort_key(e: &Expr, order: Option<&str>) -> SortKey {
    let args = sorted_args(e);
    let keys: Vec<SortKey> = args.iter().map(|a| sort_key(a, order)).collect();
    tup([
        class_key_value(e),
        tup([SortKey::Int(keys.len() as i64), tup(keys)]),
        one_sort_key(),
        SortKey::Num(s::one()),
    ])
}

/// `default_sort_key(item, order)` for an expression.
pub fn default_sort_key(e: &Expr, order: Option<&str>) -> SortKey {
    sort_key(e, order)
}

/// A Python int, bool or float in a key, for numeric comparison.
enum PyNum {
    Int(i64),
    Float(f64),
}

fn py_num(k: &SortKey) -> Option<PyNum> {
    match k {
        SortKey::Int(i) => Some(PyNum::Int(*i)),
        SortKey::Bool(b) => Some(PyNum::Int(*b as i64)),
        SortKey::Float(f) => Some(PyNum::Float(*f)),
        _ => None,
    }
}

/// Python's exact comparison of an int with a float (`None` for NaN).
fn cmp_int_float(i: i64, f: f64) -> Option<Ordering> {
    if f.is_nan() {
        return None;
    }
    if f >= 9_223_372_036_854_775_808.0 {
        return Some(Ordering::Less);
    }
    if f < -9_223_372_036_854_775_808.0 {
        return Some(Ordering::Greater);
    }
    let fl = f.floor();
    let fi = fl as i64;
    Some(match i.cmp(&fi) {
        Ordering::Equal if f > fl => Ordering::Less,
        c => c,
    })
}

/// Python's comparison of two numbers (`None` when unordered: NaN).
fn py_num_cmp(a: &PyNum, b: &PyNum) -> Option<Ordering> {
    match (a, b) {
        (PyNum::Int(x), PyNum::Int(y)) => Some(x.cmp(y)),
        (PyNum::Float(x), PyNum::Float(y)) => x.partial_cmp(y),
        (PyNum::Int(x), PyNum::Float(y)) => cmp_int_float(*x, *y),
        (PyNum::Float(x), PyNum::Int(y)) => cmp_int_float(*y, *x).map(Ordering::reverse),
    }
}

/// Python's `a == b` on sort keys.
pub fn key_eq(a: &SortKey, b: &SortKey) -> bool {
    use SortKey as K;
    match (a, b) {
        // tuple_richcompare: different lengths are unequal at once, then
        // items are compared with == until one differs.
        (K::Tuple(x), K::Tuple(y)) => {
            Rc::ptr_eq(x, y)
                || x.len() == y.len() && x.iter().zip(y.iter()).all(|(p, q)| key_eq(p, q))
        }
        (K::Str(x), K::Str(y)) => x == y,
        (K::Num(x), K::Num(y)) => x.ptr_eq(y) || numbers::number_eq(x, y),
        (K::Num(_), _) | (_, K::Num(_)) => {
            not_ported("sort key: a SymPy Number compared with a Python value")
        }
        (K::Str(_) | K::Tuple(_), _) | (_, K::Str(_) | K::Tuple(_)) => false,
        _ => {
            let (x, y) = (py_num(a).expect("number"), py_num(b).expect("number"));
            py_num_cmp(&x, &y) == Some(Ordering::Equal)
        }
    }
}

/// A hash of what [`key_eq`] looks at in the strings of a key; numbers of
/// different types can be equal, so they do not count.
pub(crate) fn key_hash(k: &SortKey) -> u64 {
    fn add(k: &SortKey, h: &mut FxHasher) {
        match k {
            SortKey::Tuple(v) => {
                v.len().hash(h);
                v.iter().for_each(|k| add(k, h));
            }
            SortKey::Str(s) => s.hash(h),
            _ => {}
        }
    }
    let mut h = FxHasher::default();
    add(k, &mut h);
    h.finish()
}

/// Python's `a < b` on sort keys (`TypeError` on mismatched types).
pub fn key_lt(a: &SortKey, b: &SortKey) -> bool {
    key_unequal_lt(a, b).unwrap_or(false)
}

/// `None` if `a == b`, else `a < b`: both in one pass, as the first items
/// that differ decide.
fn key_unequal_lt(a: &SortKey, b: &SortKey) -> Option<bool> {
    use SortKey as K;
    if let (K::Tuple(x), K::Tuple(y)) = (a, b) {
        if Rc::ptr_eq(x, y) {
            return None;
        }
        // If no item differs, the shorter tuple is smaller.
        let first = x
            .iter()
            .zip(y.iter())
            .find_map(|(p, q)| key_unequal_lt(p, q));
        return first.or_else(|| (x.len() != y.len()).then_some(x.len() < y.len()));
    }
    if key_eq(a, b) {
        return None;
    }
    Some(match (a, b) {
        (K::Str(x), K::Str(y)) => x < y,
        (K::Num(x), K::Num(y)) => numbers::number_lt(x, y),
        _ => match (py_num(a), py_num(b)) {
            (Some(x), Some(y)) => py_num_cmp(&x, &y) == Some(Ordering::Less),
            _ => raise(
                ErrorKind::TypeError,
                "'<' not supported between instances of different types",
            ),
        },
    })
}

/// `args.sort(key=_args_sortkey)`: sort by `Basic.compare`
/// (`cmp_to_key(Basic.compare)`).
pub fn sort_args(v: &mut [Expr]) {
    match v {
        [] | [_] => return,
        [a, b] => {
            if compare(b, a) == Ordering::Less {
                std::mem::swap(a, b);
            }
            return;
        }
        // (most often they are in order: this is all of `count_run`)
        _ if v.is_sorted_by(|a, b| compare(b, a) != Ordering::Less) => return,
        _ => {}
    }
    py_sort_by(v, |a, b| compare(a, b) == Ordering::Less);
}

/// `sorted(seq, key=default_sort_key)`.
pub fn sorted_default(v: &mut [Expr]) {
    let keys: Vec<(SortKey, Expr)> = v
        .iter()
        .map(|e| (default_sort_key(e, None), e.clone()))
        .collect();
    let mut keys = keys;
    py_sort_by(&mut keys, |a, b| key_lt(&a.0, &b.0));
    for (slot, (_, e)) in v.iter_mut().zip(keys) {
        *slot = e;
    }
}

// ===========================================================================
// as_ordered_factors, as_ordered_terms, as_terms
// ===========================================================================

/// `expr.as_ordered_factors(order)`.
pub fn as_ordered_factors(e: &Expr, order: Option<&str>) -> Vec<Expr> {
    match info(e).as_ordered_factors() {
        // Return list of ordered factors (if Mul) else [self].
        "Expr.as_ordered_factors" => vec![e.clone()],
        "Mul.as_ordered_factors" => {
            let (mut cpart, ncpart) = e.args_cnc(true);
            let keys = cpart.iter().map(|x| sort_key(x, order)).collect();
            sort_with_keys(&mut cpart, keys, key_lt, false);
            cpart.extend(ncpart);
            cpart
        }
        "" => raise(
            ErrorKind::AttributeError,
            format!(
                "'{}' object has no attribute 'as_ordered_factors'",
                e.class_name()
            ),
        ),
        other => not_ported(other),
    }
}

/// A monomial order from `sympy.polys.orderings`.
#[derive(Clone)]
enum MonomialOrder {
    Lex,
    GradedLex,
    ReversedGradedLex,
    Inverse(Box<MonomialOrder>),
}

/// `monomial_key(order)` for a string (or no) order.
fn monomial_key(order: Option<&str>) -> MonomialOrder {
    use MonomialOrder as M;
    match order {
        None | Some("lex") => M::Lex,
        Some("grlex") => M::GradedLex,
        Some("grevlex") => M::ReversedGradedLex,
        Some("ilex") => M::Inverse(Box::new(M::Lex)),
        Some("igrlex") => M::Inverse(Box::new(M::GradedLex)),
        Some("igrevlex") => M::Inverse(Box::new(M::ReversedGradedLex)),
        Some(other) => raise(
            ErrorKind::ValueError,
            format!("supported monomial orderings are 'lex', 'grlex' and 'grevlex', got {other:?}"),
        ),
    }
}

/// How the exponents of all terms of a sum stand in their keys.
#[derive(Clone, Copy)]
enum Exponents {
    /// All are far from the ends of `i64`, their sums too.
    Small,
    Any,
}

impl Exponents {
    fn of(terms: &[TermData]) -> Exponents {
        let large = |x: &Int| x.bit_length() > 40;
        if terms
            .iter()
            .any(|t| t.monom.0.iter().any(|(_, x)| large(x)))
        {
            Exponents::Any
        } else {
            Exponents::Small
        }
    }

    fn key(self, i: &Int) -> SortKey {
        match self {
            Exponents::Small => SortKey::Int(py_int(i)),
            Exponents::Any => SortKey::Num(Expr::integer(i.clone())),
        }
    }
}

/// The exponents of a term over all generators; the missing ones are 0.
///
/// (Sums with thousands of symbols are common, and each term has few.)
pub(crate) struct Monom(Vec<(u32, Int)>);

impl Monom {
    /// The tuple with an entry for each of `gens` generators.
    pub(crate) fn dense(&self, gens: usize) -> Vec<Int> {
        let mut all = vec![Int::ZERO; gens];
        for (i, x) in &self.0 {
            all[*i as usize] = x.clone();
        }
        all
    }
}

/// What [`TermKey`] compares first: the monomial's key in the given order,
/// negated, without its zeros.
struct MonomKey {
    /// The sums of the exponents that stand before them.
    sum: i64,
    /// The place and the entry, by place.
    entries: Vec<(u32, i64)>,
}

impl MonomKey {
    fn cmp(&self, other: &MonomKey) -> Ordering {
        let entries = || {
            let (mut a, mut b) = (self.entries.iter(), other.entries.iter());
            loop {
                let (x, y) = (a.next(), b.next());
                if x == y {
                    match x {
                        Some(_) => continue,
                        None => return Ordering::Equal,
                    }
                }
                // (at the first place that differs, one of them may have 0)
                let first = x.into_iter().chain(y).map(|e| e.0).min();
                let at = |e: Option<&(u32, i64)>| match e {
                    Some(e) if Some(e.0) == first => e.1,
                    _ => 0,
                };
                return at(x).cmp(&at(y));
            }
        };
        self.sum.cmp(&other.sum).then_with(entries)
    }
}

/// The key by which `as_ordered_terms` sorts.
enum TermKey {
    Small(MonomKey, SortKey),
    Any(SortKey),
}

impl TermKey {
    fn lt(a: &TermKey, b: &TermKey) -> bool {
        match (a, b) {
            (TermKey::Small(x, p), TermKey::Small(y, q)) => match x.cmp(y) {
                Ordering::Equal => key_lt(p, q),
                order => order == Ordering::Less,
            },
            (TermKey::Any(x), TermKey::Any(y)) => key_lt(x, y),
            _ => unreachable!("the terms of one sum"),
        }
    }
}

impl MonomialOrder {
    /// The negated `order(monomial)` of small exponents.
    fn negated(&self, m: &Monom, gens: usize) -> MonomKey {
        use MonomialOrder as M;
        let small = |x: &Int| x.as_i64().expect("a small exponent");
        let mut key = match self {
            M::Lex | M::GradedLex | M::ReversedGradedLex => MonomKey {
                sum: match self {
                    M::Lex => 0,
                    _ => -m.0.iter().map(|(_, x)| small(x)).sum::<i64>(),
                },
                entries: m.0.iter().map(|(i, x)| (*i, -small(x))).collect(),
            },
            M::Inverse(o) => {
                let mut key = o.negated(m, gens);
                key.sum = -key.sum;
                key.entries.iter_mut().for_each(|e| e.1 = -e.1);
                key
            }
        };
        if matches!(self, M::ReversedGradedLex) {
            for e in &mut key.entries {
                *e = (gens as u32 - 1 - e.0, -e.1);
            }
            key.entries.reverse();
        }
        key
    }

    /// `order(monomial)`.
    fn call(&self, m: &[Int], how: Exponents) -> SortKey {
        use MonomialOrder as M;
        let sum = || how.key(&m.iter().cloned().sum());
        let all = || tup(m.iter().map(|i| how.key(i)).collect::<Rc<[_]>>());
        match self {
            M::Lex => all(),
            M::GradedLex => tup([sum(), all()]),
            M::ReversedGradedLex => tup([
                sum(),
                tup(m.iter().rev().map(|i| how.key(&-i)).collect::<Rc<[_]>>()),
            ]),
            M::Inverse(o) => negate(&o.call(m, how)),
        }
    }
}

/// `InverseOrder`'s `inv` and `_parse_order`'s `neg`: negates every int,
/// recursing into tuples.
fn negate(k: &SortKey) -> SortKey {
    rsympy_num::limit::tick();
    match k {
        SortKey::Tuple(v) => tup(v.iter().map(negate).collect::<Rc<[_]>>()),
        SortKey::Int(i) => SortKey::Int(-i),
        SortKey::Num(i) => SortKey::Num(-i),
        _ => unreachable!("monomial keys hold ints"),
    }
}

/// One entry of `as_terms`' result: `(term, ((re, im), monom, ncpart))`.
pub(crate) struct TermData {
    pub(crate) term: Expr,
    pub(crate) coeff: (f64, f64),
    pub(crate) monom: Monom,
    pub(crate) ncpart: Vec<Expr>,
}

/// `Expr._parse_order(order)`'s key applied to a term.
fn term_key(
    monom_key: &MonomialOrder,
    how: Exponents,
    order: Option<&str>,
    gens: usize,
    t: &TermData,
) -> TermKey {
    let (re, im) = t.coeff;
    let ncpart = tup(t
        .ncpart
        .iter()
        .map(|e| sort_key(e, order))
        .collect::<Rc<[_]>>());
    let coeff = tup([
        tup([SortKey::Bool(im != 0.0), SortKey::Float(im)]),
        tup([SortKey::Float(re), SortKey::Float(im)]),
    ]);
    match how {
        Exponents::Small => TermKey::Small(monom_key.negated(&t.monom, gens), tup([ncpart, coeff])),
        Exponents::Any => {
            let monom = negate(&monom_key.call(&t.monom.dense(gens), how));
            TermKey::Any(tup([monom, ncpart, coeff]))
        }
    }
}

fn is_number_or_number_symbol(x: &Expr) -> bool {
    x.is_a(Tag::Number) || x.is_a(Tag::NumberSymbol)
}

/// `sorted(seq, key=lambda x: not isinstance(x, (Number, NumberSymbol)))`.
fn numbers_first(mut v: Vec<Expr>) -> Vec<Expr> {
    let keys: Vec<bool> = v.iter().map(|x| !is_number_or_number_symbol(x)).collect();
    sort_with_keys(&mut v, keys, |a, b| !*a && *b, false);
    v
}

/// `expr.as_ordered_terms(order)` (an Add's terms in printing order).
pub fn as_ordered_terms(e: &Expr, order: Option<&str>) -> Vec<Expr> {
    match info(e).as_ordered_terms() {
        "Expr.as_ordered_terms" => remembered_terms(e, order),
        "" => raise(
            ErrorKind::AttributeError,
            format!(
                "'{}' object has no attribute 'as_ordered_terms'",
                e.class_name()
            ),
        ),
        other => not_ported(other),
    }
}

/// Sums that were ordered lately.
type Ordered = Vec<Option<(Expr, Option<String>, u32, Rc<[Expr]>)>>;

/// How many of them are kept.
const ORDERED: usize = 1 << 7;

thread_local! {
    static LAST_ORDERED: RefCell<Ordered> = const { RefCell::new(Vec::new()) };
}

/// [`expr_as_ordered_terms`], once for all the printers that show the sum:
/// its numeric factors are evaluated for the order.
fn remembered_terms(e: &Expr, order: Option<&str>) -> Vec<Expr> {
    if e.args().is_empty() || crate::memo::paused() {
        return expr_as_ordered_terms(e, order);
    }
    let flags = crate::memo::flags();
    let at = e.hash_value() as usize % ORDERED;
    let known = LAST_ORDERED.with_borrow(|t| {
        let (x, o, f, terms) = t.get(at)?.as_ref()?;
        let found = *f == flags && o.as_deref() == order && crate::memo::same(x, e);
        found.then(|| terms.clone())
    });
    if let Some(terms) = known {
        return terms.to_vec();
    }
    let terms = expr_as_ordered_terms(e, order);
    if !crate::memo::paused() {
        let new = (
            e.clone(),
            order.map(str::to_string),
            flags,
            terms[..].into(),
        );
        let old = LAST_ORDERED.with_borrow_mut(|t| {
            if t.is_empty() {
                t.resize(ORDERED, None);
            }
            t[at].replace(new)
        });
        drop(old);
    }
    terms
}

/// `Expr.as_ordered_terms(order, data=False)`.
fn expr_as_ordered_terms(e: &Expr, order: Option<&str>) -> Vec<Expr> {
    match ordered_term_data(e, order) {
        Ok((terms, _)) => terms.into_iter().map(|t| t.term).collect(),
        Err(terms) => terms,
    }
}

/// `Expr.as_ordered_terms(order, data=True)`: `(ordered, gens)`, or the
/// plain terms it returns for a number and a negative multiple.
pub(crate) fn ordered_term_data(
    e: &Expr,
    order: Option<&str>,
) -> Result<(Vec<TermData>, Vec<Expr>), Vec<Expr>> {
    if order.is_none() && e.is_Add() {
        // Spot the special case of Add(Number, Mul(Number, expr)) with the
        // first number positive and the second number negative
        let add_args = numbers_first(e.add_args());
        if add_args.len() == 2 && is_number_or_number_symbol(&add_args[0]) && add_args[1].is_Mul() {
            let mul_args = numbers_first(add_args[1].mul_args());
            if mul_args.len() == 2
                && mul_args[0].is_a(Tag::Number)
                && add_args[0].is_positive() == Some(true)
                && mul_args[0].is_negative() == Some(true)
            {
                return Err(add_args);
            }
        }
    }
    // key, reverse = self._parse_order(order)
    let (order, reverse) = match order {
        Some(o) => match o.strip_prefix("rev-") {
            Some(rest) => (Some(rest), true),
            None => (Some(o), false),
        },
        None => (None, false),
    };
    let monom_key = monomial_key(order);
    let (terms, gens) = as_terms(e);
    let how = Exponents::of(&terms);
    let sort = |mut ts: Vec<TermData>, reverse: bool| {
        let keys = ts
            .iter()
            .map(|t| term_key(&monom_key, how, order, gens.len(), t))
            .collect();
        sort_with_keys(&mut ts, keys, TermKey::lt, reverse);
        ts
    };
    let ordered = if !terms.iter().any(|t| t.term.is_Order()) {
        sort(terms, reverse)
    } else {
        let (order_terms, others): (Vec<TermData>, Vec<TermData>) =
            terms.into_iter().partition(|t| t.term.is_Order());
        let mut out = sort(others, true);
        out.extend(sort(order_terms, true));
        out
    };
    Ok((ordered, gens))
}

/// `expr.as_terms()`: each term's complex coefficient, monomial over the
/// sorted generators, and non-commutative factors; and the generators.
pub(crate) fn as_terms(e: &Expr) -> (Vec<TermData>, Vec<Expr>) {
    // gens is a set in SymPy; it is sorted by default_sort_key below, so
    // only generators with equal sort keys depend on the set's order.
    // KNOWN LIMITATION: SymPy's order for such ties follows the set's hash
    // order (it changes with PYTHONHASHSEED), so it is `unstable` in the
    // PLAN's sense; here ties keep first-seen order (sorted_default is
    // stable). Vectors whose result depends on it are not generated.
    let mut gens: PyDict<Expr, ()> = PyDict::new();
    type Term = (Expr, (f64, f64), PyDict<Expr, Int>, Vec<Expr>);
    let mut terms: Vec<Term> = Vec::new();
    for term in e.add_args() {
        let (coeff, term_) = term.as_coeff_Mul(false);
        let mut coeff = py_complex(&coeff);
        let mut cpart: PyDict<Expr, Int> = PyDict::new();
        let mut ncpart = Vec::new();
        if !term_.is_cls(C::One) {
            for factor in term_.mul_args() {
                if factor.is_number() {
                    match catch(|| py_complex(&factor)) {
                        Ok(c) => {
                            coeff = complex_mul(coeff, c);
                            continue;
                        }
                        Err(err)
                            if err.kind.is_subclass_of(ErrorKind::TypeError)
                                || err.kind.is_subclass_of(ErrorKind::ValueError) => {}
                        Err(err) => reraise(err),
                    }
                }
                if factor.is_commutative() == Some(true) {
                    let (base, exp) = crate::exprtools::decompose_power_int(&factor);
                    cpart.insert(base.clone(), exp);
                    if gens.get(&base).is_none() {
                        gens.insert(base, ());
                    }
                } else {
                    ncpart.push(factor);
                }
            }
        }
        terms.push((term, coeff, cpart, ncpart));
    }
    let mut gens: Vec<Expr> = gens.iter().map(|(g, ())| g.clone()).collect();
    sorted_default(&mut gens);
    let mut indices: PyDict<Expr, u32> = PyDict::new();
    for (i, g) in gens.iter().enumerate() {
        indices.insert(g.clone(), i as u32);
    }
    let result = terms
        .into_iter()
        .map(|(term, coeff, cpart, ncpart)| {
            let place = |g| *indices.get(g).expect("a generator");
            let mut monom: Vec<_> = cpart.iter().map(|(g, x)| (place(g), x.clone())).collect();
            monom.retain(|(_, x)| *x != Int::ZERO);
            monom.sort_unstable_by_key(|e| e.0);
            TermData {
                term,
                coeff,
                monom: Monom(monom),
                ncpart,
            }
        })
        .collect();
    (result, gens)
}

/// Python's `complex * complex` (CPython 3.13 `_Py_c_prod`).
fn complex_mul(a: (f64, f64), b: (f64, f64)) -> (f64, f64) {
    (a.0 * b.0 - a.1 * b.1, a.0 * b.1 + a.1 * b.0)
}

// ===========================================================================
// complex() and float()
// ===========================================================================

pub use crate::rounding::{py_complex, py_float};

// ===========================================================================
// ordered
// ===========================================================================

/// `_node_count(e)`.
fn node_count(e: &Expr) -> f64 {
    if e.is_Float() {
        return 0.5;
    }
    1.0 + e.args().iter().map(node_count).sum::<f64>()
}

/// `_nodes(e)` for an expression.
pub fn nodes(e: &Expr) -> f64 {
    if e.is_Derivative() {
        // _nodes(e.expr) + sum(i[1] if i[1].is_Number else _nodes(i[1])
        //                      for i in e.variable_count)
        return nodes(e.arg(0))
            + e.args()[1..]
                .iter()
                .map(|i| match i.arg(1).as_int() {
                    Some(n) => n.as_i64().expect("a derivative's order is small") as f64,
                    None => nodes(i.arg(1)),
                })
                .sum::<f64>();
    }
    node_count(e)
}

/// `d = defaultdict(list); for a in seq: d[f(a)].append(a)` followed by
/// `sorted(d.items())`, for keys that are all distinct after grouping (so
/// that the item comparison reduces to the keys').
fn group_and_sort<T, K>(
    seq: Vec<T>,
    f: impl Fn(&T) -> K,
    eq: impl Fn(&K, &K) -> bool,
    lt: impl Fn(&K, &K) -> bool,
) -> Vec<Vec<T>> {
    let mut groups: Vec<(K, Vec<T>)> = Vec::new();
    for a in seq {
        let k = f(&a);
        match groups.iter_mut().find(|(g, _)| eq(g, &k)) {
            Some((_, v)) => v.push(a),
            None => groups.push((k, vec![a])),
        }
    }
    py_sort_by(&mut groups, |a, b| lt(&a.0, &b.0));
    groups.into_iter().map(|(_, v)| v).collect()
}

/// How much of a sort key goes into its first hash.
const HASHED_ITEMS: usize = 48;
/// How many different keys with the same first hash are compared one by one.
/// Beyond that all of each key is hashed: the terms of a long sum can begin
/// alike.
const COMPARED: usize = 8;

/// [`group_and_sort`] by sort keys, which finds the group of an item by a
/// hash of its key, like the dict.
fn group_by_sort_key<T>(seq: Vec<T>, f: impl Fn(&T) -> SortKey) -> Vec<Vec<T>> {
    let hash = |k: &SortKey, mut items: usize| {
        let mut h = FxHasher::default();
        hash_key(k, &mut h, &mut items);
        h.finish()
    };
    let mut groups: Vec<(SortKey, Vec<T>)> = Vec::new();
    // by the first hash; and by the whole one, for those that are too many
    let mut places: HashMap<u64, Vec<usize>> = HashMap::default();
    let mut whole: HashMap<u64, Vec<usize>> = HashMap::default();
    for a in seq {
        let k = f(&a);
        let mut near = places.entry(hash(&k, HASHED_ITEMS)).or_default();
        if near.len() >= COMPARED {
            if near.len() == COMPARED {
                for &i in near.iter() {
                    let all = hash(&groups[i].0, usize::MAX);
                    whole.entry(all).or_default().push(i);
                }
                // (one more than can be there: they are in `whole`)
                near.push(usize::MAX);
            }
            near = whole.entry(hash(&k, usize::MAX)).or_default();
        }
        match near.iter().find(|&&i| key_eq(&groups[i].0, &k)) {
            Some(&i) => groups[i].1.push(a),
            None => {
                near.push(groups.len());
                groups.push((k, vec![a]));
            }
        }
    }
    py_sort_by(&mut groups, |a, b| key_lt(&a.0, &b.0));
    groups.into_iter().map(|(_, v)| v).collect()
}

/// A hash that is the same for keys that are [`key_eq`], of the first `left`
/// items: keys that begin alike are compared, which costs less than to read
/// all of every key.
fn hash_key(k: &SortKey, h: &mut FxHasher, left: &mut usize) {
    // (0.0 and -0.0 are equal)
    let float = |x: f64| (x + 0.0).to_bits();
    *left = left.saturating_sub(1);
    match k {
        SortKey::Tuple(v) => {
            v.len().hash(h);
            for k in v.iter() {
                if *left == 0 {
                    return;
                }
                hash_key(k, h, left);
            }
        }
        SortKey::Str(t) => t.hash(h),
        SortKey::Num(e) if e.is_Rational() || e.is_Float() => {
            float(numbers::number_float(e)).hash(h);
        }
        // (oo, nan, ...)
        SortKey::Num(_) => 0.hash(h),
        SortKey::Int(i) => float(*i as f64).hash(h),
        SortKey::Bool(b) => float(f64::from(u8::from(*b))).hash(h),
        SortKey::Float(x) => float(*x).hash(h),
    }
}

/// `list(ordered(seq, keys, default=default))` for a list of key
/// functions: group by the first key, sort the groups, and break ties in
/// a group with the remaining keys (then, if `default`, with the default
/// keys of [`ordered`]; otherwise ties keep their order).
pub fn ordered_with(
    seq: Vec<Expr>,
    keys: &[&dyn Fn(&Expr) -> SortKey],
    default: bool,
) -> Vec<Expr> {
    let Some((f, rest)) = keys.split_first() else {
        if !default {
            raise(
                ErrorKind::ValueError,
                "if default=False then keys must be provided",
            );
        }
        return ordered(seq);
    };
    let mut out = Vec::new();
    for value in group_by_sort_key(seq, |a| f(a)) {
        if value.len() > 1 {
            if !rest.is_empty() {
                out.extend(ordered_with(value, rest, default));
            } else if default {
                out.extend(ordered(value));
            } else {
                out.extend(value);
            }
        } else {
            out.extend(value);
        }
    }
    out
}

/// `list(ordered(seq, key))` for one key function whose values are
/// compared with `eq` and `lt`: ties are broken by the default keys.
pub(crate) fn ordered_by<K>(
    seq: Vec<Expr>,
    key: impl Fn(&Expr) -> K,
    eq: impl Fn(&K, &K) -> bool,
    lt: impl Fn(&K, &K) -> bool,
) -> Vec<Expr> {
    group_and_sort(seq, key, eq, lt)
        .into_iter()
        .flat_map(ordered)
        .collect()
}

/// `list(ordered(seq))` with the default keys: by `_nodes`, then
/// `default_sort_key`, then input order.
pub fn ordered(seq: Vec<Expr>) -> Vec<Expr> {
    // d[None].extend(seq): a single group.
    if seq.len() <= 1 {
        return seq;
    }
    // ordered(value, (_nodes, default_sort_key), default=False)
    let mut out = Vec::new();
    for group in group_and_sort(seq, nodes, |a, b| a == b, |a, b| a < b) {
        if group.len() > 1 {
            // ordered(value, [default_sort_key], default=False): ties keep
            // their order.
            let groups = group_by_sort_key(group, |e| default_sort_key(e, None));
            out.extend(groups.into_iter().flatten());
        } else {
            out.extend(group);
        }
    }
    out
}

/// The sort key of a Python tuple or list of expressions.
fn sequence_sort_key(name: &str, items: Vec<SortKey>) -> SortKey {
    tup([
        tup([
            SortKey::Int(10),
            SortKey::Int(0),
            SortKey::Str(name.to_string()),
        ]),
        tup([SortKey::Int(items.len() as i64), tup(items)]),
        one_sort_key(),
        SortKey::Num(s::one()),
    ])
}

/// `list(ordered(seq))` for `(tuple, list)` pairs of expressions, such as
/// the items of `radsimp`'s `collected` dict.
pub(crate) fn ordered_pairs(seq: Vec<(Vec<Expr>, Vec<Expr>)>) -> Vec<(Vec<Expr>, Vec<Expr>)> {
    let count = |v: &[Expr]| 1.0 + v.iter().map(nodes).sum::<f64>();
    let keys = |v: &[Expr]| v.iter().map(|e| default_sort_key(e, None)).collect();
    let key = |p: &(Vec<Expr>, Vec<Expr>)| {
        let items = vec![
            sequence_sort_key("tuple", keys(&p.0)),
            sequence_sort_key("list", keys(&p.1)),
        ];
        sequence_sort_key("tuple", items)
    };
    group_and_sort(
        seq,
        |p| count(&p.0) + count(&p.1),
        |a, b| a == b,
        |a, b| a < b,
    )
    .into_iter()
    .flat_map(|g| group_by_sort_key(g, key))
    .flatten()
    .collect()
}

/// `list(ordered(rows))` for tuples of one length; `items` gives the items
/// of a row as SymPy objects (a Python int or bool sympified, as
/// `default_sort_key` does).
pub(crate) fn ordered_rows<T>(rows: Vec<T>, items: impl Fn(&T) -> Vec<Expr>) -> Vec<T> {
    let size = |row: &T| items(row).iter().map(nodes).sum::<f64>();
    let key = |row: &T| -> Vec<SortKey> {
        items(row)
            .iter()
            .map(|e| default_sort_key(e, None))
            .collect()
    };
    let eq = |a: &Vec<SortKey>, b: &Vec<SortKey>| a.iter().zip(b).all(|(x, y)| key_eq(x, y));
    let lt = |a: &Vec<SortKey>, b: &Vec<SortKey>| {
        a.iter()
            .zip(b)
            .find(|(x, y)| !key_eq(x, y))
            .is_some_and(|(x, y)| key_lt(x, y))
    };
    group_and_sort(rows, size, |a, b| a == b, |a, b| a < b)
        .into_iter()
        .flat_map(|group| group_and_sort(group, key, eq, lt))
        .flatten()
        .collect()
}

#[cfg(debug_assertions)]
pub(crate) mod tests {
    use super::*;

    /// Keys that begin alike, more of them than are compared one by one, and
    /// each of them three times.
    pub(crate) fn groups_of_keys_that_begin_alike() {
        let x = crate::symbol::symbol("x");
        let names = ["a", "b", "c", "d", "e", "f", "g"];
        let start = names
            .iter()
            .fold(s::one(), |p, n| p * crate::symbol::symbol(n));
        let terms: Vec<Expr> = (0..120).map(|i| &start * x.powi(1 + i * 7 % 40)).collect();
        let key = |e: &Expr| default_sort_key(e, None);
        let hash = |e: &Expr| {
            let mut h = FxHasher::default();
            hash_key(&key(e), &mut h, &mut { HASHED_ITEMS });
            h.finish()
        };
        assert_eq!(hash(&terms[0]), hash(&terms[1]), "they don't begin alike");
        let groups = group_by_sort_key(terms.clone(), key);
        assert_eq!(groups.len(), 40);
        assert_eq!(groups, group_and_sort(terms, key, key_eq, key_lt));
    }
}
