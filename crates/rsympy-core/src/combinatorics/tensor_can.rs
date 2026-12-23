//! `combinatorics.tensor_can`: the Butler-Portugal algorithm, on array
//! forms ([`Perm`]).
//!
//! A tensor with `n` indices is a permutation of size `n + 2`; the last two
//! points hold its sign.

use super::perm_af::*;
use crate::error::{ErrorKind, raise};

/// The symmetry of a metric, or how component tensors commute: `None`: no
/// symmetry, 0: symmetric or commuting, 1: antisymmetric or anticommuting.
pub type Sym = Option<i64>;

/// A base and strong generating set.
pub type Bsgs = (Vec<usize>, Vec<Perm>);

/// One of the `v` of `canonicalize`: `(base_i, gens_i, n_i, sym_i)`.
#[derive(Clone, Debug, PartialEq)]
pub struct Component {
    pub base: Vec<usize>,
    pub gens: Vec<Perm>,
    pub n: usize,
    pub sym: Sym,
    /// `base` is a SymPy `Tuple`. `_is_minimal_bsgs` compares it with a list,
    /// which is never equal, so another BSGS is worked out in any case.
    pub tuple_base: bool,
}

/// The arguments `dummies` and `msym` of `canonicalize`.
#[derive(Clone, Debug, PartialEq)]
pub enum Dummies {
    /// One type of index: a list of indices and an integer (or None).
    One(Vec<usize>, Sym),
    /// Lists, with one item for each type of index.
    Many(Vec<Vec<usize>>, Vec<Sym>),
}

/// `gens[0].size`.
fn degree(gens: &[Perm]) -> usize {
    match gens.first() {
        Some(g) => g.len(),
        None => index_error(),
    }
}

fn index_error() -> ! {
    raise(ErrorKind::IndexError, "list index out of range")
}

/// `dummy_sgs(dummies, sym, n)`.
pub fn dummy_sgs(dummies: &[usize], sym: Sym, n: usize) -> Vec<Perm> {
    if dummies.len() > n {
        raise(ErrorKind::ValueError, "List too large");
    }
    let mut res = vec![];
    // exchange of contravariant and covariant indices
    if sym.is_some() {
        for &j in dummies.iter().step_by(2) {
            let mut a = identity(n + 2);
            if sym == Some(1) {
                a.swap(n, n + 1);
            }
            if j + 1 >= a.len() {
                index_error();
            }
            a.swap(j, j + 1);
            res.push(a);
        }
    }
    // rename dummy indices
    let end = dummies.len().saturating_sub(3);
    for &j in dummies[..end].iter().step_by(2) {
        let mut a = identity(n + 2);
        if j + 3 >= a.len() {
            index_error();
        }
        a.swap(j, j + 2);
        a.swap(j + 1, j + 3);
        res.push(a);
    }
    res
}

/// `_min_dummies(dummies, sym, indices)`.
pub fn min_dummies(dummies: &[Vec<usize>], indices: &[usize]) -> Vec<usize> {
    indices
        .iter()
        .map(|i| match dummies.iter().find(|dx| dx.contains(i)) {
            Some(dx) => *dx.iter().min().expect("not empty"),
            None => *i,
        })
        .collect()
}

/// `_dumx_remove(dumx, dumx_flat, p0)`.
fn dumx_remove(dumx: &mut [Vec<usize>], p0: usize) {
    for dx in dumx {
        let Some(k) = dx.iter().position(|&x| x == p0) else {
            continue;
        };
        let k = k - k % 2;
        if k + 1 >= dx.len() {
            index_error();
        }
        dx.drain(k..k + 2);
    }
}

/// `transversal2coset(size, base, transversal)`.
pub fn transversal2coset(
    size: usize,
    base: &[usize],
    transversal: &[Transversal],
) -> Vec<Vec<Perm>> {
    let mut a = vec![];
    let mut j = 0;
    for i in 0..size {
        if base.contains(&i) {
            let Some(t) = transversal.get(j) else {
                index_error()
            };
            let mut v: Vec<Perm> = t.iter().map(|(_, p)| p.clone()).collect();
            v.sort();
            a.push(v);
            j += 1;
        } else {
            a.push(vec![identity(size)]);
        }
    }
    let trivial = [identity(size)];
    match a.iter().rposition(|x| x[..] != trivial) {
        Some(j) => a.truncate(j + 1),
        // `while a[j] == ...: j -= 1` runs out of the list
        None => index_error(),
    }
    a
}

/// `double_coset_can_rep(dummies, sym, b_S, sgens, S_transversals, g)`;
/// `None` is its 0: the tensor is zero.
pub fn double_coset_can_rep(
    dummies: &[Vec<usize>],
    sym: &[Sym],
    b_s: &[usize],
    sgens: &[Perm],
    s_transversals: &[Transversal],
    g: &Perm,
) -> Option<Perm> {
    let size = g.len();
    let num_dummies = size - 2;
    let indices = identity(num_dummies);
    let all_metrics_with_sym = sym.iter().all(Option::is_some);
    let mut dumx = dummies.to_vec();
    let mut b_s = b_s.to_vec();
    let mut sgensx = sgens.to_vec();
    let s_transversals = if b_s.is_empty() {
        vec![]
    } else {
        transversal2coset(size, &b_s, s_transversals)
    };
    // strong generating set for D
    let dummy_gens = |dumx: &[Vec<usize>]| -> Vec<Perm> {
        sym.iter()
            .zip(dumx)
            .flat_map(|(s, dx)| dummy_sgs(dx, *s, num_dummies))
            .collect()
    };
    let mut dsgsx = dummy_gens(&dumx);
    let idn = identity(size);
    // (s, d, h) where h = d*g*s
    let mut tab = vec![(idn.clone(), idn.clone(), g.clone())];
    for b in 0..size - 2 {
        let testb = b_s.contains(&b) && !sgensx.is_empty();
        let deltab = if testb {
            // (a set in SymPy; its order does not change the result)
            let mut v = orbit(size, &sgensx, b);
            v.sort();
            v
        } else {
            vec![b]
        };
        // p1 = min(IMAGES) = min(Union D_p*h*deltab for h in TAB)
        let md = if all_metrics_with_sym {
            min_dummies(&dumx, &indices)
        } else {
            (0..size - 2)
                .map(|ii| {
                    orbit(size, &dsgsx, ii)
                        .into_iter()
                        .min()
                        .expect("not empty")
                })
                .collect()
        };
        let at = |h: &Perm, x: usize| match md.get(h[x]) {
            Some(&m) => m,
            None => index_error(),
        };
        let lowest = |h: &Perm| deltab.iter().map(|&x| at(h, x)).min().expect("not empty");
        let Some(p_i) = tab.iter().map(|(_, _, h)| lowest(h)).min() else {
            raise(ErrorKind::ValueError, "min() arg is an empty sequence")
        };
        let dxtrav: Option<Vec<Perm>> = (!dsgsx.is_empty()).then(|| {
            orbit_transversal(size, &dsgsx, p_i)
                .iter()
                .map(|(_, x)| af_invert(x))
                .collect()
        });
        // compute the orbit of p_i
        let deltap: Vec<usize> = match dumx.iter().position(|dx| dx.contains(&p_i)) {
            Some(ii) if sym[ii].is_some() => dumx[ii].clone(),
            // all the even indices if p_i is even, else all the odd ones
            Some(ii) => {
                let k = dumx[ii].iter().position(|&x| x == p_i).expect("found") % 2;
                dumx[ii].iter().skip(k).step_by(2).copied().collect()
            }
            None => vec![p_i],
        };
        let mut tab1: Vec<(Perm, Perm, Perm)> = vec![];
        while let Some((s, d, h)) = tab.pop() {
            if lowest(&h) != p_i {
                continue;
            }
            // NEXT = s*deltab1 intersection (d*g)**-1*deltap
            let dg = af_rmul(&d, g);
            let dginv = af_invert(&dg);
            let gdeltap: Vec<usize> = deltap.iter().map(|&x| dginv[x]).collect();
            let next = deltab
                .iter()
                .filter(|&&x| at(&h, x) == p_i)
                .map(|&x| s[x])
                .filter(|x| gdeltap.contains(x));
            for j in next {
                let s1 = if testb {
                    // solve s1*b = j with s1 = s*sx
                    let Some(cosets) = s_transversals.get(b) else {
                        index_error()
                    };
                    match cosets.iter().find(|h| s[h[b]] == j) {
                        Some(sx) => af_rmul(&s, sx),
                        None => continue,
                    }
                } else {
                    s.clone()
                };
                // solve d1*g*j = p_i with d1 = dx*d
                let dx = match &dxtrav {
                    Some(t) => match t.iter().find(|h| h[dg[j]] == p_i) {
                        Some(dx) => dx,
                        None => continue,
                    },
                    None if p_i != dg[j] => continue,
                    None => &idn,
                };
                let d1 = af_rmul(dx, &d);
                let h1 = s1.iter().map(|&ix| d1[g[ix]]).collect();
                tab1.push((s1, d1, h1));
            }
        }
        // if TAB contains equal permutations, keep only one of them;
        // if TAB contains equal permutations up to the sign, return 0
        tab1.sort_by(|x, y| x.2.cmp(&y.2));
        let mut prev = vec![0; size];
        while let Some((s, d, h)) = tab1.pop() {
            let same = h[..size - 2] == prev[..size - 2];
            if same && h[size - 1] != prev[size - 1] {
                return None;
            }
            prev.clone_from(&h);
            if !same {
                tab.push((s, d, h));
            }
        }
        // stabilize the SGS
        sgensx.retain(|h| h[b] == b);
        if let Some(k) = b_s.iter().position(|&x| x == b) {
            b_s.remove(k);
        }
        dumx_remove(&mut dumx, p_i);
        dsgsx = dummy_gens(&dumx);
    }
    match tab.into_iter().next() {
        Some((_, _, h)) => Some(h),
        None => index_error(),
    }
}

/// `canonical_free(base, gens, g, num_free)`.
pub fn canonical_free(base: &[usize], gens: &[Perm], g: &Perm, num_free: usize) -> Perm {
    if base.is_empty() {
        return g.clone();
    }
    let size = g.len();
    let mut h = g.clone();
    for transv in get_transversals(base, gens) {
        let mut h_i = vec![size; num_free];
        let mut s = None;
        // find the element s such that _af_rmul(h, s) has its free elements
        // with the lowest position in h
        for (_, sk) in &transv {
            let h1 = af_rmul(&h, sk);
            let hi: Vec<usize> = (0..num_free)
                .map(|ix| match h1.iter().position(|&x| x == ix) {
                    Some(p) => p,
                    None => raise(ErrorKind::ValueError, "not in list"),
                })
                .collect();
            if hi < h_i {
                h_i = hi;
                s = Some(sk);
            }
        }
        if let Some(s) = s {
            h = af_rmul(&h, s);
        }
    }
    h
}

/// `_get_map_slots(size, fixed_slots)`.
fn get_map_slots(size: usize, fixed_slots: &[usize]) -> Vec<usize> {
    let mut res = identity(size);
    let mut pos = 0;
    for (i, r) in res.iter_mut().enumerate() {
        if !fixed_slots.contains(&i) {
            *r = pos;
            pos += 1;
        }
    }
    res
}

/// `_lift_sgens(size, fixed_slots, free, s)`.
fn lift_sgens(size: usize, fixed_slots: &[usize], free: &[usize], s: &[usize]) -> Perm {
    let mut fd: Vec<(usize, usize)> = fixed_slots
        .iter()
        .copied()
        .zip(free.iter().copied())
        .collect();
    fd.sort();
    let (mut j, mut k) = (0, 0);
    (0..size)
        .map(|i| {
            if fixed_slots.contains(&i) {
                k += 1;
                fd[k - 1].1
            } else {
                j += 1;
                s[j - 1] + free.len()
            }
        })
        .collect()
}

/// `canonicalize(g, dummies, msym, *v)`; `None` is its 0: the tensor is
/// zero.
pub fn canonicalize(g: &Perm, dummies: &Dummies, v: &[Component]) -> Option<Perm> {
    let bad = |s: &Sym| !matches!(s, None | Some(0 | 1));
    let (dummy_lists, msym) = match dummies {
        Dummies::One(d, m) => {
            if bad(m) {
                raise(ErrorKind::ValueError, "msym must be 0, 1 or None");
            }
            (vec![d.clone()], vec![*m])
        }
        Dummies::Many(d, m) => {
            if m.iter().any(bad) {
                raise(ErrorKind::ValueError, "msym entries must be 0, 1 or None");
            }
            if d.len() != m.len() {
                raise(
                    ErrorKind::ValueError,
                    "dummies and msym must have the same number of elements",
                );
            }
            (d.clone(), m.clone())
        }
    };
    let size = g.len();
    let mut v1 = vec![];
    for t in v {
        // the BSGS must be minimal for double_coset_can_rep
        let (base, gens) = if !t.tuple_base && is_minimal_bsgs(&t.base, &t.gens) {
            (t.base.clone(), t.gens.clone())
        } else {
            match get_minimal_bsgs(&t.base, &t.gens) {
                Some(b) => b,
                None => return canonicalize_naive(g, dummies, v),
            }
        };
        v1.push((base, gens, vec![vec![]; t.n], t.sym));
    }
    let flat_dummies: Vec<usize> = dummy_lists.iter().flatten().copied().collect();
    if let (Some(&a), Some(&b)) = (flat_dummies.first(), flat_dummies.last())
        && !flat_dummies.iter().copied().eq(a..b + 1)
    {
        raise(ErrorKind::ValueError, "dummies is not valid");
    }
    // slot symmetry of the tensor
    let (size1, sbase, sgens) = gens_products(&v1);
    if size != size1 {
        raise(
            ErrorKind::ValueError,
            format!("g has size {size}, generators have size {size1}"),
        );
    }
    let free: Vec<usize> = (0..size - 2)
        .filter(|i| !flat_dummies.contains(i))
        .collect();
    let num_free = free.len();
    // g1 minimal tensor under slot symmetry
    let g1 = canonical_free(&sbase, &sgens, g, num_free);
    if flat_dummies.is_empty() {
        return Some(g1);
    }
    let negative = g1[size - 1] != size - 1;
    // The free indices are kept fixed: the slots they are in, for each
    // component tensor.
    let mut start = 0;
    for (t, w) in v.iter().zip(&mut v1) {
        let len_tens = degree(&t.gens) - 2;
        let mut free_i = vec![];
        for _ in 0..t.n {
            let h = &g1[start..start + len_tens];
            free_i.push(
                free.iter()
                    .filter_map(|k| h.iter().position(|x| x == k))
                    .collect::<Vec<_>>(),
            );
            start += len_tens;
        }
        *w = (t.base.clone(), t.gens.clone(), free_i, t.sym);
    }
    // BSGS of the tensor with fixed free indices
    let (size, sbase, sgens) = gens_products(&v1);
    // reduce the permutations getting rid of the free indices
    let pos_free: Vec<usize> = (0..num_free)
        .map(|x| match g1.iter().position(|&y| y == x) {
            Some(p) => p,
            None => raise(ErrorKind::ValueError, "not in list"),
        })
        .collect();
    let size_red = size - num_free;
    let mut g1_red: Perm = g1
        .iter()
        .filter(|x| flat_dummies.contains(x))
        .map(|x| x - num_free)
        .collect();
    if negative {
        g1_red.extend([size_red - 1, size_red - 2]);
    } else {
        g1_red.extend([size_red - 2, size_red - 1]);
    }
    let map_slots = get_map_slots(size, &pos_free);
    let reduce = |p: &[usize]| -> Vec<usize> {
        p.iter()
            .filter(|i| !pos_free.contains(i))
            .map(|&i| map_slots[i])
            .collect()
    };
    let sbase_red = reduce(&sbase);
    let sgens_red: Vec<Perm> = sgens.iter().map(|y| reduce(y)).collect();
    let dummies_red: Vec<Vec<usize>> = dummy_lists
        .iter()
        .map(|y| y.iter().map(|x| x - num_free).collect())
        .collect();
    let transv_red = get_transversals(&sbase_red, &sgens_red);
    let g2 = double_coset_can_rep(
        &dummies_red,
        &msym,
        &sbase_red,
        &sgens_red,
        &transv_red,
        &g1_red,
    )?;
    // lift to the case with the free indices
    Some(lift_sgens(size, &pos_free, &free, &g2))
}

/// `perm_af_direct_product(gens1, gens2, signed)`.
pub fn perm_af_direct_product(gens1: &[Perm], gens2: &[Perm], signed: bool) -> Vec<Perm> {
    let s = if signed { 2 } else { 0 };
    let n1 = gens1[0].len() - s;
    let n2 = gens2[0].len() - s;
    let first = gens1.iter().map(|g| {
        let mut a = g[..g.len() - s].to_vec();
        a.extend(n1..n1 + n2);
        a.extend(g[g.len() - s..].iter().map(|x| x + n2));
        a
    });
    let second = gens2
        .iter()
        .map(|g| (0..n1).chain(g.iter().map(|x| x + n1)).collect());
    first.chain(second).collect()
}

/// `bsgs_direct_product(base1, gens1, base2, gens2, signed)`.
pub fn bsgs_direct_product(
    base1: &[usize],
    gens1: &[Perm],
    base2: &[usize],
    gens2: &[Perm],
    signed: bool,
) -> Bsgs {
    let n1 = gens1[0].len() - if signed { 2 } else { 0 };
    let mut base = base1.to_vec();
    base.extend(base2.iter().map(|x| x + n1));
    let mut gens = perm_af_direct_product(gens1, gens2, signed);
    let id_af = identity(degree(&gens));
    gens.retain(|h| *h != id_af);
    if gens.is_empty() {
        gens.push(id_af);
    }
    (base, gens)
}

/// `get_symmetric_group_sgs(n, antisym)`.
pub fn get_symmetric_group_sgs(n: usize, antisym: bool) -> Bsgs {
    if n == 1 {
        return (vec![], vec![identity(3)]);
    }
    let m = n.saturating_sub(1);
    let gens = (0..m)
        .map(|i| {
            let mut a = identity(n + 2);
            a.swap(i, i + 1);
            if antisym {
                a.swap(n, n + 1);
            }
            a
        })
        .collect();
    (identity(m), gens)
}

/// `riemann_bsgs`: the slot symmetries of the Riemann tensor.
pub fn riemann_bsgs() -> Bsgs {
    (
        vec![0, 2],
        vec![
            vec![1, 0, 2, 3, 5, 4],
            vec![0, 1, 3, 2, 5, 4],
            vec![2, 3, 0, 1, 4, 5],
        ],
    )
}

/// `get_transversals(base, gens)`.
pub fn get_transversals(base: &[usize], gens: &[Perm]) -> Vec<Transversal> {
    if base.is_empty() {
        return vec![];
    }
    let stabs = distribute_gens_by_base(base, gens);
    let degree = stabs[0][0].len();
    base.iter()
        .zip(&stabs)
        .map(|(&b, s)| orbit_transversal(degree, s, b))
        .collect()
}

/// `_is_minimal_bsgs(base, gens)`.
pub fn is_minimal_bsgs(base: &[usize], gens: &[Perm]) -> bool {
    let mut base1 = vec![];
    let mut sgs1: Vec<&Perm> = gens.iter().collect();
    for i in 0..degree(gens) {
        if !sgs1.iter().all(|h| h[i] == i) {
            base1.push(i);
            sgs1.retain(|h| h[i] == i);
        }
    }
    base1 == base
}

/// `get_minimal_bsgs(base, gens)`.
pub fn get_minimal_bsgs(_base: &[usize], gens: &[Perm]) -> Option<Bsgs> {
    let (base, gens) = schreier_sims_incremental(&group_generators(gens), &[]);
    is_minimal_bsgs(&base, &gens).then_some((base, gens))
}

/// `tensor_gens(base, gens, list_free_indices, sym)`: `(size, base, gens)`.
pub fn tensor_gens(
    base: &[usize],
    gens: &[Perm],
    list_free_indices: &[Vec<usize>],
    sym: Sym,
) -> (usize, Vec<usize>, Vec<Perm>) {
    let get_bsgs = |free_indices: &[usize]| -> Bsgs {
        if free_indices.is_empty() {
            (base.to_vec(), gens.to_vec())
        } else {
            schreier_sims_incremental(&pointwise_stabilizer(gens, free_indices), &[])
        }
    };
    let mut size = degree(gens);
    // no slot symmetry for the component tensors, no commutation symmetry
    if base.is_empty() && list_free_indices.iter().filter(|x| x.is_empty()).count() < 2 {
        let size = list_free_indices.len() * (size - 2) + 2;
        return (size, vec![], vec![identity(size)]);
    }
    let id_af = identity(size);
    let num_indices = size - 2;
    let Some(first) = list_free_indices.first() else {
        index_error()
    };
    // the indices of component tensors without fixed indices
    let mut no_free: Vec<Vec<usize>> = vec![];
    if first.is_empty() {
        no_free.push(identity(num_indices));
    }
    let (mut res_base, mut res_gens) = get_bsgs(first);
    for free in &list_free_indices[1..] {
        let (base1, gens1) = get_bsgs(free);
        (res_base, res_gens) = bsgs_direct_product(&res_base, &res_gens, &base1, &gens1, true);
        if free.is_empty() {
            no_free.push((size - 2..size - 2 + num_indices).collect());
        }
        size += num_indices;
    }
    let nr = size - 2;
    // (`id_af` keeps the size of the first tensor)
    res_gens.retain(|h| *h != id_af);
    // if there are no commuting tensors stop here
    if sym.is_none() || no_free.is_empty() {
        if res_gens.is_empty() {
            res_gens.push(id_af);
        }
        return (size, res_base, res_gens);
    }
    // the generators that (anti)commute the component tensors
    let mut base_comm = vec![];
    for w in no_free.windows(2) {
        let (ind1, ind2) = (&w[0], &w[1]);
        let (Some(&start), Some(&end)) = (ind1.first(), ind2.last()) else {
            index_error()
        };
        let mut a = identity(start);
        a.extend(ind2);
        a.extend(ind1);
        base_comm.push(start);
        a.extend(end + 1..nr);
        if sym == Some(0) {
            a.extend([nr, nr + 1]);
        } else {
            a.extend([nr + 1, nr]);
        }
        res_gens.push(a);
    }
    for i in base_comm {
        if !res_base.contains(&i) {
            res_base.push(i);
        }
    }
    res_base.sort();
    if res_gens.is_empty() {
        res_gens.push(id_af);
    }
    (size, res_base, res_gens)
}

/// One of the `v` of `gens_products`: `(base, gens, free_indices, sym)`.
pub type Fixed = (Vec<usize>, Vec<Perm>, Vec<Vec<usize>>, Sym);

/// `gens_products(*v)`.
pub fn gens_products(v: &[Fixed]) -> (usize, Vec<usize>, Vec<Perm>) {
    let Some((base, gens, free, sym)) = v.first() else {
        raise(ErrorKind::IndexError, "tuple index out of range")
    };
    let (_, mut res_base, mut res_gens) = tensor_gens(base, gens, free, *sym);
    for (base, gens, free, sym) in &v[1..] {
        let (_, base, gens) = tensor_gens(base, gens, free, *sym);
        (res_base, res_gens) = bsgs_direct_product(&res_base, &res_gens, &base, &gens, true);
    }
    // (SymPy means to drop the identity here, but compares permutations with
    // a list, so nothing is dropped)
    (degree(&res_gens), res_base, res_gens)
}

/// `testutil.canonicalize_naive(g, dummies, sym, *v)`: tries all
/// permutations.
pub fn canonicalize_naive(g: &Perm, dummies: &Dummies, v: &[Component]) -> Option<Perm> {
    let v1: Vec<Fixed> = v
        .iter()
        .map(|t| (t.base.clone(), t.gens.clone(), vec![vec![]; t.n], t.sym))
        .collect();
    let (size, _, sgens) = gens_products(&v1);
    let dgens = match dummies {
        Dummies::One(d, Some(s)) => dummy_sgs(d, Some(*s), size - 2),
        Dummies::One(d, None) => {
            dummy_sgs(d, None, size - 2);
            raise(
                ErrorKind::TypeError,
                "object of type 'NoneType' has no len()",
            )
        }
        // `dummy_sgs` is first called with the lists themselves
        Dummies::Many(d, _) if !d.is_empty() => raise(
            ErrorKind::TypeError,
            "list indices must be integers or slices, not list",
        ),
        Dummies::Many(..) => vec![],
    };
    let dlist = generate(&dgens);
    let mut a: Vec<Perm> = generate(&sgens)
        .iter()
        .flat_map(|s| {
            let h = af_rmul(g, s);
            dlist
                .iter()
                .map(move |d| af_rmul(d, &h))
                .collect::<Vec<_>>()
        })
        .collect();
    a.sort();
    a.dedup();
    let mut prev = &vec![0; size];
    for h in &a {
        if h[..size - 2] == prev[..size - 2] && h[size - 1] != prev[size - 1] {
            return None;
        }
        prev = h;
    }
    a.into_iter().next()
}

/// `testutil.graph_certificate(gr)`, for a graph given as its dict's items.
pub fn graph_certificate(gr: &[(usize, Vec<usize>)]) -> Option<Perm> {
    let mut items = gr.to_vec();
    items.sort_by_key(|x| std::cmp::Reverse(x.1.len()));
    let pvert = af_invert(&items.iter().map(|x| x.0).collect::<Vec<_>>());
    let num_indices: usize = items.iter().map(|x| x.1.len()).sum();
    // for each line between two vertices the even index goes to the vertex
    // which comes first in items, the odd one to the other
    let mut vertices = vec![vec![]; items.len()];
    let mut i = 0;
    for (v, neigh) in &items {
        for v2 in neigh {
            if pvert[*v] < pvert[*v2] {
                vertices[pvert[*v]].push(i);
                vertices[pvert[*v2]].push(i + 1);
                i += 2;
            }
        }
    }
    let mut g: Perm = vertices.concat();
    g.extend([num_indices, num_indices + 1]);
    let mut sorted = g.clone();
    sorted.sort();
    if sorted != identity(num_indices + 2) {
        raise(ErrorKind::AssertionError, "");
    }
    let mut vlen = vec![0; vertices[0].len() + 1];
    for neigh in &vertices {
        match vlen.get_mut(neigh.len()) {
            Some(n) => *n += 1,
            None => index_error(),
        }
    }
    let v: Vec<Component> = vlen
        .iter()
        .enumerate()
        .rev()
        .filter(|(_, n)| **n > 0)
        .map(|(i, &n)| {
            let (base, gens) = get_symmetric_group_sgs(i, false);
            Component {
                base,
                gens,
                n,
                sym: Some(0),
                tuple_base: false,
            }
        })
        .collect();
    canonicalize(&g, &Dummies::One(identity(num_indices), Some(0)), &v)
}
