//! `combinatorics.tensor_can`: the canonical form of a tensor monomial
//! under its slot and dummy symmetries.

use rsympy_num::InOrder;
use std::rc::Rc;

use super::group::{self as gr, Group, P, Transversal};
use super::perm::{self as pm, Af};
use super::pyset::PySet;
use crate::error::{ErrorKind, not_ported, raise};

fn value_error(m: impl Into<String>) -> ! {
    raise(ErrorKind::ValueError, m)
}

fn index_error() -> ! {
    raise(ErrorKind::IndexError, "list index out of range")
}

/// The symmetry of a metric: 0, 1 (antisymmetric) or `None`.
pub type Sym = Option<i64>;

/// A tensor type: base, strong generators, how many there are of it (each
/// with its free slots), and how they commute.
pub type Tensors = (Vec<usize>, Vec<P>, Vec<Vec<usize>>, Sym);

/// `dummy_sgs(dummies, sym, n)`.
pub fn dummy_sgs(dummies: &[usize], sym: Sym, n: usize) -> Vec<Af> {
    if dummies.len() > n {
        value_error("List too large");
    }
    let mut res = Vec::new();
    if let Some(sym) = sym {
        for &j in dummies.iter().step_by(2) {
            let mut a = pm::identity(n + 2);
            if sym == 1 {
                a.swap(n, n + 1);
            }
            if j + 1 >= a.len() {
                index_error();
            }
            a.swap(j, j + 1);
            res.push(a);
        }
    }
    for &j in dummies[..dummies.len().saturating_sub(3)].iter().step_by(2) {
        let mut a = pm::identity(n + 2);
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
    (indices.iter())
        .map(|i| {
            (dummies.iter().find(|d| d.contains(i)))
                .and_then(|d| d.iter().min().copied())
                .unwrap_or(*i)
        })
        .collect()
}

/// `_dumx_remove(dumx, dumx_flat, p0)`.
fn dumx_remove(dumx: &mut [Vec<usize>], p0: usize) {
    for dx in dumx {
        if let Some(k) = dx.iter().position(|&x| x == p0) {
            let pair = if k % 2 == 0 {
                dx.get(k + 1)
            } else {
                dx.get(k - 1)
            };
            let pair = *pair.unwrap_or_else(|| index_error());
            dx.retain(|&x| x != p0 && x != pair);
        }
    }
}

/// `transversal2coset(size, base, transversal)`.
pub fn transversal2coset(size: usize, base: &[usize], tr: &[Vec<Af>]) -> Vec<Vec<Af>> {
    let id = vec![pm::identity(size)];
    let mut next = tr.iter();
    let mut a: Vec<Vec<Af>> = (0..size)
        .map(|i| {
            if base.contains(&i) {
                let mut t = next.next().unwrap_or_else(|| index_error()).clone();
                t.in_order();
                t
            } else {
                id.clone()
            }
        })
        .collect();
    while a.last().unwrap_or_else(|| index_error()) == &id {
        a.pop();
    }
    a
}

/// `double_coset_can_rep(...)`; `None` for 0.
pub fn double_coset_can_rep(
    dummies: &[Vec<usize>],
    sym: &[Sym],
    base: &[usize],
    sgens: &[P],
    transversals: &[Vec<Af>],
    g: &[usize],
) -> Option<Af> {
    let size = g.len();
    let n = size - 2;
    let all_sym = sym.iter().all(Option::is_some);
    let mut dumx = dummies.to_vec();
    let mut b_s = base.to_vec();
    let mut sgensx: Vec<P> = sgens.to_vec();
    let cosets = if b_s.is_empty() {
        vec![]
    } else {
        transversal2coset(size, &b_s, transversals)
    };
    let dummy_gens = |dumx: &[Vec<usize>]| -> Vec<P> {
        (dumx.iter().zip(sym))
            .flat_map(|(d, s)| dummy_sgs(d, *s, n))
            .map(Rc::new)
            .collect()
    };
    let mut dsgs = dummy_gens(&dumx);
    let id = pm::identity(size);
    let mut tab: Vec<(Af, Af, Af)> = vec![(id.clone(), id.clone(), g.to_vec())];
    for b in 0..n {
        let testb = b_s.contains(&b) && !sgensx.is_empty();
        let deltab: PySet<usize> = if testb {
            gr::orbit(size, &sgensx, b)
        } else {
            [b].into_iter().collect()
        };
        let md = if all_sym {
            min_dummies(&dumx, &(0..n).collect::<Vec<_>>())
        } else {
            (0..n)
                .map(|i| *gr::orbit_list(size, &dsgs, i).iter().min().expect("itself"))
                .collect()
        };
        let at = |i: usize| *md.get(i).unwrap_or_else(|| index_error());
        let low = |h: &Af| deltab.iter().map(|&x| at(h[x])).min().expect("not empty");
        let p_i = tab
            .iter()
            .map(|t| low(&t.2))
            .min()
            .unwrap_or_else(|| value_error("min() arg is an empty sequence"));
        let dx: Option<Vec<Af>> = (!dsgs.is_empty()).then(|| {
            let t = Transversal::new(size, &dsgs, p_i);
            t.items().map(|(_, p)| pm::invert(p)).collect()
        });
        let deltap: Vec<usize> = match dumx.iter().zip(sym).find(|(d, _)| d.contains(&p_i)) {
            Some((d, Some(_))) => d.clone(),
            Some((d, None)) => {
                let k = d.iter().position(|&x| x == p_i).expect("there") % 2;
                d.iter().skip(k).step_by(2).copied().collect()
            }
            None => vec![p_i],
        };
        let mut next: Vec<(Af, Af, Af)> = Vec::new();
        while let Some((s, d, h)) = tab.pop() {
            if low(&h) != p_i {
                continue;
            }
            let dg = pm::rmul(&d, g);
            let dginv = pm::invert(&dg);
            let gdeltap: Vec<usize> = deltap.iter().map(|&x| dginv[x]).collect();
            for &x in deltab.iter().filter(|x| at(h[**x]) == p_i) {
                let j = s[x];
                if !gdeltap.contains(&j) {
                    continue;
                }
                let s1 = if testb {
                    let c = cosets.get(b).unwrap_or_else(|| index_error());
                    match c.iter().find(|h| s[h[b]] == j) {
                        Some(h) => pm::rmul(&s, h),
                        None => continue,
                    }
                } else {
                    s.clone()
                };
                let d1 = match &dx {
                    Some(dx) => match dx.iter().find(|h| h[dg[j]] == p_i) {
                        Some(h) => h.clone(),
                        None => continue,
                    },
                    None if p_i != dg[j] => continue,
                    None => id.clone(),
                };
                let d1 = pm::rmul(&d1, &d);
                let h1 = s1.iter().map(|&i| d1[g[i]]).collect();
                next.push((s1, d1, h1));
            }
        }
        next.in_order_by(|a, b| a.2.cmp(&b.2));
        let mut prev = vec![0; size];
        while let Some((s, d, h)) = next.pop() {
            if h[..n] == prev[..n] {
                if h[size - 1] != prev[size - 1] {
                    return None;
                }
            } else {
                tab.push((s, d, h.clone()));
            }
            prev = h;
        }
        sgensx.retain(|h| h[b] == b);
        if let Some(k) = b_s.iter().position(|&x| x == b) {
            b_s.remove(k);
        }
        dumx_remove(&mut dumx, p_i);
        dsgs = dummy_gens(&dumx);
    }
    match tab.into_iter().next() {
        Some(t) => Some(t.2),
        None => index_error(),
    }
}

/// `get_transversals(base, gens)`: the elements of each, in their order.
pub fn get_transversals(base: &[usize], gens: &[P]) -> Vec<Transversal> {
    if base.is_empty() {
        return vec![];
    }
    gr::transversals_from_bsgs(base, &gr::distribute_gens(base, gens))
}

fn elements(t: &[Transversal]) -> Vec<Vec<Af>> {
    (t.iter())
        .map(|t| t.items().map(|(_, p)| p.to_vec()).collect())
        .collect()
}

/// `canonical_free(base, gens, g, num_free)`.
pub fn canonical_free(base: &[usize], gens: &[P], g: &[usize], num_free: usize) -> Af {
    let mut h = g.to_vec();
    for t in elements(&get_transversals(base, gens)) {
        let mut best = vec![g.len(); num_free];
        let mut s = None;
        for sk in &t {
            let h1 = pm::rmul(&h, sk);
            let hi: Vec<usize> = (0..num_free)
                .map(|i| match h1.iter().position(|&x| x == i) {
                    Some(p) => p,
                    None => value_error(format!("{i} is not in list")),
                })
                .collect();
            if hi < best {
                best = hi;
                s = Some(sk);
            }
        }
        if let Some(s) = s {
            h = pm::rmul(&h, s);
        }
    }
    h
}

/// `perm_af_direct_product(gens1, gens2, signed)`.
pub fn perm_af_direct_product(gens1: &[Af], gens2: &[Af], signed: bool) -> Vec<Af> {
    let (Some(a), Some(b)) = (gens1.first(), gens2.first()) else {
        index_error();
    };
    let s = if signed { 2 } else { 0 };
    let (n1, n2) = (a.len() - s, b.len() - s);
    let mut out = Vec::new();
    for g in gens1 {
        let mut a = g[..g.len() - s].to_vec();
        a.extend(n1..n1 + n2);
        a.extend(g[g.len() - s..].iter().map(|x| x + n2));
        out.push(a);
    }
    for g in gens2 {
        let mut a = pm::identity(n1);
        a.extend(g.iter().map(|x| x + n1));
        out.push(a);
    }
    out
}

/// `bsgs_direct_product(base1, gens1, base2, gens2, signed)`.
pub fn bsgs_direct_product(
    base1: &[usize],
    gens1: &[P],
    base2: &[usize],
    gens2: &[P],
    signed: bool,
) -> (Vec<usize>, Vec<P>) {
    let s = if signed { 2 } else { 0 };
    let n1 = gens1.first().unwrap_or_else(|| index_error()).len() - s;
    let mut base = base1.to_vec();
    base.extend(base2.iter().map(|x| x + n1));
    let forms = |g: &[P]| -> Vec<Af> { g.iter().map(|p| p.to_vec()).collect() };
    let mut gens = perm_af_direct_product(&forms(gens1), &forms(gens2), signed);
    let size = gens[0].len();
    gens.retain(|g| !pm::is_identity(g));
    if gens.is_empty() {
        gens.push(pm::identity(size));
    }
    (base, gens.into_iter().map(Rc::new).collect())
}

/// `get_symmetric_group_sgs(n, antisym)`.
pub fn symmetric_group_sgs(n: usize, antisym: bool) -> (Vec<usize>, Vec<P>) {
    if n == 1 {
        return (vec![], vec![Rc::new(pm::identity(3))]);
    }
    if n == 0 {
        // range(-1) has nothing
        return (vec![], vec![]);
    }
    let gens = (0..n - 1)
        .map(|i| {
            let mut a = pm::identity(n + 2);
            a.swap(i, i + 1);
            if antisym {
                a.swap(n, n + 1);
            }
            Rc::new(a)
        })
        .collect();
    ((0..n - 1).collect(), gens)
}

/// `riemann_bsgs`.
pub fn riemann_bsgs() -> (Vec<usize>, Vec<P>) {
    let gens = [[1, 0, 2, 3, 5, 4], [0, 1, 3, 2, 5, 4], [2, 3, 0, 1, 4, 5]];
    (
        vec![0, 2],
        gens.iter().map(|g| Rc::new(g.to_vec())).collect(),
    )
}

/// `_is_minimal_bsgs(base, gens)`.
pub fn is_minimal_bsgs(base: &[usize], gens: &[P]) -> bool {
    let size = gens.first().unwrap_or_else(|| index_error()).len();
    let mut base1 = Vec::new();
    let mut sgs: Vec<&P> = gens.iter().collect();
    for i in 0..size {
        if sgs.iter().any(|h| h[i] != i) {
            base1.push(i);
            sgs.retain(|h| h[i] == i);
        }
    }
    base1 == base
}

/// `get_minimal_bsgs(base, gens)`.
pub fn get_minimal_bsgs(gens: &[P]) -> Option<(Vec<usize>, Vec<P>)> {
    let g = Group::new(gens.to_vec());
    let (base, gens, _) = g.schreier_sims_incremental(&[], None);
    is_minimal_bsgs(&base, &gens).then_some((base, gens))
}

/// `tensor_gens(base, gens, list_free_indices, sym)`.
pub fn tensor_gens(t: &Tensors) -> (usize, Vec<usize>, Vec<P>) {
    let (base, gens, free, sym) = t;
    let size = gens.first().unwrap_or_else(|| index_error()).len();
    if base.is_empty() && free.iter().filter(|f| f.is_empty()).count() < 2 {
        let size = free.len() * (size - 2) + 2;
        return (size, vec![], vec![Rc::new(pm::identity(size))]);
    }
    let bsgs = |f: &Vec<usize>| {
        if f.is_empty() {
            return (base.clone(), gens.clone());
        }
        let h = Group::new(gens.clone()).pointwise_stabilizer(f, true);
        let (b, s, _) = h.schreier_sims_incremental(&[], None);
        (b, s)
    };
    let id = pm::identity(size);
    let n = size - 2;
    let mut total = size;
    let mut no_free: Vec<std::ops::Range<usize>> = Vec::new();
    let Some(first) = free.first() else {
        index_error();
    };
    if first.is_empty() {
        no_free.push(0..n);
    }
    let (mut base, mut res) = bsgs(first);
    for f in &free[1..] {
        let (b1, g1) = bsgs(f);
        (base, res) = bsgs_direct_product(&base, &res, &b1, &g1, true);
        if f.is_empty() {
            no_free.push(total - 2..total - 2 + n);
        }
        total += n;
    }
    let nr = total - 2;
    res.retain(|h| **h != id);
    if let Some(sym) = sym
        && !no_free.is_empty()
    {
        for w in no_free.windows(2) {
            let (a1, a2) = (w[0].clone(), w[1].clone());
            let mut a: Af = (0..a1.start).collect();
            a.extend(a2.clone());
            a.extend(a1.clone());
            a.extend(a2.end..nr);
            if *sym == 0 {
                a.extend([nr, nr + 1]);
            } else {
                a.extend([nr + 1, nr]);
            }
            res.push(Rc::new(a));
        }
        for w in no_free.windows(2) {
            if !base.contains(&w[0].start) {
                base.push(w[0].start);
            }
        }
        base.sort_unstable();
    }
    if res.is_empty() {
        res.push(Rc::new(id));
    }
    (total, base, res)
}

/// `gens_products(*v)`.
pub fn gens_products(v: &[Tensors]) -> (usize, Vec<usize>, Vec<P>) {
    let (_, mut base, mut gens) = tensor_gens(match v.first() {
        Some(t) => t,
        None => raise(ErrorKind::IndexError, "tuple index out of range"),
    });
    for t in &v[1..] {
        let (_, b, g) = tensor_gens(t);
        (base, gens) = bsgs_direct_product(&base, &gens, &b, &g, true);
    }
    (gens[0].len(), base, gens)
}

/// `dummies` and `msym` of `canonicalize`: for one type of index, or a list
/// for several.
#[derive(Clone)]
pub enum Dummies {
    One(Vec<usize>, Sym),
    Many(Vec<Vec<usize>>, Vec<Sym>),
}

/// The tensors with no free slot marked, `n_i` of each type.
pub type Counted = (Vec<usize>, Vec<P>, usize, Sym);

fn counted(v: &[Counted]) -> Vec<Tensors> {
    (v.iter())
        .map(|(b, g, n, s)| (b.clone(), g.clone(), vec![vec![]; *n], *s))
        .collect()
}

/// `canonicalize(g, dummies, msym, *v)`; `None` for 0.
pub fn canonicalize(g: &[usize], dummies: &Dummies, v: &[Counted]) -> Option<Af> {
    canonicalize_bases(g, dummies, v, false)
}

/// `canonicalize(g, dummies, msym, *v)`, where the bases in `v` may be SymPy
/// `Tuple`s (as those of a `TensorSymmetry` are). `_is_minimal_bsgs` compares
/// a base with a list, which a `Tuple` never equals, so another BSGS is
/// worked out in any case.
pub fn canonicalize_bases(
    g: &[usize],
    dummies: &Dummies,
    v: &[Counted],
    tuples: bool,
) -> Option<Af> {
    let (dums, msym) = match dummies {
        Dummies::One(d, s) => (vec![d.clone()], vec![*s]),
        Dummies::Many(d, s) => (d.clone(), s.clone()),
    };
    if msym.iter().flatten().any(|s| *s != 0 && *s != 1) {
        value_error("msym must be 0, 1 or None");
    }
    if dums.len() != msym.len() {
        value_error("dummies and msym must have the same number of elements");
    }
    let mut v1 = v.to_vec();
    for t in &mut v1 {
        if tuples || !is_minimal_bsgs(&t.0, &t.1) {
            match get_minimal_bsgs(&t.1) {
                Some((b, g)) => (t.0, t.1) = (b, g),
                None => return canonicalize_naive(g, dummies, v),
            }
        }
    }
    let flat: Vec<usize> = dums.concat();
    if !flat.windows(2).all(|w| w[1] == w[0] + 1) {
        value_error("dummies is not valid");
    }
    let size = g.len();
    let (size1, sbase, sgens) = gens_products(&counted(&v1));
    if size != size1 {
        value_error(format!("g has size {size}, generators have size {size1}"));
    }
    let free: Vec<usize> = (0..size - 2).filter(|i| !flat.contains(i)).collect();
    let num_free = free.len();
    let g1 = canonical_free(&sbase, &sgens, g, num_free);
    if flat.is_empty() {
        return Some(g1);
    }
    let sign = g1[size - 1] != size - 1;
    let mut start = 0;
    let v2: Vec<Tensors> = (v.iter())
        .map(|(b, gens, n, s)| {
            let len = gens[0].len() - 2;
            let slots = (0..*n)
                .map(|_| {
                    let h = &g1[start.min(size)..(start + len).min(size)];
                    start += len;
                    (free.iter())
                        .filter_map(|k| h.iter().position(|x| x == k))
                        .collect()
                })
                .collect();
            (b.clone(), gens.clone(), slots, *s)
        })
        .collect();
    let (size, sbase, sgens) = gens_products(&v2);
    let place = |x: usize| match g1.iter().position(|&y| y == x) {
        Some(i) => i,
        None => value_error(format!("{x} is not in list")),
    };
    let pos_free: Vec<usize> = (0..num_free).map(place).collect();
    let size_red = size - num_free;
    let less = |x: usize| match x.checked_sub(num_free) {
        Some(x) => x,
        None => not_ported("canonicalize with dummies before free indices"),
    };
    let mut g_red: Af = (g1.iter())
        .filter(|x| flat.contains(x))
        .map(|&x| less(x))
        .collect();
    if sign {
        g_red.extend([size_red - 1, size_red - 2]);
    } else {
        g_red.extend([size_red - 2, size_red - 1]);
    }
    // _get_map_slots(size, pos_free)
    let mut slots = pm::identity(size);
    let mut pos = 0;
    for (i, slot) in slots.iter_mut().enumerate() {
        if !pos_free.contains(&i) {
            *slot = pos;
            pos += 1;
        }
    }
    let red = |v: &[usize]| -> Vec<usize> {
        (v.iter())
            .filter(|i| !pos_free.contains(i))
            .map(|&i| slots[i])
            .collect()
    };
    let base_red = red(&sbase);
    let gens_red: Vec<P> = sgens.iter().map(|y| Rc::new(red(y))).collect();
    let dums_red: Vec<Vec<usize>> = (dums.iter())
        .map(|y| y.iter().map(|&x| less(x)).collect())
        .collect();
    let tr = elements(&get_transversals(&base_red, &gens_red));
    let g2 = double_coset_can_rep(&dums_red, &msym, &base_red, &gens_red, &tr, &g_red)?;
    // _lift_sgens(size, pos_free, free, g2)
    let mut fd: Vec<(usize, usize)> = pos_free.iter().copied().zip(free).collect();
    fd.sort_unstable();
    let mut fd = fd.into_iter();
    let mut rest = g2.into_iter();
    Some(
        (0..size)
            .map(|i| {
                if pos_free.contains(&i) {
                    fd.next().unwrap_or_else(|| index_error()).1
                } else {
                    rest.next().unwrap_or_else(|| index_error()) + num_free
                }
            })
            .collect(),
    )
}

/// `testutil.canonicalize_naive(g, dummies, sym, *v)`; `None` for 0.
pub fn canonicalize_naive(g: &[usize], dummies: &Dummies, v: &[Counted]) -> Option<Af> {
    let (size, _, sgens) = gens_products(&counted(v));
    let dgens = match dummies {
        Dummies::One(d, s) => {
            let gens = dummy_sgs(d, *s, size - 2);
            if s.is_none() {
                raise(
                    ErrorKind::TypeError,
                    "object of type 'NoneType' has no len()",
                );
            }
            gens
        }
        // `dummy_sgs` is first called with the lists themselves
        Dummies::Many(d, _) if !d.is_empty() => raise(
            ErrorKind::TypeError,
            "list indices must be integers or slices, not list",
        ),
        Dummies::Many(..) => vec![],
    };
    let s = Group::new(sgens);
    let d = Group::new(dgens.into_iter().map(Rc::new).collect());
    let dlist = d.generate();
    let mut all: std::collections::BTreeSet<Af> = Default::default();
    for x in s.generate() {
        let h = pm::rmul(g, &x);
        all.extend(dlist.iter().map(|d| pm::rmul(d, &h)));
    }
    let mut prev = vec![0; size];
    for h in &all {
        if h[..size - 2] == prev[..size - 2] && h[size - 1] != prev[size - 1] {
            return None;
        }
        prev = h.clone();
    }
    all.into_iter().next()
}

/// `testutil.graph_certificate(gr)`: `gr` gives each vertex its neighbours.
pub fn graph_certificate(graph: &[(usize, Vec<usize>)]) -> Option<Af> {
    let mut items = graph.to_vec();
    items.in_order_by_key(|x| std::cmp::Reverse(x.1.len()));
    let n = items.len();
    if items
        .iter()
        .any(|(v, neigh)| *v >= n || neigh.iter().any(|w| *w >= n))
    {
        // (`pvert[w]` of a vertex that is not there)
        crate::error::raise(
            crate::error::ErrorKind::IndexError,
            "list index out of range",
        );
    }
    let pvert = pm::invert(&items.iter().map(|x| x.0).collect::<Vec<_>>());
    let num: usize = items.iter().map(|x| x.1.len()).sum();
    let mut vertices: Vec<Vec<usize>> = vec![vec![]; items.len()];
    let mut i = 0;
    for (v, neigh) in &items {
        for w in neigh {
            if pvert[*v] < pvert[*w] {
                vertices[pvert[*v]].push(i);
                vertices[pvert[*w]].push(i + 1);
                i += 2;
            }
        }
    }
    let mut g = vertices.concat();
    if g.len() != num {
        raise(ErrorKind::AssertionError, "");
    }
    g.extend([num, num + 1]);
    let most = vertices.first().unwrap_or_else(|| index_error()).len();
    let mut v: Vec<Counted> = Vec::new();
    for i in (0..=most).rev() {
        let n = vertices.iter().filter(|x| x.len() == i).count();
        if n > 0 {
            let (b, s) = symmetric_group_sgs(i, false);
            v.push((b, s, n, Some(0)));
        }
    }
    canonicalize(&g, &Dummies::One((0..num).collect(), Some(0)), &v)
}
