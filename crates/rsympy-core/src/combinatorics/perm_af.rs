//! The parts of `combinatorics.permutations`, `combinatorics.perm_groups`
//! and `combinatorics.util` that tensor canonicalization uses, on array
//! forms.

use crate::error::{ErrorKind, raise};

/// `Permutation._array_form`.
pub type Perm = Vec<usize>;

/// A transversal as SymPy's dict, in insertion order: `(point, element)`.
pub type Transversal = Vec<(usize, Perm)>;

/// `list(range(n))`.
pub fn identity(n: usize) -> Perm {
    (0..n).collect()
}

/// `Permutation.is_Identity`.
pub fn is_identity(p: &[usize]) -> bool {
    p.iter().enumerate().all(|(i, &x)| i == x)
}

/// `_af_rmul(a, b)`: `[a[i] for i in b]`.
pub fn af_rmul(a: &[usize], b: &[usize]) -> Perm {
    b.iter()
        .map(|&i| match a.get(i) {
            Some(&x) => x,
            None => raise(ErrorKind::IndexError, "list index out of range"),
        })
        .collect()
}

/// `_af_invert(a)`.
pub fn af_invert(a: &[usize]) -> Perm {
    let mut inv = vec![0; a.len()];
    for (i, &x) in a.iter().enumerate() {
        inv[x] = i;
    }
    inv
}

/// `_orbit(degree, generators, alpha)`, in the order it is found.
pub fn orbit(degree: usize, gens: &[Perm], alpha: usize) -> Vec<usize> {
    let mut orb = vec![alpha];
    let mut used = vec![false; degree];
    used[alpha] = true;
    let mut i = 0;
    while i < orb.len() {
        for g in gens {
            let temp = g[orb[i]];
            if !used[temp] {
                orb.push(temp);
                used[temp] = true;
            }
        }
        i += 1;
    }
    orb
}

/// `_orbit_transversal(degree, generators, alpha, pairs=True, af=True)`.
pub fn orbit_transversal(degree: usize, gens: &[Perm], alpha: usize) -> Transversal {
    let mut tr = vec![(alpha, identity(degree))];
    let mut used = vec![false; degree];
    used[alpha] = true;
    let mut i = 0;
    while i < tr.len() {
        for g in gens {
            let temp = g[tr[i].0];
            if !used[temp] {
                let p = af_rmul(g, &tr[i].1);
                tr.push((temp, p));
                used[temp] = true;
            }
        }
        i += 1;
    }
    tr
}

/// `_distribute_gens_by_base(base, gens)`.
pub fn distribute_gens_by_base(base: &[usize], gens: &[Perm]) -> Vec<Vec<Perm>> {
    let base_len = base.len();
    let degree = gens[0].len();
    let mut stabs = vec![vec![]; base_len];
    let mut max_stab_index = 0;
    for gen_ in gens {
        let mut j = 0;
        while j + 1 < base_len && gen_[base[j]] == base[j] {
            j += 1;
        }
        max_stab_index = max_stab_index.max(j);
        for stab in stabs.iter_mut().take(j + 1) {
            stab.push(gen_.clone());
        }
    }
    for stab in stabs.iter_mut().skip(max_stab_index + 1) {
        stab.push(identity(degree));
    }
    stabs
}

fn lookup(t: &Transversal, x: usize) -> Option<&Perm> {
    t.iter().find(|(k, _)| *k == x).map(|(_, p)| p)
}

/// `_strip_af(h, base, orbits, transversals, j)`: `None` is its `False`.
fn strip_af(
    mut h: Perm,
    base: &[usize],
    transversals: &[Transversal],
    j: usize,
) -> (Option<Perm>, usize) {
    for i in j + 1..base.len() {
        let beta = h[base[i]];
        if beta == base[i] {
            continue;
        }
        let Some(u) = lookup(&transversals[i], beta) else {
            return (Some(h), i + 1);
        };
        if h == *u {
            return (None, base.len() + 1);
        }
        h = af_rmul(&af_invert(u), &h);
    }
    (Some(h), base.len() + 1)
}

/// The generators `PermutationGroup(gens)` keeps: no duplicates, and no
/// identity unless it is the only one.
pub fn group_generators(gens: &[Perm]) -> Vec<Perm> {
    let mut out: Vec<Perm> = vec![];
    for g in gens {
        if !out.contains(g) {
            out.push(g.clone());
        }
    }
    if out.is_empty() {
        out.push(vec![]);
    }
    if out.len() > 1 {
        out.retain(|g| !is_identity(g));
    }
    out
}

/// `PermutationGroup.schreier_sims_incremental(base)` of a group with these
/// generators (see [`group_generators`]).
pub fn schreier_sims_incremental(gens: &[Perm], base: &[usize]) -> (Vec<usize>, Vec<Perm>) {
    let degree = gens[0].len();
    let mut base = base.to_vec();
    if gens.len() == 1 && is_identity(&gens[0]) {
        return (base, gens.to_vec());
    }
    let gens: Vec<Perm> = gens.iter().filter(|g| !is_identity(g)).cloned().collect();
    // make sure no generator fixes all base points
    for g in &gens {
        if base.iter().all(|&x| x == g[x]) {
            base.push((0..degree).find(|&x| g[x] != x).expect("not the identity"));
        }
    }
    let mut distr = distribute_gens_by_base(&base, &gens);
    let mut new_gens: Vec<Perm> = vec![];
    let mut transversals: Vec<Transversal> = (0..base.len())
        .map(|i| orbit_transversal(degree, &distr[i], base[i]))
        .collect();
    // amend the stabilizer chain until there are generators for all
    // stabilizers
    let mut level = base.len();
    'main: while level > 0 {
        let i = level - 1;
        let snapshot = transversals[i].clone();
        for (beta, u_beta) in &snapshot {
            for g in &distr[i] {
                let gb = g[*beta];
                let u1 = lookup(&snapshot, gb).expect("the orbit is closed");
                let g1 = af_rmul(g, u_beta);
                if g1 == *u1 {
                    continue;
                }
                // test if the Schreier generator is in the would-be next
                // basic stabilizer
                let schreier_gen = af_rmul(&af_invert(u1), &g1);
                let (h, j) = strip_af(schreier_gen, &base, &transversals, i);
                let Some(h) = h else { continue };
                if j > base.len() {
                    // h fixes all base points
                    match (0..degree).find(|&x| h[x] != x) {
                        Some(moved) => base.push(moved),
                        None => raise(ErrorKind::IndexError, "list index out of range"),
                    }
                    distr.push(vec![]);
                    transversals.push(vec![]);
                }
                new_gens.push(h.clone());
                for l in i + 1..j {
                    distr[l].push(h.clone());
                    transversals[l] = orbit_transversal(degree, &distr[l], base[l]);
                }
                level = j;
                continue 'main;
            }
        }
        level -= 1;
    }
    let mut strong_gens = gens;
    strong_gens.extend(new_gens);
    (base, strong_gens)
}

/// The generators of `PermutationGroup(gens).pointwise_stabilizer(points)`.
pub fn pointwise_stabilizer(gens: &[Perm], points: &[usize]) -> Vec<Perm> {
    let gens = group_generators(gens);
    let (_, strong_gens) = schreier_sims_incremental(&gens, points);
    let mut stab_gens: Vec<Perm> = strong_gens
        .into_iter()
        .filter(|g| points.iter().all(|&p| g[p] == p))
        .collect();
    if stab_gens.is_empty() {
        stab_gens.push(identity(gens[0].len()));
    }
    group_generators(&stab_gens)
}

/// `PermutationGroup(gens).generate(af=True)`: every element, in SymPy's
/// order.
pub fn generate(gens: &[Perm]) -> Vec<Perm> {
    let gens = group_generators(gens);
    let n = gens[0].len();
    let (base, strong_gens) = schreier_sims_incremental(&gens, &[]);
    if base.is_empty() {
        return gens;
    }
    let distr = distribute_gens_by_base(&base, &strong_gens);
    let mut out = vec![identity(n)];
    // u[0][x0] is applied first and varies slowest once reversed:
    // p = u[0][..] * u[1][..] * ... * u[-1][..]
    for i in (0..base.len()).rev() {
        let mut t = orbit_transversal(n, &distr[i], base[i]);
        t.sort_by_key(|(x, _)| *x);
        out = out
            .iter()
            .flat_map(|p| t.iter().map(move |(_, u)| af_rmul(u, p)))
            .collect();
    }
    out
}
