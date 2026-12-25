//! `sympy.polys.solvers`: linear systems over a field, with the sparse
//! elimination of `sympy.polys.matrices.sdm`.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use rsympy_poly::{Dom, El, PolyElem, PolyRing};

use crate::error::{ErrorKind, raise};

/// A row of a sparse matrix: its entries that are not zero, by column.
pub type Row = BTreeMap<usize, El>;

/// `sdm_irref`: the reduced row echelon form's rows and their pivots.
pub struct Rref {
    pub rows: Vec<Row>,
    pub pivots: Vec<usize>,
}

/// `row - c*other`, except for the column `skip`, which `row` loses.
fn eliminate(row: &mut Row, c: &El, other: &Row, skip: usize, k: &Dom) {
    row.remove(&skip);
    for (j, b) in other.iter().filter(|(j, _)| **j != skip) {
        let product = k.mul(c, b);
        let v = match row.get(j) {
            None => k.mul(&k.neg(c), b),
            Some(a) => k.sub(a, &product),
        };
        if v.truthy() {
            row.insert(*j, v);
        } else {
            row.remove(j);
        }
    }
}

/// `sdm_irref(A)`.
pub fn sdm_irref(rows: Vec<Row>, k: &Dom) -> Rref {
    let mut todo: Vec<Row> = rows.into_iter().filter(|r| !r.is_empty()).collect();
    todo.sort_by_key(|r| *r.keys().next().expect("a nonzero row"));
    let mut done: BTreeMap<usize, Row> = BTreeMap::new();
    let mut reduced: BTreeSet<usize> = BTreeSet::new();
    while let Some(mut row) = todo.pop() {
        // Eliminate the columns of all previous pivots
        row.retain(|j, _| !reduced.contains(j));
        let old: Vec<usize> = row
            .keys()
            .filter(|j| done.contains_key(j))
            .copied()
            .collect();
        for j in old {
            if let Some(c) = row.get(&j).cloned() {
                eliminate(&mut row, &c, &done[&j], j, k);
            }
        }
        let Some((&j, lead)) = row.iter().next() else {
            continue;
        };
        let inverse = k.pow(lead, -1);
        for v in row.values_mut() {
            *v = k.mul(v, &inverse);
        }
        // Back-eliminate the column of the new pivot
        for (p, other) in &mut done {
            if let Some(c) = other.get(&j).cloned() {
                eliminate(other, &c, &row, j, k);
                if other.len() == 1 {
                    reduced.insert(*p);
                }
            }
        }
        if row.len() == 1 {
            reduced.insert(j);
        }
        done.insert(j, row);
    }
    let (pivots, rows) = done.into_iter().unzip();
    Rref { rows, pivots }
}

/// `ddm_irref(A)` for rows of `n` columns: over `RR` and `CC` with partial pivoting.
fn ddm_irref(rows: &[Row], n: usize, k: &Dom) -> Rref {
    let partial_pivot = matches!(k, Dom::RR(_) | Dom::CC(_));
    let size = |x: &El| match (k, x) {
        // (an element of RR)
        (Dom::CC(p), El::Cplx(z)) => El::Real(rsympy_mpf::mpc_abs(z, *p, rsympy_mpf::Rnd::Nearest)),
        _ => k.abs(x),
    };
    let at = |row: &Row, j: usize| row.get(&j).cloned().unwrap_or_else(|| k.zero());
    let mut a: Vec<Vec<El>> = rows
        .iter()
        .map(|r| (0..n).map(|j| at(r, j)).collect())
        .collect();
    let m = a.len();
    let mut pivots = Vec::new();
    for j in 0..n {
        let i = pivots.len();
        // no more rows?
        if i >= m {
            break;
        }
        if partial_pivot {
            let mut best = i;
            for ip in i + 1..m {
                if k.cmp(&size(&a[ip][j]), &size(&a[best][j])).is_gt() {
                    best = ip;
                }
            }
            a.swap(i, best);
        }
        // zero-pivot: row-swap, or the next column
        let Some(ip) = (i..m).find(|ip| a[*ip][j].truthy()) else {
            continue;
        };
        a.swap(i, ip);
        // normalise row
        let inverse = k.pow(&a[i][j], -1);
        for x in &mut a[i][j..] {
            *x = k.mul(x, &inverse);
        }
        // eliminate above and below to the right
        let ai = a[i].clone();
        for (l, ak) in a.iter_mut().enumerate() {
            if l == i || !ak[j].truthy() {
                continue;
            }
            let akj = ak[j].clone();
            ak[j] = k.sub(&ak[j], &akj);
            for l in j + 1..n {
                ak[l] = k.sub(&ak[l], &k.mul(&akj, &ai[l]));
            }
        }
        pivots.push(j);
    }
    a.truncate(pivots.len());
    let sparse = |r: Vec<El>| {
        r.into_iter()
            .enumerate()
            .filter(|(_, x)| x.truthy())
            .collect()
    };
    Rref {
        rows: a.into_iter().map(sparse).collect(),
        pivots,
    }
}

/// [`ddm_irref`] of each connected component's equations.
fn dense_irref(rows: &[Row], comp: &[usize], k: &Dom) -> Rref {
    let n = comp.len();
    let mut done: BTreeMap<usize, Row> = BTreeMap::new();
    for c in comp.iter().collect::<BTreeSet<_>>() {
        let own = |r: &&Row| comp[*r.keys().next().expect("a nonzero row")] == *c;
        let own: Vec<Row> = rows.iter().filter(own).cloned().collect();
        let part = ddm_irref(&own, n + 1, k);
        // (the pivots of two components are the same only for the constants,
        // where there is no solution)
        done.extend(part.pivots.into_iter().zip(part.rows));
    }
    let (pivots, rows) = done.into_iter().unzip();
    Rref { rows, pivots }
}

/// The value of a generator in a solution.
#[derive(Clone, Debug)]
pub enum Value {
    /// Of a system with one solution: an element of the ground domain.
    Ground(El),
    /// In terms of the other generators.
    Poly(PolyElem),
}

/// The connected components of the generators, two of which are joined by
/// an equation that has both: each generator's component.
fn components(n: usize, systems: &[Row]) -> Vec<usize> {
    let mut comp: Vec<usize> = (0..n).collect();
    for row in systems {
        let mut used = row.keys().filter(|j| **j < n).map(|j| comp[*j]);
        let Some(first) = used.next() else { continue };
        let others: Vec<usize> = used.collect();
        for c in &mut comp {
            if others.contains(c) {
                *c = first;
            }
        }
    }
    comp
}

/// `solve_lin_sys(eqs, ring)`: each solved generator's index and value, or
/// `None` where there is no solution.
pub fn solve_lin_sys(eqs: &[PolyElem], ring: &Arc<PolyRing>) -> Option<Vec<(usize, Value)>> {
    let k = &ring.domain;
    let n = ring.ngens();
    let mut rows: Vec<Row> = Vec::new();
    for eq in eqs {
        let mut row = Row::new();
        for (m, c) in eq.d.iter() {
            match m.iter().sum::<i64>() {
                0 => row.insert(n, k.neg(c)),
                1 => row.insert(m.iter().position(|e| *e == 1).expect("one"), c.clone()),
                _ => raise(
                    ErrorKind::PolyNonlinearError,
                    "Nonlinear term encountered in solve_lin_sys",
                ),
            };
        }
        rows.push(row);
    }
    solve_lin_rows(rows, ring)
}

/// [`solve_lin_sys`] for equations by the generators' numbers, with the
/// right side (the constant term, negated) behind the last one.
pub(crate) fn solve_lin_rows(
    mut rows: Vec<Row>,
    ring: &Arc<PolyRing>,
) -> Option<Vec<(usize, Value)>> {
    let k = &ring.domain;
    let n = ring.ngens();
    if !k.is_field() {
        raise(ErrorKind::AssertionError, "ring.domain.is_Field");
    }
    rows.retain(|r| !r.is_empty());
    if rows.iter().any(|r| r.keys().next() == Some(&n)) {
        return None;
    }
    let comp = components(n, &rows);
    let single = comp.iter().all(|c| *c == comp[0]);
    // (elsewhere all of SymPy's methods give the same)
    let Rref { rows, pivots } = if matches!(k, Dom::RR(_) | Dom::CC(_)) || k.is_ex() {
        dense_irref(&rows, &comp, k)
    } else {
        sdm_irref(rows, k)
    };
    if pivots.last() == Some(&n) {
        return None;
    }
    let at = |row: &Row, j: usize| row.get(&j).cloned().unwrap_or_else(|| k.zero());
    if single && pivots.len() == n {
        let values = rows.iter().map(|r| Value::Ground(at(r, n)));
        return Some((0..n).zip(values).collect());
    }
    let mut order: Vec<usize> = (0..pivots.len()).collect();
    order.sort_by_key(|i| {
        let c = comp[pivots[*i]];
        (comp.iter().position(|d| *d == c), pivots[*i])
    });
    let solved = order.into_iter().map(|i| {
        let row = &rows[i];
        let rhs = ring.ground_new(at(row, n));
        let others = row.iter().filter(|(j, _)| **j > pivots[i] && **j < n);
        let sum = others.fold(ring.zero(), |s, (j, c)| {
            s.add(&ring.gen_at(*j).mul_ground(c))
        });
        (pivots[i], Value::Poly(rhs.sub(&sum)))
    });
    Some(solved.collect())
}
