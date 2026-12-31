//! `sympy.polys.solvers`: linear systems over a field, with the sparse
//! elimination of `sympy.polys.matrices.sdm`.

use rsympy_num::InOrder;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use rsympy_poly::{Dom, El, PolyElem, PolyRing, fields::FracElem};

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

/// [`sdm_irref`] over a field of fractions of polynomials with rational
/// coefficients, with polynomials alone: every step divides by the last
/// pivot, as in Bareiss' determinants, and only the end has fractions. (The
/// reduced form is the same whatever way leads to it.)
///
/// `None` for matrices with many zeros, where a step has less to do than
/// that, and for other fields.
fn without_fractions(rows: &[Row], k: &Dom) -> Option<Rref> {
    let Dom::Frac(ring) = k else {
        return None;
    };
    let columns: BTreeSet<usize> = rows.iter().flat_map(|r| r.keys().copied()).collect();
    let (rows_used, filled) = rows
        .iter()
        .filter(|r| !r.is_empty())
        .fold((0, 0), |(n, m), r| (n + 1, m + r.len()));
    if !(ring.domain.is_zz() || ring.domain.is_qq())
        || rows_used < 2
        || columns.len() < 2
        || 3 * filled < 2 * rows_used * columns.len()
    {
        return None;
    }
    let mut todo: Vec<BTreeMap<usize, PolyElem>> =
        rows.iter().filter(|r| !r.is_empty()).map(cleared).collect();
    let mut done: Vec<(usize, BTreeMap<usize, PolyElem>)> = Vec::new();
    let mut last: Option<PolyElem> = None;
    for &j in &columns {
        // (the shortest pivot)
        let sizes = todo.iter().enumerate();
        let sizes = sizes.filter_map(|(i, r)| Some((r.get(&j)?.d.len(), i)));
        let Some((_, at)) = sizes.min() else {
            continue;
        };
        let top = todo.swap_remove(at);
        let pivot = top[&j].clone();
        for row in todo.iter_mut().chain(done.iter_mut().map(|(_, r)| r)) {
            step(row, &top, &pivot, j, last.as_ref());
        }
        todo.retain(|r| !r.is_empty());
        done.push((j, top));
        last = Some(pivot);
    }
    let fraction = |a: &PolyElem, b: &PolyElem| El::Frac(Box::new(FracElem::new(a, b)));
    let (rows, pivots) = done
        .iter()
        .map(|(j, row)| {
            let pivot = &row[j];
            let entry = |(l, a): (&usize, &PolyElem)| {
                (*l, if l == j { k.one() } else { fraction(a, pivot) })
            };
            (row.iter().map(entry).collect::<Row>(), *j)
        })
        .unzip();
    Some(Rref { rows, pivots })
}

/// A row of fractions times a common denominator.
fn cleared(row: &Row) -> BTreeMap<usize, PolyElem> {
    let of = |a: &El| match a {
        El::Frac(a) => (a.numer.clone(), a.denom.clone()),
        _ => unreachable!("an element of a field of fractions"),
    };
    let mut common: Option<PolyElem> = None;
    for a in row.values() {
        let (_, d) = of(a);
        common = Some(match common {
            None => d,
            Some(c) if c == d => c,
            Some(c) => c.lcm(&d),
        });
    }
    let common = common.expect("a nonzero row");
    let times = |a: &El| {
        let (n, d) = of(a);
        if d == common {
            n
        } else {
            n.mul(&common.exquo(&d))
        }
    };
    row.iter().map(|(j, a)| (*j, times(a))).collect()
}

/// `(pivot*row - row[j]*top) / last`.
fn step(
    row: &mut BTreeMap<usize, PolyElem>,
    top: &BTreeMap<usize, PolyElem>,
    pivot: &PolyElem,
    j: usize,
    last: Option<&PolyElem>,
) {
    let c = row.remove(&j);
    let columns: BTreeSet<usize> = match &c {
        Some(_) => row.keys().chain(top.keys()).copied().collect(),
        None => row.keys().copied().collect(),
    };
    for l in columns.into_iter().filter(|l| *l != j) {
        let own = row.get(&l).map(|a| a.mul(pivot));
        let other = match (&c, top.get(&l)) {
            (Some(c), Some(b)) => Some(c.mul(b)),
            _ => None,
        };
        let v = match (own, other) {
            (Some(a), Some(b)) => a.sub(&b),
            (Some(a), None) => a,
            (None, Some(b)) => b.neg(),
            (None, None) => continue,
        };
        if v.is_zero() {
            row.remove(&l);
        } else {
            row.insert(l, last.map_or_else(|| v.clone(), |d| v.exquo(d)));
        }
    }
}

/// `sdm_irref(A)`.
pub fn sdm_irref(rows: Vec<Row>, k: &Dom) -> Rref {
    without_fractions(&rows, k).unwrap_or_else(|| with_fractions(rows, k))
}

/// [`sdm_irref`] as SymPy does it.
fn with_fractions(rows: Vec<Row>, k: &Dom) -> Rref {
    let mut todo: Vec<Row> = rows.into_iter().filter(|r| !r.is_empty()).collect();
    todo.in_order_by_key(|r| *r.keys().next().expect("a nonzero row"));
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
        (Dom::CC(p), El::Cplx(z)) => El::real(rsympy_mpf::mpc_abs(z, *p, rsympy_mpf::Rnd::Nearest)),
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
    order.in_order_by_key(|i| {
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

#[cfg(debug_assertions)]
pub(crate) mod tests {
    use super::*;
    use rsympy_num::Int;
    use rsympy_poly::{Obj, el::Name, orderings::Order};

    /// The reduced form is the same with and without fractions.
    pub(crate) fn two_ways() {
        let mut seed = 7_u64;
        let mut next = |n: u64| {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            (seed >> 33) % n
        };
        let mut done = 0;
        for round in 0..300 {
            let ground = if round % 2 == 0 { Dom::ZZ } else { Dom::QQ };
            let gens = ["x", "y", "z"].map(|s| Obj::new(Name(s.into())));
            let ring = PolyRing::new(gens.to_vec(), ground.clone(), Order::Lex);
            let k = Dom::Frac(ring.clone());
            let (m, n) = (2 + round % 3, 3 + round % 2);
            let mut poly = || {
                let term = |_| {
                    let c = El::Int(Int::from(next(7) as i64 - 3));
                    let m = (0..3).map(|_| (next(4) / 2) as i64).collect();
                    (m, ground.convert(&c, &Dom::ZZ))
                };
                let terms: Vec<_> = (0..2).map(term).collect();
                ring.from_terms(terms)
            };
            let mut rows: Vec<Row> = Vec::new();
            for _ in 0..m {
                let mut row = Row::new();
                for j in 0..n {
                    let (a, b) = (poly(), poly());
                    let b = if b.is_zero() || j % 2 == 0 {
                        ring.one()
                    } else {
                        b
                    };
                    if !a.is_zero() {
                        row.insert(j, El::Frac(Box::new(FracElem::new(&a, &b))));
                    }
                }
                rows.push(row);
            }
            if round % 5 == 0 {
                rows[1] = rows[0].clone();
            }
            if let Some(got) = without_fractions(&rows, &k) {
                let want = with_fractions(rows, &k);
                assert_eq!((got.rows, got.pivots), (want.rows, want.pivots));
                done += 1;
            }
        }
        assert!(done > 200, "{done}");
    }
}
