//! Determinants of matrices of polynomials, computed in their ring.
//!
//! `_det_bareiss` expands and cancels every entry of every step as an
//! expression. If all entries are polynomials in symbols, each of these
//! entries is a polynomial again, and only the last one is seen.

use std::collections::BTreeMap;

use rsympy_num::Int;
use rsympy_poly::el::El;
use rsympy_poly::rings::PolyElem;

use super::{Mat, simp};
use crate::expr::Expr;
use crate::polys::{domains::poly_as_expr, polytools};

/// `_det_bareiss(M)`; `None` if it has to be done with expressions.
pub(super) fn det(m: &Mat) -> Option<Expr> {
    let n = m.rows();
    if n < 3 || !simp::intermediate(true) {
        return None;
    }
    let entries = m.flat();
    if !entries.iter().all(is_polynomial) {
        return None;
    }
    let (ring, polys, opt) = polytools::sring(&entries, &Default::default());
    if ring.symbols.is_empty() || !(ring.domain.is_zz() || ring.domain.is_qq()) {
        return None;
    }
    let rows: Vec<Vec<PolyElem>> = polys.chunks(n).map(<[_]>::to_vec).collect();
    // (many symbols: a product that is divided again costs most)
    let most = if ring.symbols.len() >= n {
        1 << 15
    } else {
        2 * n * n
    };
    let det = if few_minors(&rows, most) && !might_stay_a_fraction(&rows) {
        by_minors(&rows)
    } else {
        bareiss(rows)?
    };
    Some(poly_as_expr(&det, Some(&opt.gens)))
}

/// The determinant as `_det_bareiss` computes it; `None` if a step of it
/// might not be a polynomial.
fn bareiss(mut rows: Vec<Vec<PolyElem>>) -> Option<PolyElem> {
    let mut last: Option<PolyElem> = None;
    let mut negative = false;
    while rows.len() > 1 {
        let Some(at) = rows.iter().position(|r| !r[0].is_zero()) else {
            return Some(rows[0][0].ring.zero());
        };
        negative ^= at % 2 == 1;
        let top = rows.remove(at);
        for row in &mut rows {
            let mut next = Vec::with_capacity(top.len() - 1);
            for (a, b) in top.iter().zip(&*row).skip(1) {
                let e = top[0].mul(b).sub(&a.mul(&row[0]));
                next.push(match &last {
                    Some(d) => {
                        let q = e.exquo(d);
                        if stays_a_fraction(&q, d) {
                            return None;
                        }
                        q
                    }
                    None => e,
                });
            }
            *row = next;
        }
        last = top.into_iter().next();
    }
    let det = &rows[0][0];
    Some(if negative { det.neg() } else { det.clone() })
}

/// The sets of `k` rows whose minors in the first `k` columns can be a part
/// of the determinant, from those for `k - 1`. A row that is 0 in all later
/// columns has to be among them.
struct Sets {
    /// The rows that are not 0 in each column.
    columns: Vec<Vec<usize>>,
    /// The rows that are 0 after each column.
    done: Vec<u128>,
}

impl Sets {
    /// For a matrix of `n` rows that is not 0 where `used(row, column)`.
    fn new(n: usize, used: impl Fn(usize, usize) -> bool) -> Sets {
        Sets {
            columns: (0..n)
                .map(|k| (0..n).filter(|&i| used(i, k)).collect())
                .collect(),
            done: (0..n)
                .map(|k| {
                    let over = |i: &usize| (k + 1..n).all(|k| !used(*i, k));
                    (0..n).filter(over).map(|i| 1 << i).sum()
                })
                .collect(),
        }
    }

    /// The row and the next set for each way to go on from `set`.
    fn next(&self, k: usize, set: u128) -> impl Iterator<Item = (usize, u128)> {
        let rows = self.columns[k].iter();
        rows.filter(move |&i| set >> i & 1 == 0)
            .map(move |&i| (i, set | 1 << i))
            .filter(move |(_, s)| self.done[k] & !s == 0)
    }

    /// Whether there are no more than `most`.
    fn at_most(&self, most: usize) -> bool {
        let (mut now, mut all) = (vec![0_u128], 0);
        for k in 0..self.columns.len() {
            let mut later: Vec<u128> = (now.iter())
                .flat_map(|&s| self.next(k, s).map(|(_, s)| s))
                .collect();
            later.sort_unstable();
            later.dedup();
            all += later.len();
            if all > most {
                return false;
            }
            now = later;
        }
        true
    }
}

fn sets(rows: &[Vec<PolyElem>]) -> Sets {
    Sets::new(rows.len(), |i, k| !rows[i][k].is_zero())
}

/// Whether [`by_minors`] looks at no more than `most` minors.
fn few_minors(rows: &[Vec<PolyElem>], most: usize) -> bool {
    rows.len() < 128 && sets(rows).at_most(most)
}

/// The same from the minors of the first 1, 2, ... columns, each expanded
/// along its last one. With many symbols, or many zeros, that is far less
/// work, as nothing is computed that later has to be divided out.
fn by_minors(rows: &[Vec<PolyElem>]) -> PolyElem {
    let zero = rows[0][0].ring.zero();
    let sets = sets(rows);
    let n = rows.len();
    let mut minors = BTreeMap::from([(0_u128, zero.ring.one())]);
    let columns = (0..n).map(|k| rows.iter().map(|r| &r[k]).collect::<Vec<_>>());
    for (k, column) in columns.enumerate() {
        let mut parts: BTreeMap<u128, [Vec<PolyElem>; 2]> = BTreeMap::new();
        for (&set, m) in &minors {
            for (i, s) in sets.next(k, set) {
                let odd = (set >> i).count_ones() as usize % 2;
                parts.entry(s).or_default()[odd].push(column[i].mul(m));
            }
        }
        minors = parts
            .into_iter()
            .map(|(s, [plus, minus])| (s, sum(plus, &zero).sub(&sum(minus, &zero))))
            .filter(|(_, m)| !m.is_zero())
            .collect();
    }
    minors.pop_last().map_or(zero, |(_, m)| m)
}

/// The coefficients of `det(x - rows)`, from that of the highest power down,
/// if [`Sets`] shows that few minors are needed. A minor of `k` columns is a
/// polynomial in `x` of degree `k` at most.
/// The terms of a coefficient are in another order than by SymPy's method.
pub(crate) fn charpoly(rows: &[Vec<El>]) -> Option<Vec<El>> {
    let n = rows.len();
    if !(3..128).contains(&n) {
        return None;
    }
    let poly = |e: &'_ El| match e {
        El::Poly(p) if p.ring.domain.is_zz() || p.ring.domain.is_qq() => Some((**p).clone()),
        _ => None,
    };
    let sets = Sets::new(n, |i, k| i == k || rows[i][k].truthy());
    if !sets.at_most(n * n) {
        return None;
    }
    let columns: Vec<Vec<PolyElem>> = (0..n)
        .map(|k| rows.iter().map(|r| poly(&r[k])).collect())
        .collect::<Option<_>>()?;
    let zero = columns[0][0].ring.zero();
    let mut minors = BTreeMap::from([(0_u128, vec![zero.ring.one()])]);
    for (k, column) in columns.iter().enumerate() {
        // (what is added and what is subtracted, for each power of x)
        let mut parts: BTreeMap<u128, Vec<[Vec<PolyElem>; 2]>> = BTreeMap::new();
        for (&set, m) in &minors {
            for (i, s) in sets.next(k, set) {
                rsympy_num::limit::steps(m.len());
                let odd = (set >> i).count_ones() as usize % 2;
                let part = parts
                    .entry(s)
                    .or_insert_with(|| vec![Default::default(); k + 2]);
                for (power, c) in m.iter().enumerate().filter(|(_, c)| !c.is_zero()) {
                    if !column[i].is_zero() {
                        part[power][1 - odd].push(column[i].mul(c));
                    }
                    if i == k {
                        part[power + 1][odd].push(c.clone());
                    }
                }
            }
        }
        let all = |[plus, minus]: [Vec<PolyElem>; 2]| sum(plus, &zero).sub(&sum(minus, &zero));
        minors = parts
            .into_iter()
            .map(|(s, part)| (s, part.into_iter().map(all).collect()))
            .collect();
    }
    let (_, all) = minors.pop_last()?;
    let boxed = |p: PolyElem| El::Poly(Box::new(p));
    Some(all.into_iter().rev().map(boxed).collect())
}

/// Whether [`bareiss`] might meet an entry that [`stays_a_fraction`]: one
/// that is a number while the pivot before it is not. It takes the same
/// steps at three points modulo a prime.
fn might_stay_a_fraction(rows: &[Vec<PolyElem>]) -> bool {
    // (without constant terms no minor is a constant but zero)
    let domain = &rows[0][0].ring.domain;
    let mut all = rows.iter().flatten();
    if all.all(|a| domain.is_zero(&a.constant())) {
        return false;
    }
    let Some(mut rows) = rows
        .iter()
        .map(|r| r.iter().map(at_points).collect::<Option<Vec<_>>>())
        .collect::<Option<Vec<_>>>()
    else {
        return true;
    };
    let times = |a: u64, b: u64| (u128::from(a) * u128::from(b) % u128::from(P)) as u64;
    let number = |e: &Points| e[0] != 0 && e[0] == e[1] && e[1] == e[2];
    let mut last: Option<Points> = None;
    while rows.len() > 1 {
        let Some(at) = rows.iter().position(|r| r[0] != [0; 3]) else {
            return false;
        };
        let top = rows.remove(at);
        let by = match last {
            None => [1; 3],
            Some(d) => {
                let Some(by) = inverses(d) else { return true };
                by
            }
        };
        for row in &mut rows {
            let entry = |(a, b): (&Points, &Points)| -> Points {
                std::array::from_fn(|i| {
                    let e = times(top[0][i], b[i]) + P - times(a[i], row[0][i]);
                    times(e % P, by[i])
                })
            };
            let next: Vec<Points> = top.iter().zip(&*row).skip(1).map(entry).collect();
            if last.is_some_and(|d| !number(&d)) && next.iter().any(&number) {
                return true;
            }
            *row = next;
        }
        last = Some(top[0]);
    }
    false
}

/// `2**61 - 1`.
const P: u64 = (1 << 61) - 1;

type Points = [u64; 3];

fn inverses(d: Points) -> Option<Points> {
    let [a, b, c] = d.map(|d| rsympy_poly::invert(d, P));
    Some([a?, b?, c?])
}

/// The values of a polynomial over ZZ or QQ at three points.
fn at_points(f: &PolyElem) -> Option<Points> {
    let times = |a: u64, b: u64| (u128::from(a) * u128::from(b) % u128::from(P)) as u64;
    let word = |n: &Int| n.py_mod(&Int::from(P)).ok()?.as_u64();
    let mut out = [0; 3];
    for (m, c) in f.d.iter() {
        let c = match c {
            El::Int(n) => word(n)?,
            El::Rat(q) => times(word(q.numer())?, rsympy_poly::invert(word(q.denom())?, P)?),
            _ => return None,
        };
        for (i, sum) in (0..).zip(&mut out) {
            let mut c = c;
            for (x, &e) in (1_u64..).zip(m) {
                // any numbers will do
                let mut at = (x * 3 + i + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15) % P;
                let mut e = u64::try_from(e).ok()?;
                while e > 0 {
                    if e % 2 == 1 {
                        c = times(c, at);
                    }
                    at = times(at, at);
                    e /= 2;
                }
            }
            *sum = (*sum + c) % P;
        }
    }
    Some(out)
}

/// The sum of `v`, two and two.
fn sum(mut v: Vec<PolyElem>, zero: &PolyElem) -> PolyElem {
    while v.len() > 1 {
        v = v
            .chunks(2)
            .map(|c| c.get(1).map_or_else(|| c[0].clone(), |b| c[0].add(b)))
            .collect();
    }
    v.pop().unwrap_or_else(|| zero.clone())
}

/// Whether `_dotprodsimp` might leave `q` as a fraction over `d`. It only
/// cancels what has 6 operations or more, and `x/(x + 1) + 1/(x + 1)` has
/// fewer. With a third term, or a numerator that is not a symbol or one,
/// there are enough.
fn stays_a_fraction(q: &PolyElem, d: &PolyElem) -> bool {
    d.d.len() == 2 && q.is_ground() && !q.is_zero()
}

/// Whether `e` consists of rational numbers and commutative symbols, their
/// sums, products and powers with natural numbers.
fn is_polynomial(e: &Expr) -> bool {
    if e.is_Add() || e.is_Mul() {
        return e.args().iter().all(is_polynomial);
    }
    if e.is_Pow() {
        let args = e.args();
        return args[1].is_Integer()
            && args[1].is_nonnegative() == Some(true)
            && is_polynomial(&args[0]);
    }
    e.is_Rational() || (e.is_Symbol() && e.is_commutative() == Some(true))
}

#[cfg(debug_assertions)]
pub(crate) mod tests {
    use super::*;
    use crate::{numbers::s, ops, symbol::symbol};

    /// The same determinants as with expressions.
    pub(crate) fn like_expressions() {
        let gens = ["x", "y", "a", "b", "c", "d", "e"].map(symbol);
        let mut seed = 3_u64;
        let mut next = |n: usize| {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            (seed >> 33) as usize % n
        };
        let mut done = 0;
        for round in 0..200 {
            let n = 3 + round % 3;
            let gens = &gens[..1 + round % 7];
            let mut entry = || {
                let x = &gens[next(gens.len())];
                let y = &gens[next(gens.len())];
                let c = Expr::integer(next(7) as i64 - 3);
                match next(6) {
                    0 => s::zero(),
                    1 => c,
                    2 => ops::add(x, &c),
                    3 => ops::mul(x, y),
                    4 => ops::mul(&ops::add(x, &c), y),
                    _ => x.clone(),
                }
            };
            let entries = (0..n * n).map(|_| entry()).collect();
            let m = Mat::new(super::super::MatClass::Dense, n, n, entries);
            if let Some(got) = det(&m) {
                let want = m.det_bareiss_with(&simp::is_zero_after_expand_mul);
                assert_eq!(got, want, "{:?}", m.flat());
                done += 1;
            }
        }
        assert!(done > 150, "{done}");
        // both ways, for sparse matrices too
        let (mut minors, mut done) = (0, 0);
        for round in 0..400 {
            let n = 3 + round % 5;
            let gens = &gens[..1 + round % 7];
            let mut entry = |at: usize| {
                if (at / n).abs_diff(at % n) > 1 + round % 3 || next(5) == 0 {
                    return s::zero();
                }
                let x = &gens[next(gens.len())];
                let c = Expr::integer(next(5) as i64 - 2);
                [c.clone(), x.clone(), ops::add(x, &c), ops::mul(x, &c)][next(4)].clone()
            };
            let entries: Vec<Expr> = (0..n * n).map(&mut entry).collect();
            let (ring, polys, _) = polytools::sring(&entries, &Default::default());
            if ring.symbols.is_empty() {
                continue;
            }
            let rows: Vec<Vec<PolyElem>> = polys.chunks(n).map(<[_]>::to_vec).collect();
            let plain = bareiss(rows.clone());
            if plain.is_none() {
                assert!(might_stay_a_fraction(&rows), "{entries:?}");
            } else {
                minors += usize::from(!might_stay_a_fraction(&rows));
            }
            if let Some(det) = plain {
                assert_eq!(by_minors(&rows), det, "{entries:?}");
                done += 1;
            }
        }
        assert!(done > 200 && minors > 150, "{done} {minors}");
    }

    /// The characteristic polynomials of Berkowitz' algorithm.
    pub(crate) fn charpolys() {
        let gens = ["a", "b", "c"].map(symbol);
        let mut seed = 5_u64;
        let mut next = |n: usize| {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            (seed >> 33) as usize % n
        };
        let mut done = 0;
        for round in 0..200 {
            let n = 3 + round % 6;
            let mut entry = |at: usize| {
                if (at / n).abs_diff(at % n) > 1 + round % 2 || next(5) == 0 {
                    return s::zero();
                }
                let x = &gens[next(3)];
                let c = Expr::integer(next(5) as i64 - 2);
                [c.clone(), x.clone(), ops::add(x, &c), ops::mul(x, &c)][next(4)].clone()
            };
            let entries: Vec<Expr> = (0..n * n).map(&mut entry).collect();
            let (ring, polys, _) = polytools::sring(&entries, &Default::default());
            if ring.symbols.is_empty() {
                continue;
            }
            let el = |p: &PolyElem| El::Poly(Box::new(p.clone()));
            let rows: Vec<Vec<El>> = polys
                .chunks(n)
                .map(|r| r.iter().map(el).collect())
                .collect();
            if let Some(got) = charpoly(&rows) {
                let k = rsympy_poly::domain::Dom::Poly(ring.clone());
                let want = crate::polys::matrices::ddm::berk(&rows, &k);
                assert_eq!(got, want.concat(), "{entries:?}");
                done += 1;
            }
        }
        assert!(done > 100, "{done}");
    }
}
